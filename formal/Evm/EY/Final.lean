import Evm.EY.Top
import Evm.Proof.Correct

/-!
# `LeanSphincs.sol` under EVMYulLean is the specification

EVMYulLean (Nethermind's Lean model of Yul), running the body of `LeanSphincs.sol` (parsed from the
committed file) on the contract's six inputs, halts returning the ABI word of what `Spec.verify`
decides. Two facts about EVMYulLean's foreign functions are assumed: `ZeroesSpec` (its `zeroes` makes
zero bytes) and `KecSpec` (its `KEC` is the `keccak256` of `c`).
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul EvmYul.Yul.Ast leanSphincs.Evm Spec OracleComp Model

theorem wf_contract : wfProg contract contractNames = true := by decide +kernel

/-- Words as EVMYulLean's literals. -/
def lits (ws : List Word) : List UInt256 := ws.map fun w ↦ UInt256.ofNat w.toNat

theorem lits_tw : ∀ ws : List Word, (lits ws).map tw = ws
  | [] => rfl
  | w :: ws => by
    simp only [lits, List.map_cons] at *
    rw [tw_ofNat, ← lits, lits_tw ws]
    congr 1
    apply BitVec.eq_of_toNat_eq; simp

/-- **The contract, run by EVMYulLean, is the specification.** -/
theorem evm_verify (hz : ZeroesSpec) (σ : Equiv.Perm KeccakState) (c : Ctx)
    (hc : c.keccak = (hashesOf σ).keccak256) (hk : KecSpec c)
    (pk m sig : leanSphincs.Evm.Bytes) (hpk : pk.length = 36) (hm : m.length = 36) (off : Word) (hs : SigAt c off sig)
    (sh : SharedState .Yul) (hg : Good contract contractNames c sh) (hmem : ∀ i, mb sh.memory i = 0)
    (F : ℕ) (hF : needSs contract 8 contract.body ≤ F) :
    ∃ b : Bool, simulateQ (permutationImpl σ) (Spec.verify pk m sig) = pure b ∧
      Halts (Yul.exec F (trProg contract contractNames).dispatcher none
        (.Ok sh (store0 contractNames (lits [wordOf (pk.take 18), wordOf (pk.drop 18), wordOf (m.take 32),
          wordOf (m.drop 32), off, BitVec.ofNat 256 sig.length]))))
        (Word.bytes (if b then 1 else 0)) := by
  obtain ⟨b, hb, hrun⟩ := contract_verify σ c hc pk m sig hpk hm off hs
  refine ⟨b, hb, top contract contractNames c hz hk wf_contract _ (by simp [lits]) sh hg hmem F hF _ ?_⟩
  rw [lits_tw]; exact hrun

end leanSphincs.EY

#print axioms leanSphincs.EY.evm_verify
