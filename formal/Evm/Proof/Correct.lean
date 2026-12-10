import Evm.Proof.Verify
import Proof.Spec.LiftSpec

/-!
# `LeanSphincs.sol` verifies exactly the specification's signatures

For every permutation `σ` of the Keccak state, with the EVM's `keccak256` the sponge over `σ`:
the contract, called with the public key `pk`, the message `m` and the signature `sig` (ABI-encoded as
the contract documents), returns `true` exactly when the specification's `verify pk m sig`, its
permutation answered by `σ`, returns `true`. With `σ` Keccak-f[1600] this is the deployed contract
against the real hash.
-/

namespace leanSphincs.Evm
open Spec OracleComp Model

/-- **The contract is the specification.** `b` is what `Spec.verify pk m sig` returns over `σ`; the
contract returns the ABI word of `b`. -/
theorem contract_verify (σ : Equiv.Perm KeccakState) (c : Ctx) (hc : c.keccak = (hashesOf σ).keccak256)
    (pk m sig : Bytes) (hpk : pk.length = 36) (hm : m.length = 36) (off : Word) (hs : SigAt c off sig) :
    ∃ b : Bool, simulateQ (permutationImpl σ) (Spec.verify pk m sig) = pure b ∧
      run contract c [wordOf (pk.take 18), wordOf (pk.drop 18), wordOf (m.take 32), wordOf (m.drop 32), off,
        BitVec.ofNat 256 sig.length] = some (Word.bytes (if b then 1 else 0)) := by
  have h32 : ∀ d, (c.keccak d).length = 32 := fun d ↦ by
    rw [hc]; simp [hashesOf, Keccak.digestBytes, Keccak.wordBytes, List.length_flatMap]
  refine ⟨_, lifts_verify σ pk m sig, ?_⟩
  rw [run_eq c h32]
  congr 2
  have hSIG : Spec.SIG = 5646 := by decide
  by_cases hl : sig.length = 5646
  · have hv := verify_eq (hashesOf σ) c hc h32 pk m sig hpk hm hl off hs
    rw [hl]
    by_cases hb : Id.run (Gen.verify (hashesOf σ) pk m sig) = true
    · rw [ite_eq_left ⟨rfl, hv.1 hb⟩]
      simp only [Id.run] at hb
      simp [hb]; rfl
    · rw [ite_eq_right (fun (h : _ ∧ _) ↦ hb (hv.2 h.2))]
      simp only [Id.run] at hb
      simp [hb]; rfl
  · have hne : BitVec.ofNat 256 sig.length ≠ BitVec.ofNat 256 5646 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hs.fits; omega)] at this
      exact hl (by norm_num at this; omega)
    have hf : Id.run (Gen.verify (hashesOf σ) pk m sig) = false := by
      simp only [Gen.verify]
      rw [ite_eq_left (Or.inr (Or.inr (by rw [hSIG]; exact hl)))]
      rfl
    rw [ite_eq_right (fun h ↦ hne h.1)]
    simp only [Id.run] at hf
    simp [hf]; rfl

#print axioms contract_verify

end leanSphincs.Evm
