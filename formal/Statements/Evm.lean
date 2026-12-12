module

public import Proof.Evm.Concrete
public import Proof.Evm.Encode
public import Proof.Evm.Refine
public import Proof.Evm.Verify

@[expose] public section

namespace leanSphincs
open Evm OracleComp

/-- The result of the normative verifier over Keccak-f[1600], with the three
right-padding checks required by the contract's bytes32 interface. -/
def evmAnswer (sig : Spec.Bytes) (p r m n : Wd) : Bool :=
  decide (p <<< 160 = 0 ∧ r <<< 160 = 0 ∧ n <<< 64 = 0) &&
    Id.run (simulateQ keccakOracle (Spec.verify (high p ++ high r) (bytes m ++ (bytes n).take 8) sig))

/-- The deployed image implements `Spec.verify`. The input is canonical ABI calldata
for `verify(bytes32,bytes32,bytes32,bytes32,bytes)` with zero call value. The bound
is on gas at frame entry. No signing or validity hypothesis is made on the signature. -/
theorem evm_equivalence (sig : Spec.Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (gas : ℕ) (hg : 407000 ≤ gas) :
    Encodes image runtime ∧ ∀ out : Spec.Bytes,
      Returns image concrete (abi sig p r m n) gas out ↔ out = answer (evmAnswer sig p r m n) := by
  have run := run_verify concrete sig p r m n hs gas hg
  have eq : Evm.verify concrete sig p r m n = evmAnswer sig p r m n := by
    rw [evmAnswer, Evm.Concrete.verify, verify_eq concrete concrete_sized]
  rw [eq] at run
  exact ⟨runtime_encoded, fun _ => ⟨fun h => h.unique run, fun h => h.symm ▸ run⟩⟩

/-- Byte-string interface: for every 40-byte public key and message the sole normal
return value is the ABI encoding of `Spec.verify` evaluated with real Keccak-f. -/
theorem evm_verify (pk m sig : Spec.Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (gas : ℕ) (hg : 407000 ≤ gas) (out : Spec.Bytes) :
    Returns image concrete (Evm.call pk m sig) gas out ↔
      out = answer (Id.run (simulateQ keccakOracle (Spec.verify pk m sig))) := by
  obtain ⟨hp, ep⟩ := padded20 (pk.take 20) (by simp [hpk])
  obtain ⟨hr, er⟩ := padded20 (pk.drop 20) (by simp [hpk])
  obtain ⟨hn, en⟩ := padded8 (m.drop 32) (by simp [hm])
  rw [Evm.call, (evm_equivalence sig _ _ _ _ hs gas hg).2 out, evmAnswer, ep, er, en,
    bytes_word (m.take 32) (by simp [hm]), List.take_append_drop, List.take_append_drop]
  simp only [hp, hr, hn, and_self, decide_true, Bool.true_and]

end leanSphincs
