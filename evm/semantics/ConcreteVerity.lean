import ConcretePowdr
import VerifierVerity

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec
open Verity.EVM.Frame

/-- Only the isolated concrete target binds EVMYulLean's FFI to Verity's
Ethereum Keccak circuit. This does not assert correctness of the native code. -/
theorem backend : ffi.KEC = KeccakEngine.keccak256 := rfl

theorem concrete_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 407000 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image concrete (abi sig p r m n) g out :=
  concrete_of_backend backend sig p r m n hs g hg fits out

theorem ethlib_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 407000 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (input sig p r m n) g out ↔ Eth.ReturnsData (abi sig p r m n) g out := by
  rw [input_eq, concrete_equivalence sig p r m n hs g hg fits out,
    Eth.verifier_equivalence sig p r m n hs g hg out]

theorem powdr_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 407000 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (input sig p r m n) g out ↔ Pw.ReturnsData (abi sig p r m n) g out := by
  rw [ethlib_equivalence sig p r m n hs g hg fits out, Pw.ethlib_equivalence sig p r m n hs g hg out]

theorem concrete_spec (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 407000 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (Evm.call pk m sig) g out ↔
      out = answer (Id.run (simulateQ keccakOracle (Spec.verify pk m sig))) := by
  rw [← evm_verify pk m sig hpk hm hs g hg out]
  exact concrete_equivalence sig _ _ _ _ hs g hg fits out

/-- A caller that requests one word observes a successful call and the verifier
bit, even when the bit is false. Other words in the Verity frame are untouched. -/
theorem caller_spec (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 407000 ≤ g) (fits : g < 2^256)
    (out : Bytes) (ret : ReturnsData (Evm.call pk m sig) g out) (caller : CallerFrame) (offset : Nat) :
    let t := applyCallResultToCaller caller offset 1 (callee out)
    t.success = 1 ∧ returndataSize t.frame = 1 ∧
      t.frame.memory offset = (if Id.run (simulateQ keccakOracle (Spec.verify pk m sig)) then 1 else 0) ∧
      (∀ i, i ≠ offset → t.frame.memory i = caller.memory i) := by
  rw [(concrete_spec pk m sig hpk hm hs g hg fits out).mp ret]
  exact caller_result caller offset _

end Comparison.Ve

/-- info: 'Comparison.Ve.powdr_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.powdr_equivalence

/-- info: 'Comparison.Ve.concrete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.concrete_spec

/-- info: 'Comparison.Ve.caller_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.caller_spec
