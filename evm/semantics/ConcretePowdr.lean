module

public import Comparison.Verifier
public import VerifierPowdr

/-!
This target is checked against the concrete specialization of powdr's EVM. Its
only change to a definition is to bind `keccak256` to its `implemented_by`
function. The default powdr target checks the same simulation with the original
opaque symbol. In particular, `rfl` below is not a theorem about opaque hashes.
-/

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec

theorem backend : EvmSemantics.keccak256 = EvmSemantics.keccak256Impl := rfl

theorem concrete_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 407000 ≤ g) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image concrete (abi sig p r m n) g out := by
  exact concrete_of_backend backend sig p r m n hs g hg out

theorem ethlib_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 407000 ≤ g) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Eth.ReturnsData (abi sig p r m n) g out := by
  rw [concrete_equivalence sig p r m n hs g hg out, Eth.verifier_equivalence sig p r m n hs g hg out]

theorem concrete_spec (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 407000 ≤ g) (out : Bytes) :
    ReturnsData (Evm.call pk m sig) g out ↔
      out = answer (Id.run (simulateQ keccakOracle (Spec.verify pk m sig))) := by
  rw [← Eth.verifier_spec pk m sig hpk hm hs g hg out]
  exact ethlib_equivalence sig _ _ _ _ hs g hg out

end Comparison.Pw

/-- info: 'Comparison.Pw.ethlib_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Pw.ethlib_equivalence

/-- info: 'Comparison.Pw.concrete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Pw.concrete_spec
