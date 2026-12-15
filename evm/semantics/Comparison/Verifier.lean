module

public import Comparison.EthSound
public import Comparison.EthRun
public import Comparison.Hash

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge

theorem hashes_eq : hashes = concrete := by
  have h := funext Hash.keccak256_list
  unfold hashes
  rw [h]

/-- Extensional equality of normal return observations on the compiled verifier,
for all canonical ABI calls in the domain of the local totality theorem. -/
theorem verifier_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 91194 ≤ g) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image concrete (abi sig p r m n) g out := by
  rw [equivalent sound sig p r m n hs g hg out, hashes_eq]

/-- Successful return in EthLib's Dencun interpreter iff the returned bytes are
exactly the ABI encoding of the normative verifier with concrete Keccak-f. -/
theorem verifier_spec (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 91194 ≤ g) (out : Bytes) :
    ReturnsData (Evm.call pk m sig) g out ↔
      out = answer (Id.run (simulateQ keccakOracle (Spec.verify pk m sig))) := by
  rw [← evm_verify pk m sig hpk hm hs g hg out]
  exact verifier_equivalence sig _ _ _ _ hs g hg out

end Comparison.Eth

/-- info: 'Comparison.Eth.verifier_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.verifier_equivalence

/-- info: 'Comparison.Eth.verifier_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.verifier_spec
