module

public import Comparison.EthJump
public import Comparison.EthMemory
public import Comparison.EthPush
public import Comparison.EthStack
public import Comparison.EthRun
public import Comparison.Hash

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge

theorem sound : Sound model where
  normal := by
    intro o h
    rcases h with stack | push | mem
    · exact @stack_normal o stack
    · exact @push_normal o push
    · exact @memory_normal o mem
  jump := @jump
  branch := @branch
  ret := @ret
  weaken := by
    intro c cap pc xs m g g' e le h
    change Rep c cap pc xs m g e at h
    exact { h with paid := (Nat.add_le_add_right le _).trans h.paid }

theorem hashes_eq : hashes = concrete := by
  have h := funext Hash.keccak256_list
  unfold hashes
  rw [h]

/-- Extensional equality of normal return observations on the compiled verifier,
for all canonical ABI calls in the domain of the local totality theorem. -/
theorem verifier_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 407000 ≤ g) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image concrete (abi sig p r m n) g out := by
  rw [equivalent sound sig p r m n hs g hg out, hashes_eq]

/-- Successful return in EthLib's Dencun interpreter iff the returned bytes are
exactly the ABI encoding of the normative verifier with concrete Keccak-f. -/
theorem verifier_spec (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 407000 ≤ g) (out : Bytes) :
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
