module

public import Comparison.Call
public import VerifierPowdr.Backend
public import VerifierPowdr.Jump
public import VerifierPowdr.Memory
public import VerifierPowdr.Push
public import VerifierPowdr.Stack
public import VerifierPowdr.Run

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge

theorem soundFor (prog : Bridge.Program) : SoundAt prog (modelFor prog) where
  normal := by
    intro o h
    rcases h with stack | push | mem
    · exact @stack_normal prog o stack
    · exact @push_normal prog o push
    · exact @memory_normal prog o mem
  jump := @jump prog
  branch := @branch prog
  ret := @ret prog
  weaken := by
    intro c cap pc xs m g g' e le h
    change RepFor prog c cap pc xs m g e at h
    exact { h with paid := (Nat.add_le_add_right le _).trans h.paid }

theorem sound : Sound model := soundFor .solidity

/-- The upstream relational semantics is parametric in its opaque `keccak256`.
Use exactly that function in the local EVM; no hash axiom is needed. -/
theorem verifier_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 91194 ≤ g) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out :=
  equivalent sound sig p r m n hs g hg out

/-- `implemented_by` is a compiler annotation, not a kernel equation. Keep the
binding explicit for the original model. `ConcretePowdr` checks the instance. -/
theorem concrete_of_backend (backend : EvmSemantics.keccak256 = EvmSemantics.keccak256Impl)
    (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 91194 ≤ g) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image concrete (abi sig p r m n) g out := by
  rw [verifier_equivalence sig p r m n hs g hg out, hashes_eq_of_backend backend]

theorem sized : Sized hashes := fun _ => length_be _ _

/-- The verdict in powdr's `Eval` is the generic verifier using powdr's hash. -/
theorem verifier_spec (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 91194 ≤ g) (out : Bytes) :
    ReturnsData (Evm.call pk m sig) g out ↔ out = answer (Id.run (Gen.verify hashes pk m sig)) := by
  rw [← call_spec hashes sized pk m sig hpk hm hs g hg out]
  exact verifier_equivalence sig _ _ _ _ hs g hg out

/-- For malformed lengths even the opaque model agrees with the concrete local
verifier: it rejects before hashing. -/
theorem wrong_length (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (bad : sig.length ≠ 6772) (g : Nat) (hg : 91194 ≤ g) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image concrete (abi sig p r m n) g out := by
  have result (H : Hashes Id) : Returns image H (abi sig p r m n) g out ↔ out = answer false := by
    have run := run_verify H sig p r m n hs g hg
    rw [Evm.verify, ite_eq_left bad] at run
    exact ⟨fun h => h.unique run, fun he => he.symm ▸ run⟩
  rw [verifier_equivalence sig p r m n hs g hg out, result, result]

end Comparison.Pw

/-- info: 'Comparison.Pw.verifier_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Pw.verifier_equivalence

/-- info: 'Comparison.Pw.verifier_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Pw.verifier_spec
