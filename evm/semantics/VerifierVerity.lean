import Comparison.Call
import VerifierVerity.Abi
import VerifierVerity.Backend
import VerifierVerity.Jump
import VerifierVerity.Memory
import VerifierVerity.Push
import VerifierVerity.Stack

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge

theorem soundFor (prog : Bridge.Program) : SoundAt prog (modelFor prog) where
  normal := by
    rintro ⟨k, imm⟩ h
    rcases h with hs | hp | hm
    · exact @stack prog k imm hs
    · exact @push prog ⟨k, imm⟩ hp.1 hp.2
    · exact @memory prog k imm hm
  jump := @jump prog
  branch := @branch prog
  ret := @ret prog
  weaken := by
    intro c cap pc xs m g g' e le h
    change Rep prog c cap pc xs m g e at h
    exact { h with paid := (Nat.add_le_add_right le _).trans h.paid }

theorem sound : Sound model := soundFor .solidity

/-- Full EVMYulLean frame execution with its own decoder, jump scanner, gas and
opaque FFI hash. No assumption about native Keccak is needed for this statement. -/
theorem verifier_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out :=
  equivalent sound sig p r m n hs g hg fits out

/-- Starting from Verity's word-based calldata, every sufficiently large recursion
bound gives a successful call. No fuel bound is assumed of a competing return. -/
theorem eventual_return (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) :
    ∃ bound : Nat, ∀ fuel, bound ≤ fuel →
      ReturnedAt (input sig p r m n) g fuel (answer (Evm.verify hashes sig p r m n)) := by
  rw [input_eq]
  exact (of_execution (execute sound hg fits (run_verify hashes sig p r m n hs 91194 le_rfl))).1

theorem verifier_spec (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (Evm.call pk m sig) g out ↔ out = answer (Id.run (Gen.verify hashes pk m sig)) := by
  rw [← call_spec hashes (fun _ => length_be _ _) pk m sig hpk hm hs g hg out]
  exact verifier_equivalence sig _ _ _ _ hs g hg fits out

/-- Wrong signature lengths are rejected before invoking the FFI. -/
theorem wrong_length (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (bad : sig.length ≠ 6772) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (input sig p r m n) g out ↔ out = answer false := by
  rw [input_eq, verifier_equivalence sig p r m n hs g hg fits out]
  have run := run_verify hashes sig p r m n hs g hg
  rw [Evm.verify, ite_eq_left bad] at run
  exact ⟨fun h => h.unique run, fun he => he.symm ▸ run⟩

/-- The hash link is an explicit hypothesis in the upstream build. -/
theorem concrete_of_backend (backend : ffi.KEC = KeccakEngine.keccak256)
    (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image concrete (abi sig p r m n) g out := by
  rw [verifier_equivalence sig p r m n hs g hg fits out, hashes_eq_of_backend backend]

end Comparison.Ve

/-- info: 'Comparison.Ve.verifier_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.verifier_equivalence

/-- info: 'Comparison.Ve.eventual_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.eventual_return

/-- info: 'Comparison.Ve.verifier_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.verifier_spec
