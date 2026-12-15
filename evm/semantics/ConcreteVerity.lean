import ConcretePowdr
import VerifierVerity

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec
open EvmYul.EVM (Ξ)

/-- Only the isolated concrete target binds EVMYulLean's FFI to Verity's
Ethereum Keccak circuit. This does not assert correctness of the native code. -/
theorem backend : ffi.KEC = KeccakEngine.keccak256 := rfl

theorem concrete_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image concrete (abi sig p r m n) g out :=
  concrete_of_backend backend sig p r m n hs g hg fits out

theorem ethlib_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (input sig p r m n) g out ↔ Eth.ReturnsData (abi sig p r m n) g out := by
  rw [input_eq, concrete_equivalence sig p r m n hs g hg fits out,
    Eth.verifier_equivalence sig p r m n hs g hg out]

theorem powdr_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (input sig p r m n) g out ↔ Pw.ReturnsData (abi sig p r m n) g out := by
  rw [ethlib_equivalence sig p r m n hs g hg fits out, Pw.ethlib_equivalence sig p r m n hs g hg out]

theorem concrete_spec (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (Evm.call pk m sig) g out ↔
      out = answer (Id.run (simulateQ keccakOracle (Spec.verify pk m sig))) := by
  rw [← evm_verify pk m sig hpk hm hs g hg out]
  exact concrete_equivalence sig _ _ _ _ hs g hg fits out

/-! ## STATICCALL mode

The frame runs with `I_w = false`, as `Ξ` runs the callee of a STATICCALL. -/

theorem static_concrete_equivalence (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) (out : Bytes) :
    StaticReturnsData (abi sig p r m n) g out ↔ Returns image concrete (abi sig p r m n) g out := by
  rw [static_equivalent sound sig p r m n hs g hg fits out, hashes_eq_of_backend backend]

/-- The three interpreters agree in STATICCALL mode: Verity with `I_w = false`, EthLib
with `isStatic` set and powdr without permission to mutate state. -/
theorem static_agreement (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) (out : Bytes) :
    (StaticReturnsData (input sig p r m n) g out ↔ Eth.StaticReturnsData (abi sig p r m n) g out) ∧
    (StaticReturnsData (input sig p r m n) g out ↔ Pw.StaticReturnsData (abi sig p r m n) g out) := by
  rw [input_eq, static_concrete_equivalence sig p r m n hs g hg fits out,
    Eth.static_equivalent Eth.sound sig p r m n hs g hg out, Eth.hashes_eq,
    Pw.static_equivalent Pw.sound sig p r m n hs g hg out, Pw.hashes_eq_of_backend Pw.backend]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem static_concrete_spec (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) (out : Bytes) :
    StaticReturnsData (Evm.call pk m sig) g out ↔
      out = answer (Id.run (simulateQ keccakOracle (Spec.verify pk m sig))) := by
  rw [← evm_verify pk m sig hpk hm hs g hg out]
  exact static_concrete_equivalence sig _ _ _ _ hs g hg fits out

/-- What the caller of a STATICCALL observes of the callee frame, read off `Ξ` itself:
for every large enough recursion bound the frame succeeds with exactly 32 bytes
whose word is the verifier bit, and every successful return of `Ξ` has that output. -/
theorem callee_spec (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) :
    let b := Id.run (simulateQ keccakOracle (Spec.verify pk m sig))
    (∃ bound : Nat, ∀ fuel, bound ≤ fuel → ∃ f o,
      Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default (env true (Evm.call pk m sig)) = .ok (.success f o) ∧
      o.size = 32 ∧ word o.data.toList = (if b then 1 else 0)) ∧
    ∀ fuel f o, Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default (env true (Evm.call pk m sig)) =
      .ok (.success f o) → o.data.toList = answer b := by
  intro b
  have run : Returns image hashes (Evm.call pk m sig) 90938 (answer b) := by
    rw [hashes_eq_of_backend backend]
    exact (evm_verify pk m sig hpk hm hs 90938 le_rfl _).mpr rfl
  obtain ⟨⟨bound, h⟩, iff⟩ := of_execution (static := true) (execute sound hg fits run)
  refine ⟨⟨bound, fun fuel hb => ?_⟩, fun fuel f o hf => ?_⟩
  · obtain ⟨f, hf⟩ := h fuel hb
    refine ⟨f, _, hf, ?_, ?_⟩
    · change (answer b).toArray.size = 32
      simp [answer, bytes, length_be]
    · change word (answer b) = _
      exact word_bytes _
  · refine (iff _).mp ⟨fuel, f, ?_⟩
    rw [hf]

end Comparison.Ve

/-- info: 'Comparison.Ve.powdr_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.powdr_equivalence

/-- info: 'Comparison.Ve.concrete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.concrete_spec

/-- info: 'Comparison.Ve.static_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.static_agreement

/-- info: 'Comparison.Ve.static_concrete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.static_concrete_spec

/-- info: 'Comparison.Ve.callee_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.callee_spec
