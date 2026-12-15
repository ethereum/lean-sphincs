import ConcreteVerity
import Comparison.FrameAgreement

namespace Comparison
open leanSphincs leanSphincs.Evm Spec

/-- Concrete builds only. The kernel checks the two backend bindings in these
builds; `frame_agreement` states the weaker requirement on the original sources. -/
theorem concrete_frames (static : Bool) (c : Input) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) :
    Observes (Eth.ReturnsDataIn static c g) (Eth.RevertsIn static c g) (evmResult c) ∧
    Observes (Pw.ReturnsDataIn static c g) (Pw.RevertsIn static c g) (evmResult c) ∧
    Observes (Ve.ReturnsDataIn static c g) (Ve.RevertsIn static c g) (evmResult c) := by
  apply frame_agreement _ _ static c g hg fits
  · rw [Pw.hashes_eq_of_backend Pw.backend]; exact fun _ _ => rfl
  · rw [Ve.hashes_eq_of_backend Ve.backend]; exact fun _ _ => rfl

private theorem outcomes {ret : Bytes → Prop} {rev : Prop} {c : Input} {g : Nat}
    (hg : 91194 ≤ g) (h : Observes ret rev (evmResult c)) :
    (rev ↔ SmallStep.Exec deployed concrete c (SmallStep.start g) (.revert [])) ∧
    ∀ out, ret out ↔ SmallStep.Exec deployed concrete c (SmallStep.start g) (.ret out) := by
  constructor
  · rw [h.1, evm_runtime c g hg]
    cases evmResult c <;> simp
  · intro out
    rw [h.2, evm_runtime c g hg]
    cases evmResult c <;> simp [eq_comm]

/-- The outcomes of all three static interpreters compared to instruction-level
execution of the raw 11,918 bytes, for arbitrary calldata and unsigned 256-bit gas. -/
theorem static_runtime (c : Input) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) :
    let localRun := SmallStep.Exec deployed concrete c (SmallStep.start g)
    (Eth.RevertsIn true c g ↔ localRun (.revert [])) ∧
    (Pw.RevertsIn true c g ↔ localRun (.revert [])) ∧
    (Ve.RevertsIn true c g ↔ localRun (.revert [])) ∧
    ∀ out, (Eth.StaticReturnsData c g out ↔ localRun (.ret out)) ∧
      (Pw.StaticReturnsData c g out ↔ localRun (.ret out)) ∧
      (Ve.StaticReturnsData c g out ↔ localRun (.ret out)) := by
  obtain ⟨a, b, d⟩ := concrete_frames true c g hg fits
  obtain ⟨ar, at'⟩ := outcomes hg a
  obtain ⟨br, bt⟩ := outcomes hg b
  obtain ⟨dr, dt⟩ := outcomes hg d
  exact ⟨ar, br, dr, fun out => ⟨at' out, bt out, dt out⟩⟩

section Pins

example (c : Input) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) :
    let exec := SmallStep.Exec (Spec.be 11918 deployedObject) concrete c (SmallStep.start g)
    (Eth.RevertsIn true c g ↔ exec (.revert [])) ∧
    (Pw.RevertsIn true c g ↔ exec (.revert [])) ∧
    (Ve.RevertsIn true c g ↔ exec (.revert [])) ∧
    ∀ out, (Eth.ReturnsDataIn true c g out ↔ exec (.ret out)) ∧
      (Pw.ReturnsDataIn true c g out ↔ exec (.ret out)) ∧
      (Ve.ReturnsDataIn true c g out ↔ exec (.ret out)) :=
  static_runtime c g hg fits

example (pk m sig : Bytes) (hp : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) :
    let b := Id.run (simulateQ keccakOracle (Spec.verify pk m sig))
    (∃ bound : Nat, ∀ fuel, bound ≤ fuel → ∃ f o,
      EvmYul.EVM.Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default
        (Ve.env true (Evm.call pk m sig)) = .ok (.success f o) ∧
      o.size = 32 ∧ word o.data.toList = (if b then 1 else 0)) ∧
    ∀ fuel f o, EvmYul.EVM.Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default
      (Ve.env true (Evm.call pk m sig)) = .ok (.success f o) → o.data.toList = answer b :=
  Ve.callee_spec pk m sig hp hm hs g hg fits

end Pins

end Comparison

/-- info: 'Comparison.static_runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.static_runtime
