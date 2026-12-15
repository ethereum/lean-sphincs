module

public import Comparison.Eth
public import Comparison.ProbeStep

@[expose] public section
namespace Comparison.Eth.Harness.Probe
open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open Nested (F nested)

/-- An actual segment of the caller's execution, indexed by the bytes fetched.
A call includes the run of the child and the resumption, not merely an equality
between the final outcomes of two (possibly failing) frame loops. -/
inductive Trace : F → List UInt8 → F → Prop where
  | done {e} : Trace e [] e
  | next {e x f byte bs} : e.running = true → e.code[e.pc]? = some byte →
      step .dencun e = .ok (.next x) → Trace x bs f → Trace e (byte :: bs) f
  | call {e x child after f : F} {msg : Message .dencun} {a : Address}
      {resume : F → Except EvmError F} {h} {byte bs} :
      e.running = true → e.code[e.pc]? = some byte →
      step .dencun e = .ok (.child x msg resume) → msg.target = some a →
      processMessage .dencun msg x.state x.substate.child = .ok ⟨child, h⟩ →
      resume child = .ok after → Trace after bs f → Trace e (byte :: bs) f

theorem Trace.append {e f t : F} {xs ys : List UInt8} (first : Trace e xs f)
    (last : Trace f ys t) : Trace e (xs ++ ys) t := by
  induction first with
  | done => exact last
  | next r op s _ ih => exact .next r op s (ih last)
  | call r op s target child resume _ ih => exact .call r op s target child resume (ih last)

theorem Trace.loop {e f : F} {bs : List UInt8} (trace : Trace e bs f)
    {bound : Nat} (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ b', runFrame (step .dencun) (step_decreases .dencun) bound (nested bound) e b =
      runFrame (step .dencun) (step_decreases .dencun) bound (nested bound) f b' := by
  induction trace with
  | done => exact ⟨b, rfl⟩
  | next r _ s _ ih =>
    rw [runFrame_next r s]
    exact ih _
  | call r _ s target child resume _ ih =>
    obtain ⟨b', eq⟩ := Nested.runFrame_child (R := nested bound) (b := b) r s
      (fun _ => by unfold nested; rw [target]; exact ⟨_, child⟩) resume
    obtain ⟨b'', eq'⟩ := ih b'
    exact ⟨b'', eq.trans eq'⟩

theorem Trace.gas_le {e f : F} {bs : List UInt8} (trace : Trace e bs f) : f.gas ≤ e.gas := by
  obtain ⟨b, _⟩ := trace.loop (bound := e.gas) (Nat.le_refl _)
  exact b

/-- All bytes in the region must be present, including the final probe. -/
def Region (code : ByteArray) (pc : Nat) (bs : List UInt8) : Prop :=
  ∀ i byte, bs[i]? = some byte → code[pc + i]? = some byte

theorem Region.split {code : ByteArray} {pc : Nat} {xs ys : List UInt8}
    (r : Region code pc (xs ++ ys)) : Region code pc xs ∧ Region code (pc + xs.length) ys := by
  constructor
  · intro i byte h
    have lt := (getElem?_eq_some_iff.mp h).choose
    exact r i byte (by rwa [List.getElem?_append_left lt])
  · intro i byte h
    rw [Nat.add_assoc]
    apply r
    rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem Region.head {code : ByteArray} {pc : Nat} {byte : UInt8} {bs : List UInt8}
    (r : Region code pc (byte :: bs)) : code[pc]? = some byte := r 0 _ rfl

theorem Region.tail {code : ByteArray} {pc : Nat} {byte : UInt8} {bs : List UInt8}
    (r : Region code pc (byte :: bs)) : Region code (pc + 1) bs := by
  intro i b h
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact r (i + 1) b h

/-- Lift the straight-line instruction proofs to actual steps, keeping every
other field of the caller intact. -/
theorem Block.run {e : F} {bs : List UInt8} {left : Nat} {xs ys : List U256}
    (block : Block e.memory bs e.gas xs left ys) (running : e.running = true)
    (code : Region e.code e.pc bs) (stack : e.stack.val = xs) :
    ∃ h, Trace e bs { e with pc := e.pc + bs.length, gas := left, stack := ⟨ys, h⟩ } := by
  generalize hm : e.memory = m, hg : e.gas = g at block
  induction block generalizing e with
  | nil =>
    subst_vars
    exact ⟨e.stack.property, .done⟩
  | @cons byte tail g xs g' ys left zs one _ ih =>
    obtain ⟨hy, s⟩ := one code.head hm hg stack
    obtain ⟨h, tr⟩ := ih (e := { e with pc := e.pc + 1, stack := ⟨ys, hy⟩, gas := g' })
      running code.tail rfl hm rfl
    refine ⟨h, .next running code.head s ?_⟩
    simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] at tr ⊢
    exact tr

end Comparison.Eth.Harness.Probe
