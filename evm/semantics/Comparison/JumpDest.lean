module

public import Comparison.Decode

@[expose] public section
namespace Comparison.Bridge
open leanSphincs leanSphincs.Evm Spec

/-- A successful byte scan must have consumed all the pending PUSH data. -/
private theorem skipped {skip d : Nat} {bs : Bytes} (ok : SmallStep.scan skip bs d = true) :
    skip ≤ d ∧ skip ≤ bs.length ∧ SmallStep.scan 0 (bs.drop skip) (d-skip) = true := by
  induction skip generalizing bs d with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _, ok⟩
  | succ k ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases d with
      | zero => contradiction
      | succ d =>
        obtain ⟨le, len, h⟩ := ih (d := d) (bs := bs) ok
        exact ⟨Nat.succ_le_succ le, Nat.succ_le_succ len, by simpa using h⟩

/-- Transfer a successful local scan to the backend's own destination walk.
The immediate is reconstructed from bytes; no PUSH data can be a destination. -/
private theorem walk {bs : Bytes} {n : Nat} (dest : SmallStep.isDest bs n = true) (P : Nat → Prop)
    (hit : ∀ h : n < (ByteArray.mk bs.toArray).size, (ByteArray.mk bs.toArray)[n] = 91 → P n)
    (pass : ∀ {o : Op} {pc : Nat}, o.tag < 256 → At bs pc o.encode →
      pc + o.encode.length ≤ n → P (pc + o.encode.length) → P pc) : P 0 := by
  suffices ∀ d pc, pc + d = n → SmallStep.scan 0 (bs.drop pc) d = true → P pc from
    this n 0 (Nat.zero_add _) dest
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro pc pos ok
    cases e : bs.drop pc with
    | nil => rw [e] at ok; contradiction
    | cons b rest =>
      rw [e] at ok
      cases d with
      | zero =>
        have hb : b = 91 := UInt8.toNat_inj.mp (of_decide_eq_true (p := b.toNat = 91) ok)
        rw [Nat.add_zero] at pos
        subst pc
        obtain ⟨lt, v⟩ := read_tag (bs := bs) (i := n) (t := b) (tl := []) rfl ⟨rest, e⟩
        exact hit lt (v.trans hb)
      | succ d =>
        let w := SmallStep.width b.toNat
        obtain ⟨le, len, more⟩ := skipped (skip := w) (d := d) (bs := rest) ok
        let o : Op := ⟨b.toNat, toNat (rest.take w)⟩
        have width : o.width = w := (SmallStep.width_tag o).symm
        have enc : o.encode = b :: rest.take w := by
          have size : (rest.take w).length = w := List.length_take_of_le len
          have bytes := be_toNat (rest.take w)
          rw [size] at bytes
          rw [Op.encode, width]
          simp only [o, UInt8.ofNat_toNat, bytes]
        have size : o.encode.length = w+1 := by rw [enc, List.length_cons, List.length_take_of_le len]
        refine pass (o := o) b.toNat_lt ⟨rest.drop w, by rw [e, enc, List.cons_append, List.take_append_drop]⟩
          (by omega) (ih (d-w) (by omega) _ (by omega) ?_)
        rw [size, ← List.drop_drop, e, List.drop_succ_cons]
        exact more

theorem scan {bs : Bytes} {n : Nat} {xs : List Segment} (enc : Encodes xs bs)
    (dest : Dest (assemble xs) n) (P : Nat → Prop)
    (hit : ∀ h : n < (ByteArray.mk bs.toArray).size, (ByteArray.mk bs.toArray)[n] = 91 → P n)
    (pass : ∀ {o : Op} {pc : Nat}, o.tag < 256 → At bs pc o.encode →
      pc + o.encode.length ≤ n → P (pc + o.encode.length) → P pc) : P 0 :=
  walk ((SmallStep.Laid.of_encodes enc).dest dest) P hit pass

theorem Program.scan (p : Program) {n : Nat} (dest : p.dest n) (P : Nat → Prop)
    (hit : ∀ h : n < (ByteArray.mk p.code.toArray).size, (ByteArray.mk p.code.toArray)[n] = 91 → P n)
    (pass : ∀ {o : Op} {pc : Nat}, o.tag < 256 → At p.code pc o.encode →
      pc + o.encode.length ≤ n → P (pc + o.encode.length) → P pc) : P 0 := by
  refine walk (bs := p.code) (n := n) ?_ P hit pass
  cases p with
  | solidity => exact (SmallStep.Laid.of_encodes runtime_encoded).dest dest
  | geas => exact Geas.layout.dest dest

end Comparison.Bridge
