module

public import Proof.Geas.Run

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec SmallStep

/-- Check every instruction width, including the annotation used to implement PC. -/
def formed : ℕ → List Op → Bool
  | _, [] => true
  | pc, o :: ops =>
    (decide (o.tag < 256 ∧ o.tag ≠ 86 ∧ o.tag ≠ 87 ∧ o.tag ≠ 243 ∧ o.tag ≠ 253) &&
     (if o.tag = 88 then o.imm == pc else decide (o.imm < 256^o.width))) &&
    formed (pc + o.encode.length) ops

def Piece.bytes (b : Piece) : Bytes :=
  b.ops.flatMap Op.encode ++ if b.exit = 0 then [] else [UInt8.ofNat b.exit]

def Table.bytes : Table → Bytes
  | .leaf _ b => b.bytes
  | .fork _ l r => l.bytes ++ r.bytes

def Table.valid : Table → ℕ → ℕ → Bool
  | .leaf pc b, lo, hi => (pc == lo && b.next == hi && lo + b.bytes.length == hi &&
      [0, 86, 87, 243, 253].contains b.exit) && formed pc b.ops
  | .fork cut l r, lo, hi => l.valid lo cut && r.valid cut hi

private theorem formed_tag {pc : ℕ} {ops : List Op} (h : formed pc ops = true) :
    ∀ o ∈ ops, o.tag < 256 := by
  induction ops generalizing pc with
  | nil => simp
  | cons a as ih =>
    simp only [formed, Bool.and_eq_true, decide_eq_true_eq] at h
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact h.1.1.1
    · exact ih h.2 o ho

private theorem Piece.skip {pc : ℕ} {b : Piece} (h : formed pc b.ops = true)
    (hx : b.exit ∈ [0,86,87,243,253]) (tail : Bytes) (d : ℕ) :
    scan 0 (b.bytes ++ tail) (b.bytes.length + d) = scan 0 tail d := by
  rw [Piece.bytes, List.append_assoc, List.length_append, Nat.add_assoc, scan_ops (formed_tag h)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with e | e | e | e | e <;> rw [e] <;>
    simp [Nat.add_comm 1 d, scan, width]

private theorem Table.skip {t : Table} {lo hi : ℕ} (h : t.valid lo hi = true) :
    lo + t.bytes.length = hi ∧ ∀ tail d, scan 0 (t.bytes ++ tail) (t.bytes.length + d) = scan 0 tail d := by
  induction t generalizing lo hi with
  | leaf pc b =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    exact ⟨h.1.1.2, Piece.skip h.2 h.1.2⟩
  | fork cut l r il ir =>
    rw [Table.valid, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    obtain ⟨sl, fl⟩ := il hl
    obtain ⟨sr, fr⟩ := ir hr
    simp only [bytes, List.length_append, List.append_assoc, ← Nat.add_assoc, sl, sr, true_and]
    intro tail d
    rw [Nat.add_assoc, fl, fr]

/-- Lookup in the balanced table implies a real instruction boundary in the
linear image. No destinations inside PUSH data are admitted. -/
private theorem Table.fetch {t : Table} {lo hi pc : ℕ} {b : Piece} (h : t.valid lo hi = true)
    (get : t.get pc = some b) : formed pc b.ops = true ∧ pc + b.bytes.length = b.next ∧
    ∃ pre post, t.bytes = pre ++ b.bytes ++ post ∧ lo + pre.length = pc ∧
      ∀ tail d, scan 0 (pre ++ tail) (pre.length + d) = scan 0 tail d := by
  induction t generalizing lo hi with
  | leaf p b' =>
    simp only [Table.get] at get
    split at get
    · rename_i eq
      subst p
      cases get
      simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.2, by rw [h.1.1.1.1, h.1.1.1.2, h.1.1.2], [], [], by simp [bytes],
        by simp [h.1.1.1.1], by simp⟩
    · contradiction
  | fork cut l r il ir =>
    rw [Table.valid, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    rw [Table.get] at get
    split at get
    · obtain ⟨a, n, x, y, e, len, s⟩ := il hl get
      exact ⟨a, n, x, y ++ r.bytes, by simp only [bytes, e, List.append_assoc], len, s⟩
    · obtain ⟨a, n, x, y, e, len, s⟩ := ir hr get
      obtain ⟨sl, fl⟩ := Table.skip hl
      refine ⟨a, n, l.bytes ++ x, y, by simp only [bytes, e, List.append_assoc],
        by rw [List.length_append, ← Nat.add_assoc, sl, len], ?_⟩
      intro tail d
      rw [List.append_assoc, List.length_append, Nat.add_assoc, fl, s]

structure Layout (code : Bytes) : Prop where
  valid : listing.valid 0 code.length = true
  image : code = listing.bytes

theorem Layout.fetch {code : Bytes} (lay : Layout code) {pc : ℕ} {b : Piece}
    (get : lookup pc = some b) : formed pc b.ops = true ∧ pc + b.bytes.length = b.next ∧
    ∃ tail, code.drop pc = b.bytes ++ tail := by
  obtain ⟨a,n,x,y,e,len,_⟩ := Table.fetch lay.valid get
  rw [Nat.zero_add] at len
  exact ⟨a,n,y,by rw [lay.image, e, ← len, List.append_assoc, List.drop_left]⟩

theorem Layout.dest {code : Bytes} (lay : Layout code) {pc : ℕ} (dst : target pc = true) :
    isDest code pc = true := by
  unfold target at dst
  cases get : lookup pc with
  | none => simp [get] at dst
  | some b =>
    obtain ⟨_,_,x,y,e,len,s⟩ := Table.fetch lay.valid get
    rw [Nat.zero_add] at len
    have skip := s (b.bytes ++ y) 0
    rw [Nat.add_zero] at skip
    rw [isDest, lay.image, e, List.append_assoc, ← len, skip]
    cases ops : b.ops with
    | nil => simp [get, ops] at dst
    | cons o os =>
      simp [get, ops] at dst
      simp [Piece.bytes, ops, Op.encode, scan, dst]

end leanSphincs.Evm.Geas
