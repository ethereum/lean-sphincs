import Compiler.Keccak.Sponge

/-!
# Running a segment of Verity's Keccak circuit symbolically

A segment of `KeccakEngine` instructions runs on a tape: each instruction reads cells of the tape
and pushes one cell. `ssim` runs a segment on symbolic cells: the cells written before the segment
are read only at the addresses `V`, as the variables `Sym.var j`, and the cells it writes are terms
over them. `seg_sound` shows that a run of `ssim` that succeeds describes every real run: when the
tape has `base` cells, the cell at each address `V'[j]` afterwards is the term `es[j]` evaluated on
the cells at `V`. `segOk` is the check; it is decided by the kernel on concrete segments.
-/

namespace Comparison.Ve
open KeccakEngine (Instr kernelEvalInstr)

/-- Terms over the lanes a segment reads. -/
inductive Sym where
  | var (j : Nat)
  | xor (a b : Sym)
  | xorc (a : Sym) (c : BitVec 64)
  | and (a b : Sym)
  | not (a : Sym)
  | rotl (a : Sym) (n : Nat)
  deriving DecidableEq

/-- The value of a term, with `env[j]` for the variable `j`. -/
def Sym.eval (env : List (BitVec 64)) : Sym → BitVec 64
  | var j => env.getD j 0
  | xor a b => a.eval env ^^^ b.eval env
  | xorc a c => a.eval env ^^^ c
  | and a b => a.eval env &&& b.eval env
  | not a => ~~~a.eval env
  | rotl a n => (a.eval env).rotateLeft n

/-- Equality of terms, as the kernel evaluates it quickly. -/
def Sym.beq : Sym → Sym → Bool
  | .var i, .var j => i == j
  | .xor a b, .xor c d => a.beq c && b.beq d
  | .xorc a k, .xorc c l => a.beq c && k == l
  | .and a b, .and c d => a.beq c && b.beq d
  | .not a, .not c => a.beq c
  | .rotl a n, .rotl c m => a.beq c && n == m
  | _, _ => false

theorem Sym.eq_of_beq {a : Sym} : ∀ {b : Sym}, a.beq b = true → a = b := by
  induction a with
  | var i =>
    intro b h
    cases b <;> simp only [Sym.beq, beq_iff_eq, Bool.false_eq_true] at h
    rw [h]
  | xor a b iha ihb =>
    intro c h
    cases c <;> simp only [Sym.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [iha h.1, ihb h.2]
  | xorc a k ih =>
    intro c h
    cases c <;> simp only [Sym.beq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [ih h.1, h.2]
  | and a b iha ihb =>
    intro c h
    cases c <;> simp only [Sym.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [iha h.1, ihb h.2]
  | not a ih =>
    intro c h
    cases c <;> simp only [Sym.beq, Bool.false_eq_true] at h
    rw [ih h]
  | rotl a n ih =>
    intro c h
    cases c <;> simp only [Sym.beq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [ih h.1, h.2]

/-- The position of `k` in a list, counting from `j`. -/
def find (k : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | v :: vs, j => if v = k then some j else find k vs (j + 1)

/-- The term at address `k`: a cell the segment wrote, from address `base` up to `top`, newest
first in `rev`, or a cell at one of the addresses `V`. -/
def look (base top : Nat) (V : List Nat) (rev : List Sym) (k : Nat) : Option Sym :=
  if base ≤ k then (if k < top then rev[top - 1 - k]? else none) else (find k V 0).map Sym.var

/-- One instruction on symbolic cells, with `top` the length of the tape. -/
def sstep (base top : Nat) (V : List Nat) (rev : List Sym) : Instr → Option (List Sym)
  | .xor a b =>
    match look base top V rev a, look base top V rev b with
    | some x, some y => some (x.xor y :: rev)
    | _, _ => none
  | .xor_const a c =>
    match look base top V rev a with
    | some x => some (x.xorc c :: rev)
    | none => none
  | .and a b =>
    match look base top V rev a, look base top V rev b with
    | some x, some y => some (x.and y :: rev)
    | _, _ => none
  | .not a =>
    match look base top V rev a with
    | some x => some (x.not :: rev)
    | none => none
  | .rotl a n =>
    match look base top V rev a with
    | some x => some (x.rotl n :: rev)
    | none => none

/-- A segment on symbolic cells. -/
def ssim (base : Nat) (V : List Nat) : List Instr → Nat → List Sym → Option (List Sym)
  | [], _, rev => some rev
  | i :: is, top, rev =>
    match sstep base top V rev i with
    | some rev' => ssim base V is (top + 1) rev'
    | none => none

/-- The terms at the addresses `V'` are `es`. -/
def lookAll (base top : Nat) (V : List Nat) (rev : List Sym) : List Nat → List Sym → Bool
  | [], [] => true
  | k :: V', e :: es =>
    (match look base top V rev k with
      | some x => x.beq e
      | none => false) && lookAll base top V rev V' es
  | _, _ => false

/-- The segment `code`, started on a tape of `base` cells, writes a cell for each instruction and
leaves the terms `es` at the addresses `V'`. -/
def segOk (code : Array Instr) (base : Nat) (V V' : List Nat) (es : List Sym) : Bool :=
  match ssim base V code.toList base [] with
  | some rev => rev.length == code.size && lookAll base (base + code.size) V rev V' es
  | none => false

/-! ### Soundness -/

theorem getD_push (a : Array (BitVec 64)) (x : BitVec 64) (k : Nat) :
    (a.push x).getD k 0 = if k = a.size then x else a.getD k 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem find_spec {k : Nat} : ∀ {V : List Nat} {j0 j : Nat}, find k V j0 = some j →
    j0 ≤ j ∧ V[j - j0]? = some k
  | [], _, _, h => nomatch h
  | v :: vs, j0, j, h => by
    unfold find at h
    split at h
    · cases h
      simp_all
    · obtain ⟨h1, h2⟩ := find_spec h
      refine ⟨by omega, ?_⟩
      rw [show j - j0 = (j - (j0 + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact h2

/-- The cells of `mem` after a partial run of the segment from `mem0`, whose length is `base`. -/
structure Inv (base : Nat) (V : List Nat) (mem0 mem : Array (BitVec 64)) (rev : List Sym) : Prop where
  size : mem.size = base + rev.length
  old : ∀ k < base, mem.getD k 0 = mem0.getD k 0
  cells : ∀ j (h : j < rev.length),
    mem.getD (base + rev.length - 1 - j) 0 = rev[j].eval (V.map (mem0.getD · 0))

theorem look_sound {base : Nat} {V : List Nat} {mem0 mem : Array (BitVec 64)} {rev : List Sym}
    (inv : Inv base V mem0 mem rev) {k : Nat} {e : Sym}
    (h : look base (base + rev.length) V rev k = some e) :
    mem.getD k 0 = e.eval (V.map (mem0.getD · 0)) := by
  unfold look at h
  split at h
  · split at h
    · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
      rw [← inv.cells _ hj]
      congr 1
      omega
    · cases h
  · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, hk⟩ := find_spec hj
    rw [Nat.sub_zero] at hk
    obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.mp hk
    rw [inv.old k (by omega), Sym.eval, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hl, hv]
    rfl

theorem push_inv {base : Nat} {V : List Nat} {mem0 mem : Array (BitVec 64)} {rev : List Sym}
    (inv : Inv base V mem0 mem rev) (e : Sym) {x : BitVec 64}
    (hx : x = e.eval (V.map (mem0.getD · 0))) : Inv base V mem0 (mem.push x) (e :: rev) where
  size := by rw [Array.size_push, inv.size, List.length_cons, Nat.add_assoc]
  old k hk := by
    rw [getD_push]
    split
    · have := inv.size; omega
    · exact inv.old k hk
  cells j hj := by
    have hs := inv.size
    rw [List.length_cons] at hj ⊢
    rw [getD_push]
    split
    · have : j = 0 := by omega
      subst this
      exact hx
    · cases j with
      | zero => omega
      | succ j =>
        rw [List.getElem_cons_succ, ← inv.cells j (by omega)]
        congr 1
        omega

theorem sstep_sound {base : Nat} {V : List Nat} {mem0 mem : Array (BitVec 64)} {rev : List Sym}
    (inv : Inv base V mem0 mem rev) {i : Instr} {rev' : List Sym}
    (h : sstep base (base + rev.length) V rev i = some rev') :
    Inv base V mem0 (kernelEvalInstr mem i) rev' := by
  cases i with
  | xor a b =>
    cases ha : look base (base + rev.length) V rev a <;>
      cases hb : look base (base + rev.length) V rev b <;>
      simp only [sstep, ha, hb, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact push_inv inv _ (by rw [Sym.eval, ← look_sound inv ha, ← look_sound inv hb]; rfl)
  | xor_const a c =>
    cases ha : look base (base + rev.length) V rev a <;>
      simp only [sstep, ha, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact push_inv inv _ (by rw [Sym.eval, ← look_sound inv ha]; rfl)
  | and a b =>
    cases ha : look base (base + rev.length) V rev a <;>
      cases hb : look base (base + rev.length) V rev b <;>
      simp only [sstep, ha, hb, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact push_inv inv _ (by rw [Sym.eval, ← look_sound inv ha, ← look_sound inv hb]; rfl)
  | not a =>
    cases ha : look base (base + rev.length) V rev a <;>
      simp only [sstep, ha, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact push_inv inv _ (by rw [Sym.eval, ← look_sound inv ha]; rfl)
  | rotl a n =>
    cases ha : look base (base + rev.length) V rev a <;>
      simp only [sstep, ha, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact push_inv inv _ (by rw [Sym.eval, ← look_sound inv ha]; rfl)

theorem size_eval (mem : Array (BitVec 64)) (i : Instr) :
    (kernelEvalInstr mem i).size = mem.size + 1 := by
  cases i <;> exact Array.size_push ..

theorem ssim_sound {base : Nat} {V : List Nat} {mem0 : Array (BitVec 64)} :
    ∀ (is : List Instr) {mem : Array (BitVec 64)} {rev rev' : List Sym},
      Inv base V mem0 mem rev → ssim base V is (base + rev.length) rev = some rev' →
      Inv base V mem0 (is.foldl kernelEvalInstr mem) rev'
  | [], _, _, _, inv, h => by cases h; exact inv
  | i :: is, _, rev, _, inv, h => by
    unfold ssim at h
    split at h
    · rename_i rev'' hstep
      have inv' := sstep_sound inv hstep
      have hl : rev''.length = rev.length + 1 := by
        have := inv'.size
        have := inv.size
        rw [size_eval] at *
        omega
      rw [Nat.add_assoc, ← hl] at h
      exact ssim_sound is inv' h
    · cases h

theorem map_look {base : Nat} {V : List Nat} {mem0 mem : Array (BitVec 64)} {rev : List Sym}
    (inv : Inv base V mem0 mem rev) :
    ∀ {V' : List Nat} {es : List Sym}, lookAll base (base + rev.length) V rev V' es = true →
      V'.map (mem.getD · 0) = es.map (Sym.eval (V.map (mem0.getD · 0)))
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | k :: V', e :: es, h => by
    simp only [lookAll, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, map_look inv h2⟩
    split at h1
    · rw [look_sound inv ‹_›, Sym.eq_of_beq h1]
    · cases h1

/-- A checked segment, run on a tape of `base` cells. -/
theorem seg_sound {code : Array Instr} {base : Nat} {V V' : List Nat} {es : List Sym}
    (ok : segOk code base V V' es = true) {mem : Array (BitVec 64)} (hs : mem.size = base) :
    (code.foldl kernelEvalInstr mem).size = base + code.size ∧
      V'.map ((code.foldl kernelEvalInstr mem).getD · 0) =
        es.map (Sym.eval (V.map (mem.getD · 0))) := by
  unfold segOk at ok
  split at ok
  · rename_i rev hsim
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    have inv0 : Inv base V mem mem [] :=
      ⟨by rw [hs]; rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    have inv := ssim_sound code.toList inv0 hsim
    rw [Array.foldl_toList] at inv
    obtain ⟨hl, hall⟩ := ok
    rw [← hl] at hall
    exact ⟨by rw [inv.size, hl], map_look inv hall⟩
  · cases ok

end Comparison.Ve
