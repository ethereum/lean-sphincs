module

public import Proof.Geas.Layout

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec SmallStep

/-- The instruction machine reads the raw bytes, not the table. Control flow,
including jump-destination validation, is exactly the Solidity proof's machine.
Straight-line opcodes additionally include PC, XOR, MLOAD, and MSTORE8. -/
def exec1 (code : Bytes) (H : Hashes Id) (c : Input) (s : Cfg) : Option Out :=
  let k := opAt code s.pc
  if k = 86 ∨ k = 87 ∨ k = 243 ∨ k = 253 then SmallStep.exec1 code H c s else
    let arg := if k = 88 then s.pc else immAt code s.pc
    match straight H c ⟨s.stk, s.mem, 0, 0⟩ ⟨k, arg⟩ with
    | none => none
    | some r =>
      let t := max s.top r.top
      let fee := r.cost + expand s.top t
      if r.stk.length ≤ 1024 ∧ fee ≤ s.gas then
        some (.next ⟨s.pc + 1 + width k, r.stk, r.mem, t, s.gas - fee⟩)
      else none

inductive Exec (code : Bytes) (H : Hashes Id) (c : Input) : Cfg → Halt → Prop where
  | halt {s r} : exec1 code H c s = some (.halt r) → Exec code H c s r
  | next {s s' r} : exec1 code H c s = some (.next s') → Exec code H c s' r → Exec code H c s r

variable {code : Bytes} {H : Hashes Id} {c : Input}

theorem Exec.unique {s : Cfg} {r r' : Halt} (h : Exec code H c s r) (k : Exec code H c s r') :
    r = r' := by
  induction h with
  | halt e => cases k with
    | halt f => rw [e] at f; cases f; rfl
    | next f _ => rw [e] at f; cases f
  | next e _ ih => cases k with
    | halt f => rw [e] at f; cases f
    | next f h => rw [e] at f; cases f; exact ih h

/-- A complete memory read has exactly the requested length, including any
zero-extension of a word at the end of the WOTS buffer. -/
def Full (m : Mem) := ∀ i n, (m i n).length = n

theorem full_zero : Full zero := by intro i n; simp [zero]

private theorem full_write {m : Mem} {a size : ℕ} {data : Bytes} (hm : Full m)
    (hd : data.length = size) : Full (write m a size data) := by
  intro i n
  unfold write
  split
  · exact hm i n
  · rename_i h
    simp at h
    unfold Full at hm
    dsimp only
    split_ifs <;> simp only [List.length_append, List.length_take, List.length_drop,
      List.length_nil, hm, hd] <;> omega

private theorem shape {st : List Wd} {m : Mem} {f t : ℕ} {o : Op} {s : State}
    (h : straight H c ⟨st,m,f,t⟩ o = some s) : s.stk.length ≤ st.length + 1 ∧ (Full m → Full s.mem) := by
  unfold straight at h
  dsimp only at h
  split at h
  · cases h; simp
  · cases h; simp
  · cases h; exact ⟨by simp; omega, fun h => full_write h rfl⟩
  · cases h; simp
  · obtain ⟨le, mem⟩ := step_shape h
    refine ⟨le, fun hm => ?_⟩
    rcases mem with e | ⟨_,_,_,e,len⟩
    · rwa [e]
    · rw [e]; exact full_write hm len

private theorem fold_full {ops : List Op} {s r : State}
    (h : ops.foldlM (straight H c) s = some r) (hm : Full s.mem) : Full r.mem := by
  induction ops generalizing s with
  | nil => cases h; exact hm
  | cons o os ih =>
    rw [List.foldlM_cons] at h
    cases e : straight H c s o with
    | none => rw [e] at h; cases h
    | some next => rw [e] at h; exact ih h ((shape e).2 hm)

theorem Body.full {pc st m q exit xs u fee} (h : Body H c pc st m q exit xs u fee) : Full m → Full u := by
  obtain ⟨_,_,_,_,e,_⟩ := h.run
  exact fold_full e

theorem Steps.full {pc st m q xs u fee} (h : Steps H c pc st m q xs u fee) : Full m → Full u := by
  induction h with
  | refl => exact id
  | line b | jump b _ | branch b _ => exact b.full
  | trans _ _ i j => exact j ∘ i
  | more _ _ ih => exact ih

private theorem frame (st : List Wd) (m : Mem) (f t : ℕ) (o : Op) :
    straight H c ⟨st,m,f,t⟩ o = (straight H c ⟨st,m,0,0⟩ o).map
      fun r => ⟨r.stk,r.mem,f+r.cost,max t r.top⟩ := by
  cases o with
  | mk k i =>
    unfold straight
    dsimp only
    split <;> simp [touch, step_frame (cost := f) (top := t)]

theorem split_step {st : List Wd} {m : Mem} {f t : ℕ} {o : Op} {s : State}
    (h : straight H c ⟨st,m,f,t⟩ o = some s) :
    ∃ r, straight H c ⟨st,m,0,0⟩ o = some r ∧ s = ⟨r.stk,r.mem,f+r.cost,max t r.top⟩ ∧
      r.stk.length ≤ st.length + 1 := by
  rw [frame, Option.map_eq_some_iff] at h
  obtain ⟨r,e,rfl⟩ := h
  exact ⟨r,e,rfl,(shape e).1⟩

theorem fold_mono {ops : List Op} {s r : State} (h : ops.foldlM (straight H c) s = some r) :
    s.cost ≤ r.cost ∧ s.top ≤ r.top := by
  induction ops generalizing s with
  | nil => cases h; exact ⟨le_rfl,le_rfl⟩
  | cons o os ih =>
    rw [List.foldlM_cons] at h
    cases e : straight H c s o with
    | none => rw [e] at h; cases h
    | some next =>
      rw [e] at h
      obtain ⟨_, _, eq, _⟩ := split_step e
      have h' := ih h
      rw [eq] at h'
      dsimp only at h'; omega

end leanSphincs.Evm.Geas
