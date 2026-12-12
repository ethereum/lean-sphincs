module

public import Comparison.Bridge

@[expose] public section
namespace Comparison.Bridge
open leanSphincs leanSphincs.Evm Spec

theorem read_tag {bs : List UInt8} {a : ByteArray} {i : Nat} {t : UInt8} {tl : List UInt8}
    (ha : a = ⟨bs.toArray⟩) (hat : At bs i (t :: tl)) : ∃ h : i < a.size, a[i] = t := by
  obtain ⟨rest, h⟩ := hat
  have lt : i < bs.length := by
    have l := congrArg List.length h
    simp only [List.length_drop, List.length_append, List.length_cons] at l
    omega
  subst a
  refine ⟨by simpa [ByteArray.size] using lt, ?_⟩
  have head := congrArg List.head? h
  simpa [ByteArray.getElem_eq_getElem_data, List.head?_drop, lt] using head

variable {H : Hashes Id} {c : Input} {s t : State} {o : Op}

theorem push_step (lo : 95 ≤ o.tag) (hi : o.tag ≤ 127) (h : step H c s o = some t) :
    t = { s with stk := BitVec.ofNat 256 (o.imm % 256 ^ o.width) :: s.stk,
                 cost := s.cost + if o.tag = 95 then 2 else 3 } := by
  simp [step, lo, hi] at h
  exact h.symm

theorem dup_step (lo : 128 ≤ o.tag) (hi : o.tag ≤ 143) (h : step H c s o = some t) :
    ∃ v, s.stk[o.tag - 128]? = some v ∧ t = { s with stk := v :: s.stk, cost := s.cost + 3 } := by
  simp only [step, show ¬ o.tag ≤ 127 by omega, lo, hi] at h
  cases hv : s.stk[o.tag - 128]? with
  | none => simp [hv] at h
  | some v => simp [hv] at h; subst h; exact ⟨v, rfl, rfl⟩

theorem swap_step (lo : 144 ≤ o.tag) (hi : o.tag ≤ 159) (h : step H c s o = some t) :
    ∃ x xs y, s.stk = x :: xs ∧ xs[o.tag - 144]? = some y ∧
      t = { s with stk := y :: xs.set (o.tag - 144) x, cost := s.cost + 3 } := by
  simp only [step, show ¬ o.tag ≤ 127 by omega, show ¬ o.tag ≤ 143 by omega,
    show o.tag ≠ 91 by omega, show o.tag ≠ 52 by omega, show o.tag ≠ 54 by omega,
    show o.tag ≠ 80 by omega, lo, hi] at h
  rcases hs : s.stk with _ | ⟨x, xs⟩
  · simp [hs] at h
  · cases hy : xs[o.tag - 144]? with
    | none => simp [hs, swap, hy] at h
    | some y =>
      simp [hs, swap, hy] at h
      subst h
      exact ⟨x, xs, y, rfl, hy, rfl⟩

variable {k imm : Nat}

theorem step_bin (hk : k ∈ [1, 2, 3, 16, 17, 18, 20, 22, 23, 26, 27, 28])
    (h : step H c s ⟨k, imm⟩ = some t) :
    ∃ x y ys v, s.stk = x :: y :: ys ∧ bin k x y = some v ∧ t.stk = v :: ys ∧ t.mem = s.mem ∧
      t.cost = s.cost + (if k = 2 then 5 else 3) := by
  obtain ⟨stk, m, cost, top⟩ := s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases stk with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [step, bin] at h <;> subst h <;>
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem step_iszero (h : step H c s ⟨21, imm⟩ = some t) :
    ∃ x ys, s.stk = x :: ys ∧ t.stk = flag (x = 0) :: ys ∧ t.mem = s.mem ∧ t.cost = s.cost + 3 := by
  obtain ⟨stk, m, cost, top⟩ := s
  rcases stk with _ | ⟨x, ys⟩ <;> simp [step] at h
  subst h
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem step_pop (h : step H c s ⟨80, imm⟩ = some t) :
    ∃ x ys, s.stk = x :: ys ∧ t.stk = ys ∧ t.mem = s.mem ∧ t.cost = s.cost + 2 := by
  obtain ⟨stk, m, cost, top⟩ := s
  rcases stk with _ | ⟨x, ys⟩ <;> simp [step] at h
  subst h
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem step_push {v : Wd} {cost : Nat} (hk : k = 91 ∨ k = 52 ∨ k = 54)
    (hv : (k = 52 → v = c.value) ∧ (k = 54 → v = BitVec.ofNat 256 c.data.length))
    (hc : cost = if k = 91 then 1 else 2)
    (h : step H c s ⟨k, imm⟩ = some t) :
    t.stk = (if k = 91 then s.stk else v :: s.stk) ∧ t.mem = s.mem ∧ t.cost = s.cost + cost := by
  obtain ⟨stk, m, cost, top⟩ := s
  rcases hk with rfl | rfl | rfl <;> simp [step] at h <;> subst h <;> subst hc <;>
    simp [hv.1, hv.2]

theorem enc_of (hk : o.tag ≤ 95) : o.encode = [UInt8.ofNat o.tag] := by
  simp [Op.encode, Op.width, be, show o.tag ≤ 127 by omega, show o.tag - 95 = 0 by omega]

end Comparison.Bridge
