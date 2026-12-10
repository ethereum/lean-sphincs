import Evm.Yul

/-! Reading memory after a write: the part before the write, the overlap, the part after. With
constant offsets `simp` computes every read of the verifier down to the bytes written. -/

namespace leanSphincs.Evm

theorem State.read_zero (s : State) (p : ℕ) : s.read p 0 = [] := rfl

theorem State.read_add (s : State) (p n m : ℕ) : s.read p (n + m) = s.read p n ++ s.read (p + n) m := by
  simp only [State.read, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left; intro i _; simp [Nat.add_assoc]

theorem State.length_read (s : State) (p n : ℕ) : (s.read p n).length = n := by simp [State.read]

/-- A read inside the written bytes. -/
theorem State.read_write_inside (s : State) {p q n : ℕ} (b : Bytes) (h1 : p ≤ q) (h2 : q + n ≤ p + b.length) :
    (s.write p b).read q n = (b.drop (q - p)).take n := by
  refine List.ext_getElem (by simp [State.read]; omega) fun i hi _ ↦ ?_
  simp only [State.read, List.length_map, List.length_range] at hi
  simp only [State.read, State.write, List.getElem_map, List.getElem_range, List.getElem_take,
    List.getElem_drop]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  congr 1; omega

/-- A read away from the written bytes. -/
theorem State.read_write_outside (s : State) {p q n : ℕ} (b : Bytes) (h : q + n ≤ p ∨ p + b.length ≤ q) :
    (s.write p b).read q n = s.read q n := by
  simp only [State.read, State.write]
  apply List.map_congr_left; intro i hi
  simp only [List.mem_range] at hi
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- Any read after a write: before, overlap, after. -/
theorem State.read_write (s : State) (p q n : ℕ) (b : Bytes) :
    (s.write p b).read q n =
      s.read q (min n (p - q)) ++
      (b.drop (q - p)).take (min (q + n) (p + b.length) - max q p) ++
      s.read (max q (p + b.length)) (q + n - max q (p + b.length)) := by
  set a := min n (p - q) with ha
  set m := min (q + n) (p + b.length) - max q p with hm'
  set c := q + n - max q (p + b.length) with hc'
  have hn : n = a + m + c := by omega
  have r1 : (s.write p b).read q a = s.read q a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0]; rfl
    · exact read_write_outside _ _ (.inl (by omega))
  have r2 : (s.write p b).read (q + a) m = (b.drop (q - p)).take m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm]; rfl
    · rw [read_write_inside _ _ (by omega) (by omega)]; congr 2; omega
  have r3 : (s.write p b).read (q + (a + m)) c = s.read (max q (p + b.length)) c := by
    rcases Nat.eq_zero_or_pos c with hc | hc
    · rw [hc]; rfl
    · rw [read_write_outside _ _ (.inr (by omega))]; congr 1; omega
  conv_lhs => rw [hn, read_add, read_add, r1, r2, r3]

theorem State.read_congr {s s' : State} {q n : ℕ} (h : ∀ j, q ≤ j → j < q + n → s'.mem j = s.mem j) :
    s'.read q n = s.read q n := by
  simp only [State.read]
  apply List.map_congr_left; intro i hi; simp at hi; exact h _ (by omega) (by omega)

end leanSphincs.Evm
