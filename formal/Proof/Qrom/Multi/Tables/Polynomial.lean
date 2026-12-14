module

public import Proof.Qrom.Multi.Tables.Data

@[expose] public section

/-!
# Closed forms of the rows

`3 (a² + b² + c²) ≥ (a + b + c)²` on the three terms of `rawAt_eq`, with `3 α² ≤ c1 / 2^160` and
`3 β² ≤ 2^-floorBits` checked on integers.
-/

namespace leanSphincs.QuantumGame.Multi

open Spec Stopped Curves Parallel.Certificate
open scoped ENNReal

namespace Tables

theorem polyTest_valid (p : Profile) (l : Policy) : ∀ k : Fin 4, polyTest p l k = true := by
  cases p <;> cases l <;> decide +kernel

theorem cross_le (x y : ℝ≥0∞) : 2*x*y ≤ x^2+y^2 := by
  wlog h : x ≤ y generalizing x y
  · rw [mul_right_comm, add_comm]
    exact this y x (le_of_not_ge h)
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  calc 2*x*(x+d) ≤ 2*x*(x+d) + d^2 := le_self_add
    _ = x^2 + (x+d)^2 := by ring

theorem sq_add_three_le (a b c : ℝ≥0∞) : (a+b+c)^2 ≤ 3*a^2 + 3*b^2 + 3*c^2 := by
  calc (a+b+c)^2 = a^2+b^2+c^2 + (2*a*b + 2*a*c + 2*b*c) := by ring
    _ ≤ a^2+b^2+c^2 + ((a^2+b^2) + (a^2+c^2) + (b^2+c^2)) :=
      add_le_add le_rfl (add_le_add (add_le_add (cross_le a b) (cross_le a c)) (cross_le b c))
    _ = _ := by ring

theorem row_closed (p : Profile) (l : Policy) (k : Fin 4) (P q : ℕ) :
    rowRaw p l k P q ≤ (↑(c1 p l k * P * q^2) : ℝ≥0∞) / 2^160 +
      (↑(3 * P * q * limit p) : ℝ≥0∞) / 2^160 + ((2 : ℝ≥0∞)^(floorBits p l k))⁻¹ := by
  have h := polyTest_valid p l k
  simp only [polyTest, decide_eq_true_eq] at h
  have a : 3 * alpha (users k) (rowPrice p l k) ^ 2 ≤ (c1 p l k : ℝ≥0∞) / 2^160 := by
    refine le_trans (mul_le_mul_right (pow_le_pow_left' (alpha_bracket p l k).2 2) 3) ?_
    rw [dyad_sq, ← Nat.cast_ofNat (n := 3), dyad_mul, show 2 * 208 = 416 from rfl]
    exact (dyad_le (e := 416) (f := 160) (m := c1 p l k)).mpr h.1
  have b : 3 * beta p (users k) (rowCap p l k) (rowPrice p l k) ^ 2 ≤
      ((2 : ℝ≥0∞)^(floorBits p l k))⁻¹ := by
    refine le_trans (mul_le_mul_right (pow_le_pow_left' (beta_bracket p l k).2 2) 3) ?_
    rw [dyad_sq, ← Nat.cast_ofNat (n := 3), dyad_mul, show 2 * 208 = 416 from rfl,
      ← one_div, ← Nat.cast_one (R := ℝ≥0∞)]
    exact (dyad_le (e := 416) (f := floorBits p l k) (m := 1)).mpr (by rw [one_mul]; exact h.2)
  clear h
  rw [rowRaw, rawAt_eq]
  refine (sq_add_three_le ..).trans (add_le_add (add_le_add ?_ ?_) b)
  · rw [mul_pow, mul_pow, Grades.sq_rpow_inv_two]
    calc _ = 3 * alpha (users k) (rowPrice p l k) ^ 2 * P * (q : ℝ≥0∞)^2 := by ring
      _ ≤ ((c1 p l k : ℝ≥0∞) / 2^160) * P * (q : ℝ≥0∞)^2 := by gcongr
      _ = _ := by rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]; simp only [div_eq_mul_inv]; ring
  · rw [scanAmp, Parallel.scan, Grades.sq_rpow_inv_two]
    simp only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
    exact le_of_eq (by ring)

end Tables

/-- **Closed form** on every population `0 < n ≤ users k` at its policy cap, all widths and
depths. -/
theorem curve_closed (p : Profile) (l : Policy) (k : Fin 4) {n P q : ℕ} (hn : 0 < n)
    (hu : n ≤ users k) :
    curve p n (cap p n l) P q ≤ min 1 ((↑(c1 p l k * P * q^2) : ℝ≥0∞) / 2^160 +
      (↑(3 * P * q * Stopped.limit p) : ℝ≥0∞) / 2^160 + ((2 : ℝ≥0∞)^(floorBits p l k))⁻¹) :=
  min_le_min le_rfl ((Tables.raw_le_row p l k hn hu).trans (Tables.row_closed p l k P q))

end leanSphincs.QuantumGame.Multi
