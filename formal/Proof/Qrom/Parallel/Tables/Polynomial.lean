module

public import Proof.Qrom.Parallel.Tables.Coefficients

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open Spec Stopped Curves Certificate

private theorem cross_le (x y : ℝ≥0∞) : 2*x*y ≤ x^2+y^2 := by
  wlog h : x ≤ y generalizing x y
  · rw [mul_right_comm, add_comm]
    exact this y x (le_of_not_ge h)
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  calc 2*x*(x+d) ≤ 2*x*(x+d) + d^2 := le_self_add
    _ = x^2 + (x+d)^2 := by ring

private theorem three (a b c : ℝ≥0∞) : (a+b+c)^2 ≤ 3*a^2 + 3*b^2 + 3*c^2 := by
  calc (a+b+c)^2 = a^2+b^2+c^2 + (2*a*b + 2*a*c + 2*b*c) := by ring
    _ ≤ a^2+b^2+c^2 + ((a^2+b^2) + (a^2+c^2) + (b^2+c^2)) :=
      add_le_add le_rfl (add_le_add (add_le_add (cross_le a b) (cross_le a c)) (cross_le b c))
    _ = _ := by ring

theorem polynomial (p : Profile) (P q : ℕ) (k e : ℕ)
    (ha : 3 * (slope p + 1)^2 * 2^160 ≤ k * 2^(2*208))
    (hb : 3 * (offset p + 4098)^2 * 2^e ≤ 1 * 2^(2*208)) :
    curve p P q ≤ k * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^160 +
      3 * P * q * limit p / 2^160 + (2 : ℝ≥0∞)⁻¹ ^ e := by
  have a : 3 * alpha p^2 ≤ (k : ℝ≥0∞) / 2^160 := by
    refine le_trans (mul_le_mul_right (pow_le_pow_left' (alpha_bracket p).2 2) 3) ?_
    rw [dyad_sq, ← Nat.cast_ofNat (n := 3), dyad_mul]
    exact (dyad_le (e := 2*208) (f := 160) (m := k)).mpr ha
  have b : 3 * floorAmp p^2 ≤ (2 : ℝ≥0∞)⁻¹ ^ e := by
    refine le_trans (mul_le_mul_right (pow_le_pow_left' (floor_bracket p).2 2) 3) ?_
    rw [dyad_sq, ← Nat.cast_ofNat (n := 3), dyad_mul, ← ENNReal.inv_pow, ← one_div,
      ← Nat.cast_one (R := ℝ≥0∞)]
    exact (dyad_le (e := 2*208) (f := e) (m := 1)).mpr hb
  refine min_le_of_right_le ((three ..).trans (add_le_add (add_le_add ?_ ?_) b))
  · rw [mul_pow, mul_pow, Grades.sq_rpow_inv_two]
    calc _ = 3 * alpha p^2 * P * (q : ℝ≥0∞)^2 := by ring
      _ ≤ (k / 2^160 : ℝ≥0∞) * P * (q : ℝ≥0∞)^2 := by gcongr
      _ = _ := by simp only [div_eq_mul_inv]; ring
  · rw [scan, Grades.sq_rpow_inv_two, Nat.cast_mul]
    simp only [div_eq_mul_inv]
    exact le_of_eq (by ring)

theorem standard_closed (P q : ℕ) :
    curve .standard P q ≤ 73 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^160 +
      3 * P * q * 2^20 / 2^160 + (2 : ℝ≥0∞)⁻¹ ^ 84 := by
  simpa only [limit, Nat.cast_pow, Nat.cast_ofNat] using
    polynomial .standard P q 73 84 (by decide +kernel) (by decide +kernel)

theorem automated_closed (P q : ℕ) :
    curve .automated P q ≤ 106 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^160 +
      3 * P * q / 2^160 + (2 : ℝ≥0∞)⁻¹ ^ 84 := by
  simpa only [limit, Nat.cast_one, mul_one, Nat.cast_ofNat] using
    polynomial .automated P q 106 84 (by decide +kernel) (by decide +kernel)

end leanSphincs.QuantumGame.Parallel
