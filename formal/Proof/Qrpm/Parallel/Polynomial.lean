module

public import Proof.Qrpm.Parallel.Curve

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec Stopped
open scoped ENNReal NNReal

/-- Beyond the room needed by the proof the search term alone is at least one. -/
theorem curve_large (p : Profile) {P q : ℕ} (hw : 2^135 < P*q) : curve p P q = 1 := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero fun h => by simp [h] at hw
  have hc : 31 ≤ coeff p := by cases p <;> decide
  have h : 2^144 ≤ P*q*q*coeff p^2 := calc
    2^144 ≤ (2^135*1*31^2 : ℕ) := by decide +kernel
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hw.le hq) (Nat.pow_le_pow_left hc _)
  have hl : (1 : ℝ≥0∞) ≤ ↑(P*q*q*coeff p^2) / 2^144 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
    exact_mod_cast h
  rw [← search_sq] at hl
  exact min_eq_left (hl.trans (pow_le_pow_left' (le_self_add.trans le_self_add) 2))

private theorem three (a b c : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) :
    (a+b+c)^2 ≤ 3*a^2 + 3*b^2 + 3*c^2 := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift c to ℝ≥0 using hc
  norm_cast
  calc (a+b+c)^2 = a^2+b^2+c^2 + (2*a*b + 2*a*c + 2*b*c) := by ring
    _ ≤ a^2+b^2+c^2 + ((a^2+b^2) + (a^2+c^2) + (b^2+c^2)) :=
      add_le_add le_rfl (add_le_add (add_le_add (two_mul_le_add_sq a b)
        (two_mul_le_add_sq a c)) (two_mul_le_add_sq b c))
    _ = _ := by ring

theorem polynomial (p : Profile) (P q : ℕ) :
    curve p P q ≤ (3 * (coeff p : ℝ≥0∞)^2 * P * (q : ℝ≥0∞)^2 +
      867 * P * q * limit p) / 2^144 + 3 / 2^(2 * floorExp p) := by
  unfold curve raw
  refine min_le_of_right_le ((three _ _ _ (by finiteness) (by finiteness) (by finiteness)).trans ?_)
  rw [search_sq, Grades.sq_rpow_inv_two, ← ENNReal.inv_pow, ← pow_mul, Nat.mul_comm (floorExp p)]
  simp only [div_eq_mul_inv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem standard_closed (P q : ℕ) :
    curve .standard P q ≤ (2883 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 +
      867 * P * q * 2^17) / 2^144 + 3 / 2^52 := by
  apply (polynomial .standard P q).trans_eq
  simp only [coeff, floorExp, limit, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem automated_closed (P q : ℕ) :
    curve .automated P q ≤ (3675 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 +
      867 * P * q) / 2^144 + 3 / 2^46 := by
  apply (polynomial .automated P q).trans_eq
  simp only [coeff, floorExp, limit, Nat.cast_one, Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem standard_choice_closed (P q : ℕ) :
    curve .standard (2*P) q ≤ (5766 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 +
      1734 * P * q * 2^17) / 2^144 + 3 / 2^52 := by
  apply (standard_closed (2*P) q).trans_eq
  simp only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem automated_choice_closed (P q : ℕ) :
    curve .automated (2*P) q ≤ (7350 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 +
      1734 * P * q) / 2^144 + 3 / 2^46 := by
  apply (automated_closed (2*P) q).trans_eq
  simp only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
  ring

end leanSphincs.QuantumGame.Parallel.Qrpm
