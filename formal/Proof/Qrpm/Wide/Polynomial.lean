module

public import Proof.Qrpm.Wide.Security
public import Proof.Qrpm.Parallel.Curve
public import Proof.Qrpm.Parallel.Tables.Work

/-!
# Explicit formulas for the wide curve

`wideCurve p d W` is at most `(3 c² d W + 1728 W L) / 2^160 + 3 / 2^(2 wideFloorExp)`
(`wide_polynomial`), and at most the parallel curve at any width `P` and depth `q` with
`d W ≤ P q²` and `W ≤ P q` (`wideCurve_le_curve`). The second comparison reads the half bound
off the parallel tables: at most `2^40` rounds and `2^108` (standard) or `2^107` (automated)
slots per direction give at most `1/2` with the slots doubled (`wide_depth40_half_coherent`).
-/

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec Stopped
open scoped ENNReal

private theorem depth_sq (p : Profile) (n : ℕ) :
    (coeff p * depthAmp n 1) ^ 2 = ((n * coeff p ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 160 := by
  unfold depthAmp
  rw [Nat.cast_one, one_mul, div_eq_mul_inv, mul_pow, mul_pow, Grades.sq_rpow_inv_two]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [div_eq_mul_inv, show ((2 : ℝ≥0∞) ^ 160)⁻¹ = ((2 : ℝ≥0∞) ^ 80)⁻¹ ^ 2 by
    simp only [ENNReal.inv_pow, ← pow_mul]]
  ring

private theorem work_sq (p : Profile) (W : ℕ) :
    (24 * workAmp p W 1) ^ 2 = ((W * limit p * 24 ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 160 := by
  unfold workAmp
  rw [mul_pow, Grades.sq_rpow_inv_two]
  push_cast
  rw [div_eq_mul_inv]
  ring

private theorem three (a b c : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) :
    (a+b+c)^2 ≤ 3*a^2 + 3*b^2 + 3*c^2 := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  norm_cast
  calc (a+b+c)^2 = a^2+b^2+c^2 + (2*a*b + 2*a*c + 2*b*c) := by ring
    _ ≤ a^2+b^2+c^2 + ((a^2+b^2) + (a^2+c^2) + (b^2+c^2)) :=
      add_le_add le_rfl (add_le_add (add_le_add (two_mul_le_add_sq a b)
        (two_mul_le_add_sq a c)) (two_mul_le_add_sq b c))
    _ = _ := by ring

theorem wide_polynomial (p : Profile) (d W : ℕ) :
    wideCurve p d W ≤ (3 * (coeff p : ℝ≥0∞) ^ 2 * d * W + 1728 * W * limit p) / 2 ^ 160 +
      3 / 2 ^ (2 * wideFloorExp p) := by
  unfold wideCurve wideRaw
  refine min_le_of_right_le ((three _ _ _ ?_ ?_ (by finiteness)).trans ?_)
  · unfold depthAmp
    finiteness
  · unfold workAmp
    finiteness
  rw [depth_sq, work_sq, ← ENNReal.inv_pow, ← pow_mul, Nat.mul_comm (wideFloorExp p)]
  simp only [div_eq_mul_inv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem wide_standard_closed (d W : ℕ) :
    wideCurve .standard d (2 * W) ≤
      (5400 * (d : ℝ≥0∞) * W + 3456 * W * 2 ^ 20) / 2 ^ 160 + 3 / 2 ^ 62 := by
  apply (wide_polynomial .standard d (2 * W)).trans_eq
  simp only [coeff, wideFloorExp, limit, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem wide_automated_closed (d W : ℕ) :
    wideCurve .automated d (2 * W) ≤
      (7776 * (d : ℝ≥0∞) * W + 3456 * W) / 2 ^ 160 + 3 / 2 ^ 62 := by
  apply (wide_polynomial .automated d (2 * W)).trans_eq
  simp only [coeff, wideFloorExp, limit, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, div_eq_mul_inv]
  ring

/-- `x ≤ y` from `x² ≤ y²`. -/
private theorem le_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  have h' := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
  rwa [Grades.rpow_inv_two_sq, Grades.rpow_inv_two_sq] at h'

/-- **The wide curve below a parallel curve**: the depth rows need `d W ≤ P q²`, the work rows
`W ≤ P q`. -/
theorem wideRaw_le_raw (p : Profile) {d W P q : ℕ} (hd : d * W ≤ P * q * q) (hw : W ≤ P * q) :
    wideRaw p d W ≤ raw p P q := by
  unfold wideRaw raw
  refine pow_le_pow_left' (add_le_add (add_le_add ?_ ?_)
    (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (floorExp_le_wideFloorExp p)))) 2
  · refine le_of_sq_le ?_
    rw [depth_sq, search_sq]
    gcongr
  · refine le_of_sq_le ?_
    rw [work_sq, Grades.sq_rpow_inv_two]
    gcongr ((↑(?_ : ℕ) : ℝ≥0∞) / _)
    calc W * limit p * 24 ^ 2 ≤ P * q * limit p * 24 ^ 2 := by gcongr

theorem wideCurve_le_curve (p : Profile) {d W P q : ℕ} (hd : d * W ≤ P * q * q)
    (hw : W ≤ P * q) : wideCurve p d W ≤ curve p P q :=
  min_le_min le_rfl (wideRaw_le_raw p hd hw)

/-- **The half bound** at most `2^40` rounds and `2^108` (standard) or `2^107` (automated) slots,
with the slots doubled. -/
theorem wide_depth40_half_coherent (p : Profile) {d W : ℕ} (hd : d ≤ 2 ^ 40)
    (hw : W ≤ if p = .standard then 2 ^ 108 else 2 ^ 107) :
    wideCurve p d (2 * W) ≤ 2⁻¹ := by
  let P : ℕ := if p = .standard then 2 ^ 68 else 2 ^ 67
  have hP : P * 2 ^ 40 = if p = .standard then 2 ^ 108 else 2 ^ 107 := by
    simp only [P]
    split_ifs <;> norm_num
  refine (wideCurve_le_curve p (P := 2 * P) (q := 2 ^ 40) ?_ ?_).trans
    (depth40_half_coherent p le_rfl hP.le)
  · calc d * (2 * W) = 2 * (d * W) := by ring
      _ ≤ 2 * (2 ^ 40 * (P * 2 ^ 40)) := by rw [hP]; gcongr
      _ = 2 * P * 2 ^ 40 * 2 ^ 40 := by ring
  · calc 2 * W ≤ 2 * (P * 2 ^ 40) := by rw [hP]; gcongr
      _ = 2 * P * 2 ^ 40 := by ring

end leanSphincs.QuantumGame.Parallel.Qrpm
