module

public import Proof.Qrpm.Multi.Arithmetic
public import Proof.Quantum.Multi.Tiers

@[expose] public section

/-!
# The polynomial envelope with a separate signing budget

With the signing requests across all users capped at `2^40 * p.limit`, separately from the depth
`q`, the coherent layers give an amplitude on the `q √P / 2^80` scale. The resulting squared
coefficient is rounded only once, up to the next integer.

`wseparateBound p d W` is the same envelope for a wide adversary with `d` rounds and `W` slots:
`(separateCoeff p · d W + 138246 · W · L) / 2^160 + 2^-separateFloor`. The three rows of the amplitude are
squared with the weights `3/8, 3/8, 1/4` (`sq_add_three_le_weighted`): the fixed row `2^20 wideFloor`
(`2^-11` or `2^-17`) fills the additive `2^-separateFloor` (`2^-20` or `2^-32`) exactly, and the depth and work rows lose `8/3` instead of `3`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

private theorem coeffAt_le_tier (p : Profile) {d : ℝ≥0∞} (hd : d ≤ tierPrice p 3) :
    coeffAt d * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤
      (17 + (2^25)⁻¹ + 6 * ((if p = .standard then 1883716328813206 else 563321697999909 : ℕ) : ℝ≥0∞) / 10^12) *
        (1414213562374 / 10^12) := by
  have hs : (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 1414213562374 / 10^12 :=
    root_le_of_le_sq (by ennreal_num)
  let r : Profile → ℕ := fun p ↦ if p = .standard then 1883716328813206 else 563321697999909
  have hr : (6 * (1 + 2^160 * tierPrice p 3 + (2^8)⁻¹)) ^ (2⁻¹ : ℝ) ≤ (r p : ℝ≥0∞) / 10^12 := by
    apply root_le_of_le_sq
    cases p
    · rw [show tierPrice .standard 3 = (564 : ℝ≥0∞) / (1000 * 2^140) from rfl,
        show r .standard = 1883716328813206 from rfl]
      ennreal_num
    · rw [show tierPrice .automated 3 = (807 : ℝ≥0∞) / (1000 * 2^144) from rfl,
        show r .automated = 563321697999909 from rfl]
      ennreal_num
  have hc : coeffAt d ≤ 17 + (2^25)⁻¹ + 6 * ((r p : ℝ≥0∞) / 10^12) :=
    (coeffAt_mono hd).trans (add_le_add le_rfl (mul_le_mul' le_rfl hr))
  rw [mul_div_assoc]
  exact mul_le_mul' hc hs

/-- Integer ceiling of `8/3 (√2 a(d))²` at the largest tier, when `B ≤ n * p.limit` so
`extraFee = 0`. -/
def separateCoeff : Profile → ℕ
  | .standard => 683_341_369
  | .automated => 61_542_052

private theorem separate_coeff_le (p : Profile) {d : ℝ≥0∞} (hd : d ≤ tierPrice p 3) :
    8 * (coeffAt d * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ))^2 ≤ 3 * separateCoeff p := by
  calc _ ≤ 8 * ((17 + (2^25)⁻¹ + 6 * ((if p = .standard then 1883716328813206 else 563321697999909 : ℕ) : ℝ≥0∞) / 10^12) *
        (1414213562374 / 10^12))^2 :=
        mul_le_mul' le_rfl (pow_le_pow_left' (coeffAt_le_tier p hd) 2)
    _ ≤ _ := by
      cases p <;> simp only [separateCoeff, reduceCtorEq, ↓reduceIte] <;> ennreal_num

/-! ## Rounds of any width -/

/-- The additive term `4 · 2^40 · wideFloor²` of the envelope: `2^-20` (standard) or `2^-32`
(automated). -/
def separateFloor : Profile → ℕ
  | .standard => 20
  | .automated => 32

/-- The polynomial envelope for `d` rounds and `W` coherent slots (`2 W` direct slots) with the
signing requests capped separately at `2^40 * p.limit`. -/
noncomputable def wseparateBound (p : Profile) (d W : ℕ) : ℝ≥0∞ :=
  ((separateCoeff p * d * W + 138246 * W * limit p : ℕ) : ℝ≥0∞) / 2^160 + 1 / 2^separateFloor p

/-- Crossing the physical-work ceiling makes the envelope trivial. -/
theorem wseparate_one (p : Profile) {d W : ℕ} (hw : 2 * W > 2^151) :
    1 ≤ wseparateBound p d W := by
  have hu : 2^160 ≤ 138246 * W * limit p := by
    calc (2 : ℕ)^160 ≤ 138246 * 2^150 * 1 := by norm_num
      _ ≤ 138246 * W * limit p := Nat.mul_le_mul (by omega) (one_le_limit p)
  unfold wseparateBound
  refine le_trans ?_ le_self_add
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
  exact_mod_cast hu.trans (Nat.le_add_left _ _)

/-- The unexpanded estimate for `B ≤ 2^40 * p.limit` (`extraFee = 0`), for `d` rounds and `2 W`
slots. -/
theorem wseparate_poly (p : Profile) {d W : ℕ} {x : ℝ≥0∞} (hx : x ≤ tierPrice p 3) :
    ampAt2 p (2^40) (d * (2 * W)) 1 (2 * W) 1 x ^ 2 ≤ wseparateBound p d W := by
  let r := ((d * W : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ)
  let a := coeffAt x * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ)
  have h : ampAt2 p (2^40) (d * (2 * W)) 1 (2 * W) 1 x = a * r / 2^80 +
      161 * (((2 * W * 1 * limit p : ℕ) : ℝ≥0∞) * (2^160)⁻¹) ^ (2⁻¹ : ℝ) +
      ((2^40 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * wideFloor p := by
    unfold ampAt2 a r
    rw [show d * (2 * W) = 2 * (d * W) by ring, Nat.cast_mul 2 (d * W), Nat.cast_two,
      root_mul 2 _]
    simp only [div_eq_mul_inv, Nat.cast_one]
    ring
  rw [h]
  unfold wseparateBound
  rw [Nat.cast_add, ENNReal.add_div]
  refine Multi.Tables.sq_add_three_le_weighted ?_ ?_ ?_
  · rw [div_eq_mul_inv, mul_pow, mul_pow, show r^2 = ((d * W : ℕ) : ℝ≥0∞) from
      Grades.sq_rpow_inv_two _, ← ENNReal.inv_pow, ← pow_mul, show 80 * 2 = 160 from rfl]
    calc _ = 8 * a^2 * (((d * W : ℕ) : ℝ≥0∞) * (2^160)⁻¹) := by ring
      _ ≤ 3 * separateCoeff p * (((d * W : ℕ) : ℝ≥0∞) * (2^160)⁻¹) :=
        mul_le_mul' (separate_coeff_le p hx) le_rfl
      _ = _ := by push_cast; simp only [div_eq_mul_inv]; ring
  · rw [mul_pow, Grades.sq_rpow_inv_two]
    push_cast
    simp only [div_eq_mul_inv]
    calc _ = 414736 * ((W : ℝ≥0∞) * (limit p : ℝ≥0∞) * (2^160)⁻¹) := by ring
      _ ≤ 414738 * ((W : ℝ≥0∞) * (limit p : ℝ≥0∞) * (2^160)⁻¹) :=
        mul_le_mul' (by norm_num) le_rfl
      _ = _ := by ring
  · rw [mul_pow, Grades.sq_rpow_inv_two]
    cases p <;> simp only [wideFloor, separateFloor] <;> ennreal_num

end leanSphincs.QuantumGame.Multi.Qrpm
