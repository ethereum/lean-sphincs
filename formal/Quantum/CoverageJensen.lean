module

public import Quantum.DigestExchange

@[expose] public section

/-!
# The Jensen step: the mean of `(a + √f)²` is at most `(a + √(mean f))²`

Slice S5 of `quantum-security/qrpm-design.md` (§3.8), part 5: the step from the mean price of
the signer's disclosures to the mean of its square root. The game-level charge of §3.8 bounds,
on each table, the probability of the coverage event by `(a + √(c · price))²`, with `a` and `c`
from the hybrid; the average over the tables is then at most `(a + √(c · mean price))²` by the
concavity of the square root, so the mean price of `Quantum/DigestExchange.lean` (at most the
coverage probability) is what enters the closed form. The square root is `x ^ (2⁻¹ : ℝ)` on
`ℝ≥0∞`, as in the event bounds of slice T4, and the mean is `(card Θ)⁻¹ * ∑ θ, …`, as in the
view lemmas of slice S3.

* **Hölder with the constant one.** `sum_rpow_inv_two_le`: `∑ √f ≤ √(∑ f) · √n` over `n`
  elements (Mathlib's `ENNReal.inner_le_Lp_mul_Lq` at the exponents `2, 2`);
  `avg_rpow_inv_two_le`: the mean of `√f` is at most `√` of the mean of `f`.
* **Jensen for `(a + √f)²`.** `avg_sq_add_rpow_inv_two_le`: the mean of `(a + √f)²` is at most
  `(a + √(mean f))²`.
* **The price as a real.** `avg_ofReal_le_of_mean_le`: a bound on the mean of a nonnegative
  rational function (the price) bounds the mean of its `ENNReal.ofReal`;
  `avg_sq_add_rpow_inv_two_ofReal_le`: the mean of `(a + √(c · ofReal (g θ)))²` is at most
  `(a + √(c · ofReal bound))²` when the mean of `g` is at most `bound`.

**What is not here.** The event bound `(a + √(c · price))²` itself and the assembly with the
fraction of tables that are not good, which are the game-level charge of §3.8.

**Status.** This file is elementary inequalities on `ℝ≥0∞`: no security bound is stated. No
theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

section jensen

variable {Θ : Type*} [Fintype Θ]

/-- A square root squared. -/
theorem rpow_inv_two_pow_two (x : ℝ≥0∞) : (x ^ (2⁻¹ : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Hölder with the constant one**: `∑ √f ≤ √(∑ f) · √n`. -/
theorem sum_rpow_inv_two_le (f : Θ → ℝ≥0∞) :
    ∑ θ, f θ ^ (2⁻¹ : ℝ) ≤
      (∑ θ, f θ) ^ (2⁻¹ : ℝ) * (Fintype.card Θ : ℝ≥0∞) ^ (2⁻¹ : ℝ) := by
  have h := ENNReal.inner_le_Lp_mul_Lq univ (fun θ ↦ f θ ^ (2⁻¹ : ℝ)) (fun _ ↦ 1)
    Real.HolderConjugate.two_two
  simp only [mul_one, ENNReal.one_rpow, sum_const, card_univ, nsmul_eq_mul, one_div] at h
  rw [sum_congr rfl fun θ _ ↦ ENNReal.rpow_inv_rpow two_ne_zero (f θ)] at h
  exact h

variable [Nonempty Θ]

/-- The number of elements, as an extended nonnegative real, is not zero. -/
theorem natCast_card_ne_zero : (Fintype.card Θ : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- **The mean of the square roots is at most the square root of the mean.** -/
theorem avg_rpow_inv_two_le (f : Θ → ℝ≥0∞) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ ^ (2⁻¹ : ℝ) ≤
      ((Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ) ^ (2⁻¹ : ℝ) := by
  have hsplit : (Fintype.card Θ : ℝ≥0∞)⁻¹ =
      (Fintype.card Θ : ℝ≥0∞)⁻¹ ^ (2⁻¹ : ℝ) * (Fintype.card Θ : ℝ≥0∞)⁻¹ ^ (2⁻¹ : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hone : (Fintype.card Θ : ℝ≥0∞)⁻¹ ^ (2⁻¹ : ℝ) * (Fintype.card Θ : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.inv_mul_cancel natCast_card_ne_zero (ENNReal.natCast_ne_top _), ENNReal.one_rpow]
  have hmul : (Fintype.card Θ : ℝ≥0∞)⁻¹ ^ (2⁻¹ : ℝ) * (∑ θ, f θ) ^ (2⁻¹ : ℝ) =
      ((Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ) ^ (2⁻¹ : ℝ) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  calc (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ ^ (2⁻¹ : ℝ)
      ≤ (Fintype.card Θ : ℝ≥0∞)⁻¹ *
          ((∑ θ, f θ) ^ (2⁻¹ : ℝ) * (Fintype.card Θ : ℝ≥0∞) ^ (2⁻¹ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_inv_two_le f) zero_le
    _ = (Fintype.card Θ : ℝ≥0∞)⁻¹ ^ (2⁻¹ : ℝ) * (∑ θ, f θ) ^ (2⁻¹ : ℝ) *
          ((Fintype.card Θ : ℝ≥0∞)⁻¹ ^ (2⁻¹ : ℝ) * (Fintype.card Θ : ℝ≥0∞) ^ (2⁻¹ : ℝ)) := by
        conv_lhs => rw [hsplit]
        ring
    _ = ((Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ) ^ (2⁻¹ : ℝ) := by
        rw [hone, mul_one, hmul]

/-- **Jensen for `(a + √f)²`**: the mean is at most `(a + √(mean f))²`. -/
theorem avg_sq_add_rpow_inv_two_le (a : ℝ≥0∞) (f : Θ → ℝ≥0∞) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, (a + f θ ^ (2⁻¹ : ℝ)) ^ 2 ≤
      (a + ((Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ) ^ (2⁻¹ : ℝ)) ^ 2 := by
  have hcard : (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ : ℝ≥0∞) * a ^ 2) = a ^ 2 := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel natCast_card_ne_zero (ENNReal.natCast_ne_top _),
      one_mul]
  calc (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, (a + f θ ^ (2⁻¹ : ℝ)) ^ 2
      = (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ : ℝ≥0∞) * a ^ 2) +
          (Fintype.card Θ : ℝ≥0∞)⁻¹ * (2 * a * ∑ θ, f θ ^ (2⁻¹ : ℝ)) +
          (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ := by
        simp only [add_sq, rpow_inv_two_pow_two, sum_add_distrib, sum_const, card_univ,
          nsmul_eq_mul, ← mul_sum]
        ring
    _ = a ^ 2 + 2 * a * ((Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ ^ (2⁻¹ : ℝ)) +
          (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ := by
        rw [hcard]
        ring
    _ ≤ a ^ 2 + 2 * a * ((Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ) ^ (2⁻¹ : ℝ) +
          (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ := by
        gcongr
        exact avg_rpow_inv_two_le f
    _ = (a + ((Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ) ^ (2⁻¹ : ℝ)) ^ 2 := by
        rw [add_sq, rpow_inv_two_pow_two]

/-- **A bound on the mean of a nonnegative rational function bounds the mean of its real
image.** -/
theorem avg_ofReal_le_of_mean_le (g : Θ → ℚ) (hg : ∀ θ, 0 ≤ g θ) {bound : ℚ}
    (h : (∑ θ, g θ) / Fintype.card Θ ≤ bound) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, ENNReal.ofReal (g θ) ≤ ENNReal.ofReal bound := by
  have hcast : ((∑ θ, g θ : ℚ) : ℝ) / Fintype.card Θ ≤ bound := by exact_mod_cast h
  rw [← ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ Rat.cast_nonneg.2 (hg θ),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)), ← Rat.cast_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_eq_div]
  exact hcast

/-- **Jensen at a rational price**: when the mean of `g` is at most `bound`, the mean of
`(a + √(c · ofReal (g θ)))²` is at most `(a + √(c · ofReal bound))²`. -/
theorem avg_sq_add_rpow_inv_two_ofReal_le (a c : ℝ≥0∞) (g : Θ → ℚ) (hg : ∀ θ, 0 ≤ g θ)
    {bound : ℚ} (h : (∑ θ, g θ) / Fintype.card Θ ≤ bound) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, (a + (c * ENNReal.ofReal (g θ)) ^ (2⁻¹ : ℝ)) ^ 2 ≤
      (a + (c * ENNReal.ofReal bound) ^ (2⁻¹ : ℝ)) ^ 2 := by
  refine (avg_sq_add_rpow_inv_two_le a fun θ ↦ c * ENNReal.ofReal (g θ)).trans ?_
  rw [← mul_sum, mul_left_comm]
  gcongr
  exact avg_ofReal_le_of_mean_le g hg h

end jensen

end leanSphincs.Quantum

end
