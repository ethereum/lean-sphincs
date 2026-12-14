module

public import Proof.Qrpm.Multi.Arithmetic
public import Proof.Quantum.StaticWave.WotsExposed
public import Proof.Qrpm.Assembly.VerifiedSurrogate

@[expose] public section

/-!
# Static truncation, change of variables and projection costs

Scalar arithmetic only. The probability charges of §§3.1, 3.2 and 5.1, unrounded, as functions
of the actual counts, and their simplifications in the useful range `n ≤ 2^40`:

* `maskCost R = R² (2^-1088 + 2^-511)`: the one global patch of `R` structural rows;
  `maskCost_le`: at most `n 2^-349` for `R ≤ n 2^60`.
* `staticCost p n R = n (w + v + 2^-79 + 2^-240) + maskCost R` (`E_stat`), with the exposed WOTS
  loss `w = qrpmExposedLoss p`, the window loss `v = windowLoss p` and the regularity allowance;
  `staticCost_le`: at most `n 2^-78`.
* `disabledCost S = S² (2^-1087 + 2^-511)` (`E_dis`) for `S` one-block candidate labels;
  `disabledCost_le_sq`: at most `n² 2^-108` for `S ≤ n 2^201`, hence `≤ 2^-28`
  (`disabledCost_le_top`) and `≤ n 2^-68` (`disabledCost_le`).
* `projectionCost p n S = disabledCost S + n publicLoss p` (`E_proj`); `projectionCost_le`:
  at most `n 2^-67`.

Every charge is monotone in its counts (`*_mono`), so a bound on the actual index sets transfers.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves StaticWave StaticWave.Wots
open _root_.leanSphincs.QuantumGame.Qrpm.Load (publicLoss)
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 1200

/-- `E_mask = R² (2^-1088 + 2^-511)`. -/
def maskCost (R : ℕ) : ℝ≥0∞ := (R : ℝ≥0∞) ^ 2 * (((2 : ℝ≥0∞) ^ 1088)⁻¹ + ((2 : ℝ≥0∞) ^ 511)⁻¹)

/-- `E_stat = n (w + v + 2^-79 + 2^-240) + E_mask`. -/
def staticCost (p : Profile) (n R : ℕ) : ℝ≥0∞ :=
  n * (qrpmExposedLoss p + windowLoss p + ((2 : ℝ≥0∞) ^ 79)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹) +
    maskCost R

/-- `E_dis = S² (2^-1087 + 2^-511)`, global injectivity of the single-mask family. -/
def disabledCost (S : ℕ) : ℝ≥0∞ :=
  (S : ℝ≥0∞) ^ 2 * (((2 : ℝ≥0∞) ^ 1087)⁻¹ + ((2 : ℝ≥0∞) ^ 511)⁻¹)

/-- `E_proj = E_dis + n publicLoss`. -/
def projectionCost (p : Profile) (n S : ℕ) : ℝ≥0∞ := disabledCost S + n * publicLoss p

/-! ## Monotonicity -/

theorem maskCost_mono {R R' : ℕ} (h : R ≤ R') : maskCost R ≤ maskCost R' := by
  unfold maskCost; gcongr

theorem staticCost_mono (p : Profile) {n n' R R' : ℕ} (hn : n ≤ n') (hR : R ≤ R') :
    staticCost p n R ≤ staticCost p n' R' := by
  unfold staticCost
  gcongr
  exact maskCost_mono hR

theorem disabledCost_mono {S S' : ℕ} (h : S ≤ S') : disabledCost S ≤ disabledCost S' := by
  unfold disabledCost; gcongr

theorem projectionCost_mono (p : Profile) {n n' S S' : ℕ} (hn : n ≤ n') (hS : S ≤ S') :
    projectionCost p n S ≤ projectionCost p n' S' := by
  unfold projectionCost
  gcongr
  exact disabledCost_mono hS

/-! ## Simplifications -/

theorem maskCost_le {R n : ℕ} (hR : R ≤ n * 2 ^ 60) (hn : n ≤ 2 ^ 40) :
    maskCost R ≤ n * ((2 : ℝ≥0∞) ^ 349)⁻¹ := by
  unfold maskCost
  calc _ ≤ ((n : ℝ≥0∞) * 2 ^ (40 + 2 * 60)) *
        (((2 : ℝ≥0∞) ^ 1088)⁻¹ + ((2 : ℝ≥0∞) ^ 511)⁻¹) := by
        gcongr; exact cast_sq_le_users hR hn
    _ = n * (2 ^ 160 * (((2 : ℝ≥0∞) ^ 1088)⁻¹ + ((2 : ℝ≥0∞) ^ 511)⁻¹)) := by ring
    _ ≤ _ := by gcongr; ennreal_num

/-- **`E_stat ≤ n 2^-78`.** -/
theorem staticCost_le (p : Profile) {n R : ℕ} (hR : R ≤ n * 2 ^ 60) (hn : n ≤ 2 ^ 40) :
    staticCost p n R ≤ n * ((2 : ℝ≥0∞) ^ 78)⁻¹ := by
  unfold staticCost
  calc _ ≤ n * (qrpmExposedLoss p + windowLoss p + ((2 : ℝ≥0∞) ^ 79)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹) +
        n * ((2 : ℝ≥0∞) ^ 349)⁻¹ := by gcongr; exact maskCost_le hR hn
    _ = n * (qrpmExposedLoss p + windowLoss p + ((2 : ℝ≥0∞) ^ 79)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ +
        ((2 : ℝ≥0∞) ^ 349)⁻¹) := by ring
    _ ≤ _ := by
        gcongr
        cases p <;> simp only [qrpmExposedLoss, windowLoss] <;> ennreal_num

/-- `E_dis ≤ n² 2^-108` for `S ≤ n 2^201` labels. -/
theorem disabledCost_le_sq {S n : ℕ} (hS : S ≤ n * 2 ^ 201) :
    disabledCost S ≤ (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 108)⁻¹ := by
  have h : (S : ℝ≥0∞) ^ 2 ≤ (n : ℝ≥0∞) ^ 2 * 2 ^ 402 := by
    calc (S : ℝ≥0∞) ^ 2 ≤ ((n : ℝ≥0∞) * 2 ^ 201) ^ 2 := by gcongr; exact cast_le_users hS
      _ = _ := by ring
  unfold disabledCost
  calc _ ≤ (n : ℝ≥0∞) ^ 2 * 2 ^ 402 * (((2 : ℝ≥0∞) ^ 1087)⁻¹ + ((2 : ℝ≥0∞) ^ 511)⁻¹) := by
        gcongr
    _ = (n : ℝ≥0∞) ^ 2 * (2 ^ 402 * (((2 : ℝ≥0∞) ^ 1087)⁻¹ + ((2 : ℝ≥0∞) ^ 511)⁻¹)) := by ring
    _ ≤ _ := by gcongr; ennreal_num

/-- `E_dis ≤ 2^-28` at `n ≤ 2^40`. -/
theorem disabledCost_le_top {S n : ℕ} (hS : S ≤ n * 2 ^ 201) (hn : n ≤ 2 ^ 40) :
    disabledCost S ≤ ((2 : ℝ≥0∞) ^ 28)⁻¹ := by
  have h : (n : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hn
  refine (disabledCost_le_sq hS).trans ((mul_le_mul' (pow_le_pow_left' h 2) le_rfl).trans ?_)
  ennreal_num

/-- `E_dis ≤ n 2^-68` at `n ≤ 2^40`. -/
theorem disabledCost_le {S n : ℕ} (hS : S ≤ n * 2 ^ 201) (hn : n ≤ 2 ^ 40) :
    disabledCost S ≤ n * ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
  have h : (n : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hn
  refine (disabledCost_le_sq hS).trans ?_
  calc (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 108)⁻¹ = n * (n * ((2 : ℝ≥0∞) ^ 108)⁻¹) := by ring
    _ ≤ n * (2 ^ 40 * ((2 : ℝ≥0∞) ^ 108)⁻¹) := by gcongr
    _ ≤ _ := by gcongr; ennreal_num

/-- **`E_proj ≤ n 2^-67`.** -/
theorem projectionCost_le (p : Profile) {S n : ℕ} (hS : S ≤ n * 2 ^ 201) (hn : n ≤ 2 ^ 40) :
    projectionCost p n S ≤ n * ((2 : ℝ≥0∞) ^ 67)⁻¹ := by
  unfold projectionCost
  calc _ ≤ n * ((2 : ℝ≥0∞) ^ 68)⁻¹ + n * publicLoss p := by
        gcongr; exact disabledCost_le hS hn
    _ = n * (((2 : ℝ≥0∞) ^ 68)⁻¹ + publicLoss p) := by ring
    _ ≤ _ := by
        gcongr
        cases p <;> simp only [publicLoss] <;> ennreal_num

end
end leanSphincs.QuantumGame.Multi.Qrpm
