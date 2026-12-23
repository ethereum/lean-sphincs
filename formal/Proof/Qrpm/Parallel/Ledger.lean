module

public import Proof.Qrpm.Parallel.Arithmetic
public import Proof.Qrpm.Parallel.Curve
public import Proof.Qrpm.Assembly.GraphCost
public import Proof.Qrpm.Assembly.VerifiedSurrogate
public import Proof.Qrpm.Assembly.SingleEnabled

@[expose] public section

/-!
# The complete square-root ledger, before rounding

Scalar arithmetic only. `u = 2^-160`, `u' = wtU = (1 + 2^-70) u` (the averaged weight of
a single source: a heavy key, two labels at one masked capacity, doubles it on `2^-70` of the keys),
`W = P q`, `x = q √P / 2^80`, `Kp = graphReads p`, `s = p.limit`, `L = Stopped.limit p` and
`S = √((108 W + 18 Kp + 38 s) L u)` (`scanAmp`).
The rows of the ledger are, in order:

| source | amplitude |
|---|---|
| `Book` sector and terminal | `6 q √P √(6 (u + price + 2^-168)) + bookFixed p` |
| `ShadowAggregate` unusable sectors | `√(2^-81 + 2^-1856)` |
| terminal contact | `√((6 W + Kp) u') + S` |
| compressed-to-pruned `WindowCut` | `S + 2^-46` |
| grouped `SingleBound` | `12 √(1 + 2^-70) x + √(Kp u')` |
| `Projection` / `VerifiedSurrogate` | `√(2^-360 + publicLoss p)` |
| `Verified` / `StaticWave` | `√(2^-358 + 2^-95 + 2^-240 + qrpmWotsLoss p + windowLoss p)` |
| two original-permutation comparisons | `(8 q √P + 2^34) / 2^128` |

The leading coefficient uses `12 + 2^-56 + 6 √(6 (1 + ρ + 2^-8)) + 8/2^48 ≤ a`, the work
coefficient `√(6 (1 + 2^-70)) + 2 √108 ≤ 24` with `L ≥ 1`, and the fixed terms, including
`2 √(Kp u')` and `2 √((18 Kp + 38 s) L u)`, sum below `2^-wideFloorExp` (`2^-39` standard, `2^-34`
automated; the parallel curve keeps the rounder `2^-floorExp = 2^-28` of its certified tables).
The single masks are enabled at masked-capacity load two, not one, so no row carries their
`2^-68` collision probability.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec Stopped Curves StaticWave
open _root_.leanSphincs.QuantumGame.Qrpm.GraphCost (graphReads graphReads_add_le)
open _root_.leanSphincs.QuantumGame.Qrpm.Load (publicLoss)
open StaticWave.Wots (qrpmWotsLoss)
open _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint (wtU)
open scoped ENNReal

noncomputable section

/-- `S = √((108 W + 18 Kp + 38 s) L u)`, one physical scan comparison. -/
def scanAmp (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((((108 * (P * q) + 18 * graphReads p + 38 * p.limit) * limit p : ℕ) : ℝ≥0∞) *
    ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- `Book` sector and terminal: `6 q √P √(6 (u + price + 2^-168)) + bookFixed p`. -/
def bookRow (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  6 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * portRate p + bookFixed p

/-- `ShadowAggregate` unusable sectors: `√(2^-81 + 2^-1856)`. -/
def unusableRow : ℝ≥0∞ :=
  (((2 : ℝ≥0∞) ^ 81)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹) ^ (2⁻¹ : ℝ)

/-- Terminal contact via `ShadowGentle`: `√((6 W + Kp) u') + S`. -/
def contactRow (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((6 * ((P * q : ℕ) : ℝ≥0∞) + graphReads p) * wtU) ^ (2⁻¹ : ℝ) + scanAmp p P q

/-- Compressed-to-pruned `WindowCut`: `S + 2^-46`. -/
def windowRow (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  scanAmp p P q + ((2 : ℝ≥0∞) ^ 46)⁻¹

/-- Grouped `SingleBound`: `12 √(1 + 2^-70) x + √(Kp u')`. -/
def groupedRow (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  (1 + ((2 : ℝ≥0∞) ^ 70)⁻¹) ^ (2⁻¹ : ℝ) * (12 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 80) +
    ((graphReads p : ℝ≥0∞) * wtU) ^ (2⁻¹ : ℝ)

/-- `Projection` / `VerifiedSurrogate`: `√(2^-360 + publicLoss p)`. -/
def projectionRow (p : Profile) : ℝ≥0∞ :=
  (((2 : ℝ≥0∞) ^ 360)⁻¹ + publicLoss p) ^ (2⁻¹ : ℝ)

/-- `Verified` / `StaticWave/Reduce`: `√(2^-358 + 2^-95 + 2^-240 + qrpmWotsLoss p + windowLoss p)`. -/
def staticRow (p : Profile) : ℝ≥0∞ :=
  (((2 : ℝ≥0∞) ^ 358)⁻¹ + ((2 : ℝ≥0∞) ^ 95)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ + qrpmWotsLoss p +
    windowLoss p) ^ (2⁻¹ : ℝ)

/-- The two original-permutation comparisons: `(8 q √P + 2^34) / 2^128`. -/
def comparisonRow (P q : ℕ) : ℝ≥0∞ :=
  (8 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2 ^ 34) / 2 ^ 128

/-! ### Row estimates -/

/-- `√(W L u)`, the work amplitude of `raw` without its coefficient `24`. -/
def workAmp (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((((P * q) * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- `x = q √P / 2^80`. -/
def depthAmp (P q : ℕ) : ℝ≥0∞ := q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 80

/-- The fixed amplitude of one scan, `√(2^53 L u)` rounded up to a power of two. -/
def scanFloor : Profile → ℝ≥0∞
  | .standard => (2 ^ 43)⁻¹
  | .automated => (2 ^ 53)⁻¹

/-- `√(qrpmWotsLoss p)`, its two summands each rounded up to a power of two. -/
def wotsRoot : Profile → ℝ≥0∞
  | .standard => (2 ^ 173)⁻¹ + (2 ^ 220)⁻¹
  | .automated => (2 ^ 168)⁻¹ + (2 ^ 220)⁻¹

theorem one_le_stoppedLimit (p : Profile) : 1 ≤ limit p := by
  cases p <;> decide

/-- `2^-a ≤ (2^-b)^2` for `2 b ≤ a`, without evaluating either power. -/
private theorem inv_two_pow_le_sq {a b : ℕ} (h : 2 * b ≤ a) :
    ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ ^ 2 := by
  rw [← ENNReal.inv_pow, ← pow_mul, Nat.mul_comm]
  exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two h)

/-- `√(c · n u) = √c · √(n u)`. -/
private theorem root_mul (c y : ℝ≥0∞) :
    (c * y) ^ (2⁻¹ : ℝ) = c ^ (2⁻¹ : ℝ) * y ^ (2⁻¹ : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

/-- `√(Kp u) ≤ 2^-56`. -/
theorem reads_root_le (p : Profile) :
    ((graphReads p : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
  have h : (graphReads p : ℝ≥0∞) ≤ 2 ^ 48 := by
    exact_mod_cast (Nat.le_add_right _ 38).trans (graphReads_add_le p)
  refine root_le_of_le_sq ((mul_le_mul_left h _).trans ?_)
  · ennreal_num

/-- `√(Kp u') ≤ 2^-56`, from `Kp + 38 ≤ 2^48`. -/
theorem reads_wt_root_le (p : Profile) :
    ((graphReads p : ℝ≥0∞) * wtU) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
  have h : (graphReads p : ℝ≥0∞) ≤ 281474976710618 := by
    exact_mod_cast (show graphReads p ≤ 281474976710618 by have := graphReads_add_le p; omega)
  refine root_le_of_le_sq ((mul_le_mul_left h _).trans ?_)
  unfold wtU
  ennreal_num

theorem book_le (p : Profile) (P q : ℕ) :
    bookRow p P q ≤ 6 * rateCoeff p * depthAmp P q + bookFixed p := by
  unfold bookRow depthAmp
  gcongr ?_ + _
  calc _ ≤ 6 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (rateCoeff p / 2 ^ 80) := by
        gcongr; exact portRate_le p
    _ = _ := by simp only [div_eq_mul_inv]; ring

theorem unusable_le : unusableRow ≤ ((2 : ℝ≥0∞) ^ 40)⁻¹ + ((2 : ℝ≥0∞) ^ 200)⁻¹ :=
  (root_add_le _ _).trans (add_le_add (root_le_of_le_sq (by ennreal_num))
    (root_le_of_le_sq (by
      rw [← ENNReal.inv_pow (n := 2), ← pow_mul]
      exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num)))))

/-- `√(6 W u') ≤ √(6 (1 + 2^-70)) · √(W L u)` as `L ≥ 1`. -/
theorem contact_root_le (p : Profile) (P q : ℕ) :
    ((6 * ((P * q : ℕ) : ℝ≥0∞) + graphReads p) * wtU) ^ (2⁻¹ : ℝ) ≤
      49 / 20 * workAmp p P q + ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
  rw [add_mul]
  refine (root_add_le _ _).trans (add_le_add ?_ (reads_wt_root_le p))
  have hW : ((P * q : ℕ) : ℝ≥0∞) ≤ (((P * q) * limit p : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (one_le_stoppedLimit p)
  have e : 6 * ((P * q : ℕ) : ℝ≥0∞) * wtU =
      (6 * (1 + ((2 : ℝ≥0∞) ^ 70)⁻¹)) * (((P * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
    unfold wtU; ring
  calc _ ≤ ((6 * (1 + ((2 : ℝ≥0∞) ^ 70)⁻¹)) *
          ((((P * q) * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [e]; gcongr
    _ = (6 * (1 + ((2 : ℝ≥0∞) ^ 70)⁻¹)) ^ (2⁻¹ : ℝ) * workAmp p P q := root_mul _ _
    _ ≤ _ := by gcongr; exact root_le_of_le_sq (by ennreal_num)

/-- `S ≤ √108 · √(W L u) + √(2^53 L u)`, using `18 Kp + 38 s ≤ 2^53`. -/
theorem scan_le (p : Profile) (P q : ℕ) :
    scanAmp p P q ≤ 10393 / 1000 * workAmp p P q + scanFloor p := by
  have hK := graphReads_add_le p
  have hs := profileLimit_le p
  have hc : 18 * graphReads p + 38 * p.limit ≤ 2 ^ 53 := by omega
  have hn : (((108 * (P * q) + 18 * graphReads p + 38 * p.limit) * limit p : ℕ) : ℝ≥0∞) ≤
      108 * (((P * q) * limit p : ℕ) : ℝ≥0∞) + ((2 ^ 53 * limit p : ℕ) : ℝ≥0∞) := by
    have : (108 * (P * q) + 18 * graphReads p + 38 * p.limit) * limit p ≤
        108 * ((P * q) * limit p) + 2 ^ 53 * limit p := by
      rw [add_assoc, add_mul, mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
    exact_mod_cast this
  unfold scanAmp
  calc _ ≤ ((108 * (((P * q) * limit p : ℕ) : ℝ≥0∞) + ((2 ^ 53 * limit p : ℕ) : ℝ≥0∞)) *
          ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) := by gcongr
    _ ≤ (108 * ((((P * q) * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) +
          (((2 ^ 53 * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) := by
        rw [add_mul, mul_assoc]; exact root_add_le _ _
    _ ≤ _ := by
        rw [root_mul]
        refine add_le_add (mul_le_mul' (root_le_of_le_sq (by ennreal_num)) le_rfl)
          (root_le_of_le_sq ?_)
        cases p <;> simp only [limit, scanFloor] <;> push_cast <;> ennreal_num

/-- `12 √(1 + 2^-70) ≤ 12 + 2^-56`. -/
theorem grouped_le (p : Profile) (P q : ℕ) :
    groupedRow p P q ≤ (12 + ((2 : ℝ≥0∞) ^ 56)⁻¹) * depthAmp P q + ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
  unfold groupedRow
  refine add_le_add ?_ (reads_wt_root_le p)
  have e : 12 * (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 80 = 12 * depthAmp P q := by
    unfold depthAmp; simp only [div_eq_mul_inv]; ring
  have hr : (1 + ((2 : ℝ≥0∞) ^ 70)⁻¹) ^ (2⁻¹ : ℝ) ≤ 1 + ((2 : ℝ≥0∞) ^ 70)⁻¹ :=
    root_le_of_le_sq (by ennreal_num)
  rw [e, ← mul_assoc]
  gcongr
  exact (mul_le_mul_left hr _).trans (by ennreal_num)

theorem projection_le (p : Profile) : projectionRow p ≤ ((2 : ℝ≥0∞) ^ 180)⁻¹ + (2 ^ 70)⁻¹ := by
  refine (root_add_le _ _).trans (add_le_add (root_le_of_le_sq ?_) (root_le_of_le_sq ?_))
  · exact inv_two_pow_le_sq (by norm_num)
  · cases p <;> simp only [publicLoss] <;> ennreal_num

theorem static_le (p : Profile) :
    staticRow p ≤ ((2 : ℝ≥0∞) ^ 179)⁻¹ + (2 ^ 47)⁻¹ + (2 ^ 120)⁻¹ + wotsRoot p + (2 ^ 200)⁻¹ := by
  refine (root_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (root_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (root_add_le _ _).trans (add_le_add ?_ (root_le_of_le_sq ?_))
      · exact (root_add_le _ _).trans
          (add_le_add (root_inv_pow 179).le (root_le_of_le_sq (by ennreal_num)))
      · ennreal_num
    · cases p <;> simp only [qrpmWotsLoss, wotsRoot] <;>
        exact (root_add_le _ _).trans (add_le_add (root_le_of_le_sq (inv_two_pow_le_sq (by norm_num)))
          (root_le_of_le_sq (inv_two_pow_le_sq (by norm_num))))
  · refine root_le_of_le_sq ?_
    cases p <;> simp only [windowLoss]
    · exact inv_two_pow_le_sq (by norm_num)
    · exact zero_le

theorem comparison_eq (P q : ℕ) :
    comparisonRow P q = 8 / 2 ^ 48 * depthAmp P q + ((2 : ℝ≥0∞) ^ 94)⁻¹ := by
  have h₁ : (2 : ℝ≥0∞) ^ 128 = 2 ^ 48 * 2 ^ 80 := by rw [← pow_add]
  have h₂ : (2 : ℝ≥0∞) ^ 128 = 2 ^ 34 * 2 ^ 94 := by rw [← pow_add]
  have h₃ : ((2 : ℝ≥0∞) ^ 34) * (2 ^ 34)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  unfold comparisonRow depthAmp
  rw [ENNReal.add_div]
  congr 1
  · rw [h₁, div_eq_mul_inv, ENNReal.mul_inv (by left; positivity) (by left; finiteness)]
    simp only [div_eq_mul_inv]; ring
  · rw [h₂, div_eq_mul_inv, ENNReal.mul_inv (by left; positivity) (by left; finiteness),
      ← mul_assoc, h₃, one_mul]

end
end leanSphincs.QuantumGame.Parallel.Qrpm
