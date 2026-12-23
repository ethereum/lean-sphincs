module

public import Proof.Qrpm.Parallel.Decouple
public import Proof.Qrpm.Assembly.DecouplingCost
public import Proof.Qrpm.Assembly.Verified
public import Proof.Quantum.Parallel.Serial
public import Proof.Quantum.Curves.Root

@[expose] public section

/-!
# The P1 loss in closed form

Each hop has lane densities `δ ≤ 4 / 2^256` and bad masses `β ≤ 4 / 2^256` (the scalar
`shakeHit_le`, `shakeBad_le`, `prfHit_le`, `prfBad_le`). With `s ≤ 2^26` signing requests, a hop
costs `(4 q √P + 2^33) / 2^128` (`hop_le`), both hops `(8 q √P + 2^34) / 2^128` (`loss_le`). The
fixed history terms are exactly the scalar ones at depth zero; only the layer term sees `P`.
`frozenRest` is the static remainder after both hops.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Model Spec Private Compare QuantumBridge QuantumGame.Qrpm StaticWave
open scoped ENNReal

variable {P q : ℕ}

/-- The layer term at a lane density `δ ≤ 4 / 2^256`. -/
theorem layer_le (q P : ℕ) {δ : ℝ≥0∞} (hδ : δ ≤ 4 / 2 ^ 256) :
    2 * (q : ℝ≥0∞) * ((P : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ) ≤
      4 * (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 128 := by
  have h4 : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, Stopped.Grades.rpow_inv_two_sq]
  calc 2 * (q : ℝ≥0∞) * ((P : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ)
      ≤ 2 * q * ((P : ℝ≥0∞) * (4 * (2 ^ 256 : ℝ≥0∞)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [← div_eq_mul_inv]
        gcongr
    _ = 2 * (2 * q * ((P : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)) := by
        rw [mul_left_comm (P : ℝ≥0∞) 4, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h4]
        ring
    _ = _ := by
        rw [hop_width]
        simp only [div_eq_mul_inv]
        ring

/-- One hop, at the signing limit of either profile. -/
theorem hop_le (p : Profile) (P q : ℕ) {δ β : ℝ≥0∞} (hδ : δ ≤ 4 / 2 ^ 256)
    (hβ : β ≤ 4 / 2 ^ 256) :
    cost P q p.limit δ + β ^ (2⁻¹ : ℝ) ≤
      (4 * (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2 ^ 33) / 2 ^ 128 := by
  have e : cost P q p.limit δ + β ^ (2⁻¹ : ℝ) =
      (QuantumGame.Qrpm.cost 0 p.limit δ + β ^ (2⁻¹ : ℝ)) +
        2 * (q : ℝ≥0∞) * ((P : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ) := by
    simp only [cost, QuantumGame.Qrpm.cost, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    ring
  rw [e]
  refine (add_le_add (QuantumGame.Qrpm.hop_le p 0 hδ hβ) (layer_le q P hδ)).trans_eq ?_
  simp only [Nat.cast_zero, mul_zero, zero_add, div_eq_mul_inv]
  ring

/-- **Both hops in closed form**: `(8 q √P + 2^34) / 2^128`. -/
theorem loss_le (p : Profile) (P q : ℕ) :
    loss P q p.limit ≤ (8 * (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2 ^ 34) / 2 ^ 128 := by
  refine (add_le_add (hop_le p P q prfHit_le prfBad_le)
    (hop_le p P q shakeHit_le shakeBad_le)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

/-- The static remainder after both hops, at the frozen game of the serial expansion `b`. -/
noncomputable def frozenRest (p : Profile) (b : QuantumGame.Adversary Ports) : ℝ≥0∞ :=
  (avg (Load.frozenWin p b) + (2 ^ 358)⁻¹ + (2 ^ 95)⁻¹ + (2 ^ 240)⁻¹) +
    Wots.qrpmWotsLoss p + windowLoss p

end leanSphincs.QuantumGame.Parallel.Qrpm
