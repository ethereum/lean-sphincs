module

public import Proof.Quantum.Curves.Static
public import Proof.Quantum.Fibers.Price
public import Proof.Quantum.Stopped.Costs

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec Stopped leanSphincs.Quantum leanSphincs.Quantum.Fibers
  _root_.Quantum.Xmss.Hybrid Security.ForsPrice Base.Domination
open scoped ENNReal

variable (p : Profile) {n : ℕ}

/-- Average the actual full-output target fractions, not the amplitudes. -/
theorem cover_average (hn : n ≤ p.limit) :
    uavg (fun s : Fin n → @View p.params ↦ @coverFraction p.params
      (@keptLeaves p.params (@Expectation.disclosedOf p.params n s))) ≤ Curves.priceBound p := by
  let _ := p.params
  simp only [← price_eq_coverFraction, uavg]
  simpa only [Expectation.streamPrice, freshAvg, Finset.card_univ] using Curves.stream_le p hn

/-- The verifier can use the same conservative per-call fresh rate as the direct
port. The residual cost `c` may be correlated with every disclosed view. -/
theorem stream_cost (q : ℕ) (hn : n ≤ p.limit) (c : (Fin n → @View p.params) → ℝ≥0∞) :
    letI := p.params
    let l := Curves.Qrom.budget p q
    uavg (fun s : Fin n → View ↦
      (((q : ℝ≥0∞) + 920) * (6 * ((2 ^ 160)⁻¹ + coverFraction
        (keptLeaves (Expectation.disclosedOf s)))) ^ (2⁻¹ : ℝ) + (c s) ^ (2⁻¹ : ℝ)) ^ 2) ≤
      (l.fresh + l.verifier + uavg c ^ (2⁻¹ : ℝ)) ^ 2 := by
  let _ := p.params
  let r := fun s : Fin n → View ↦ (2 ^ 160 : ℝ≥0∞)⁻¹ +
    coverFraction (keptLeaves (Expectation.disclosedOf s))
  let a : ℝ≥0∞ := q + 920
  have hroot (x : ℝ≥0∞) : (a ^ 2 * x) ^ (2⁻¹ : ℝ) = a * x ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Grades.rpow_inv_two_sq]
  have h := Costs.uavg_sq_add_le (fun s ↦ a ^ 2 * (6 * r s)) c
  rw [uavg_const_mul, uavg_const_mul] at h
  simp only [hroot] at h
  refine h.trans (pow_le_pow_left' (add_le_add ?_ le_rfl) 2)
  have hr : uavg r ≤ (2 ^ 160)⁻¹ + Curves.priceBound p := by
    unfold r
    rw [uavg_add]
    exact add_le_add (Costs.uavg_const_le _) (cover_average p hn)
  calc
    a * (6 * uavg r) ^ (2⁻¹ : ℝ) ≤ a * (4 / 2 ^ 80) := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      exact (Compare.root_mono (mul_le_mul_of_nonneg_left hr zero_le)).trans
        (Curves.Qrom.freshRate_le p le_rfl)
    _ = 4 * q / 2 ^ 80 + 920 * (4 / 2 ^ 80) := by
      unfold a
      rw [add_mul, ← mul_div_assoc, mul_comm (q : ℝ≥0∞) 4]
    _ ≤ _ := add_le_add le_rfl (show (920 : ℝ≥0∞) * (4 / 2 ^ 80) ≤ (2 ^ 52)⁻¹ by ennreal_num)

end leanSphincs.QuantumGame.Qrom.Assembly
