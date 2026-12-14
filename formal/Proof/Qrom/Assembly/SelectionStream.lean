module

public import Proof.Qrom.Assembly.SelectionCostMono
public import Proof.Qrom.Assembly.StreamCost

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec Stopped leanSphincs.Quantum leanSphincs.Quantum.Fibers
  _root_.Quantum.Xmss.Hybrid Security.ForsPrice Base.Domination
open scoped ENNReal

variable (p : Profile) {n : ℕ}

/-- Two digest targets on encoding cells (`BadS`), plus the full-digest coverage price. -/
theorem doubleRate (hn : n ≤ p.limit) :
    letI := p.params
    (6 * uavg (fun s : Fin n → View ↦ (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction
        (keptLeaves (Expectation.disclosedOf s)) + (2 ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) ≤
      47 / 10 / 2 ^ 80 := by
  let _ := p.params
  rw [uavg_add, uavg_add]
  apply Curves.root_le_of_le_sq
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (Costs.uavg_const_le _)
    (cover_average p hn)) (Costs.uavg_const_le _)) zero_le) ?_
  cases p <;> simp only [Curves.priceBound] <;> ennreal_num

/-- The hidden mass `μ` need not be zero, and need not be independent of selection. -/
theorem hidden_slack (q : ℕ) {μ : ℝ≥0∞} (hμ : μ ≤ 529 / 400 * (q : ℝ≥0∞) / 2 ^ 160) :
    (4 * (q * μ)) ^ (2⁻¹ : ℝ) ≤ 23 / 10 * q / 2 ^ 80 := by
  apply Curves.root_le_of_le_sq
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ zero_le) zero_le) ?_
  have he : (4 : ℝ≥0∞) * (529 / 400 / 2 ^ 160) = (23 / 10 / 2 ^ 80) ^ 2 := by
    exact le_antisymm (by ennreal_num) (by ennreal_num)
  rw [mul_comm (529 / 400 : ℝ≥0∞), mul_div_assoc, ← mul_assoc (q : ℝ≥0∞), ← sq,
    mul_left_comm, he, mul_comm (23 / 10 : ℝ≥0∞), mul_div_assoc, mul_pow]

/-- Pay `4.7` units of fresh amplitude and `2.3` units of hidden amplitude from the same
seven units. This is a joint estimate, not a claim that `BadS` fits the single-target rate. -/
theorem stream_cost_selected (q : ℕ) (hn : n ≤ p.limit) (c : (Fin n → @View p.params) → ℝ≥0∞)
    {μ : ℝ≥0∞} (hμ : μ ≤ 529 / 400 * (q : ℝ≥0∞) / 2 ^ 160) :
    letI := p.params
    let l := Curves.Qrom.budget p q
    (uavg (fun s : Fin n → View ↦
      (((q : ℝ≥0∞) + 920) * (6 * ((2 ^ 160)⁻¹ + coverFraction
        (keptLeaves (Expectation.disclosedOf s)) + (2 ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) +
          (c s) ^ (2⁻¹ : ℝ)) ^ 2)) ^ (2⁻¹ : ℝ) + (4 * (q * μ)) ^ (2⁻¹ : ℝ) ≤
      l.fresh + l.verifier + uavg c ^ (2⁻¹ : ℝ) + l.hidden := by
  let _ := p.params
  let r := fun s : Fin n → View ↦ (2 ^ 160 : ℝ≥0∞)⁻¹ +
    coverFraction (keptLeaves (Expectation.disclosedOf s)) + (2 ^ 160)⁻¹
  let a : ℝ≥0∞ := q + 920
  have hroot (x : ℝ≥0∞) : (a ^ 2 * x) ^ (2⁻¹ : ℝ) = a * x ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Grades.rpow_inv_two_sq]
  have h := Costs.uavg_sq_add_le (fun s ↦ a ^ 2 * (6 * r s)) c
  rw [uavg_const_mul, uavg_const_mul] at h
  simp only [hroot] at h
  refine (add_le_add (Curves.root_le_of_le_sq h) (hidden_slack q hμ)).trans ?_
  have hr : a * (6 * uavg r) ^ (2⁻¹ : ℝ) ≤ 47 / 10 * q / 2 ^ 80 + (2 ^ 52)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (doubleRate p hn) zero_le).trans ?_
    unfold a
    rw [add_mul, ← mul_div_assoc, mul_comm (q : ℝ≥0∞)]
    exact add_le_add le_rfl (by ennreal_num)
  refine (add_le_add (add_le_add hr le_rfl) le_rfl).trans ?_
  change _ ≤ 4 * q / 2 ^ 80 + (2 ^ 52)⁻¹ + uavg c ^ (2⁻¹ : ℝ) + 3 * q / 2 ^ 80
  have he : 47 / 10 + 23 / 10 = (4 + 3 : ℝ≥0∞) := le_antisymm (by ennreal_num) (by ennreal_num)
  rw [add_right_comm, add_right_comm _ _ (3 * (q : ℝ≥0∞) / 2 ^ 80),
    add_right_comm _ _ (23 / 10 * (q : ℝ≥0∞) / 2 ^ 80),
    add_right_comm _ _ (3 * (q : ℝ≥0∞) / 2 ^ 80)]
  simp only [div_eq_mul_inv] at he ⊢
  rw [← add_mul, ← add_mul, he, add_mul (4 : ℝ≥0∞), add_mul]

end leanSphincs.QuantumGame.Qrom.Assembly
