module

public import Proof.Quantum.Compat.Game
public import Proof.Quantum.Games.Hybrid

@[expose] public section

/-!
# Hidden-key comparisons for one batched layer

A hidden-key comparison charges a fixed basis input of the direct register. For a layer the basis
input is the whole tuple of lanes, so the disagreement of the batch is bounded by the union over
its lanes (`flag_act_ne_le`), with no assumption that lanes are distinct or independent. Averaged
over the hidden seed, a lane density `δ` gives the batch density `P * δ` (`avg_changed_act`).
-/

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum Compare
open scoped ENNReal

variable {I : Type} {R : I → QReg} {P : ℕ}

theorem act_apply (A : QuantumGame.Action R) (b : Fin P → I) (v : reg P R b) (j : Fin P) :
    act P A b v j = A (b j) (v j) := rfl

/-- A basis tuple is moved differently only if some lane is, even if all lanes coincide. -/
theorem flag_act_ne_le (A B : QuantumGame.Action R) (b : Fin P → I) (v : reg P R b) :
    flag (act P A b v ≠ act P B b v) ≤ ∑ j, flag (A (b j) (v j) ≠ B (b j) (v j)) := by
  by_cases h : ∀ j, A (b j) (v j) = B (b j) (v j)
  · rw [flag_false (P := act P A b v ≠ act P B b v) fun hne ↦ hne (funext h)]
    exact zero_le
  · simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    exact (flag_mono fun _ ↦ hj).trans (Finset.single_le_sum
      (f := fun j ↦ flag (A (b j) (v j) ≠ B (b j) (v j))) (fun _ _ ↦ zero_le) (Finset.mem_univ j))

theorem avg_sum {Θ J : Type} [Fintype Θ] [Fintype J] (f : J → Θ → ℝ≥0∞) :
    avg (fun t ↦ ∑ j, f j t) = ∑ j, avg (f j) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

/-- The union over the lanes of a fixed basis tuple: density `P * δ` for lane density `δ`. -/
theorem avg_changed_act {Θ : Type} [Fintype Θ] (A : QuantumGame.Action R)
    (B : Θ → QuantumGame.Action R) {δ : ℝ≥0∞}
    (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ) (b : Fin P → I) (v : reg P R b) :
    avg (fun t ↦ flag (act P A b v ≠ act P (B t) b v)) ≤ P * δ := by
  refine (avg_mono fun t ↦ flag_act_ne_le A (B t) b v).trans ?_
  rw [avg_sum (fun j t ↦ flag (A (b j) (v j) ≠ B t (b j) (v j)))]
  refine (Finset.sum_le_sum fun j _ ↦ hb (b j) (v j)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- One hop at lane density `2^-256`: amplitude `2 q √P / 2^128`. -/
theorem hop_width (q P : ℕ) :
    2 * (q : ℝ≥0∞) * ((P : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) =
      2 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 128 := by
  have e : ((2 ^ 256 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) = (2 ^ 128 : ℝ≥0∞)⁻¹ := by
    rw [show (2 : ℝ≥0∞) ^ 256 = (2 ^ 128) ^ 2 by rw [← pow_mul], ENNReal.inv_pow,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e, div_eq_mul_inv]
  ring

end leanSphincs.QuantumGame.Parallel
