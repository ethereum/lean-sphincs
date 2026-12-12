module

public import VCVio.OracleComp.EvalDist
public import VCVio.OracleComp.ProbComp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.ENNReal.Inv

@[expose] public section

/-! Averages over a finite set of views: `freshAvg U g` is the mean of `g` over `U`; it is additive,
homogeneous and monotone. `Monotone'` is monotonicity of a function of a multiset of views. -/

open ENNReal OracleComp

namespace leanSphincs.Base.Domination

variable {V : Type}

def Monotone' (f : Multiset V → ℝ≥0∞) : Prop := ∀ small large, small ≤ large → f small ≤ f large

section Slot

variable (U : Finset V)

noncomputable def freshAvg (g : V → ℝ≥0∞) : ℝ≥0∞ := (U.card : ℝ≥0∞)⁻¹ * ∑ u ∈ U, g u

theorem freshAvg_const (hU : U.Nonempty) (c : ℝ≥0∞) : freshAvg U (fun _ => c) = c := by
  rw [freshAvg, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hU.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]

theorem freshAvg_add (g h : V → ℝ≥0∞) : freshAvg U (fun u => g u + h u) = freshAvg U g + freshAvg U h := by
  simp only [freshAvg, Finset.sum_add_distrib, mul_add]

theorem freshAvg_mono {g h : V → ℝ≥0∞} (hle : ∀ u ∈ U, g u ≤ h u) : freshAvg U g ≤ freshAvg U h := by
  unfold freshAvg
  gcongr with u hu
  exact hle u hu

theorem freshAvg_mul (c : ℝ≥0∞) (g : V → ℝ≥0∞) : freshAvg U (fun u => c * g u) = c * freshAvg U g := by
  simp only [freshAvg, ← Finset.mul_sum]
  ring

end Slot

end leanSphincs.Base.Domination
