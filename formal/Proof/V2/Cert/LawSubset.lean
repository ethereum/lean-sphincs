module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

/-!
# The subset condition of the class intensities (SOUNDNESS-exactlow §3 Lemma c, §4)

The per-instance domination of the load law asks, for every sub-multiset `U` of the classes, that the one-hot
probability `Σ_U p` is at most the probability `1 − e^{−Σ_U μ}` that one of their Poisson counts is nonzero.
With the high classes (`p_H ≥` their total, intensity `≥ p/(1 − p_H)`) and the exact classes (total
`≤ s_E (1 − p_H)`, intensity `≥ c_E p/(1 − p_H)`, `c_E ≥ 1 + s_E/(2(1 − s_E))`) this is the split
`−ln(1 − x − y) = −ln(1 − x) − ln(1 − y/(1 − x))` with `−ln(1 − x) ≤ x/(1 − x)` and
`−ln(1 − z) ≤ z + z²/(2(1 − z))` (`subset_exp_bound`, `subset_cond`).

It also has the bound `e^{a w} ≤ 1 + a w + a²(e^w − 1 − w)` (`exp_mul_sub_le`, `0 ≤ a ≤ 1`, `w ≥ 0`) of the
per-load moment generating function (PHASE2-v2 §2.4).
-/

open NNReal

namespace leanSphincs.V2

/-! ## Exponential and logarithm bounds -/

/-- `e^{a w} − 1 − a w ≤ a² (e^w − 1 − w)` for `0 ≤ a ≤ 1`, `0 ≤ w` (power series, terms `a^n w^n/n! ≤ a² w^n/n!`
for `n ≥ 2`). -/
theorem exp_mul_sub_le (a w : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hw : 0 ≤ w) :
    Real.exp (a * w) ≤ 1 + a * w + a ^ 2 * (Real.exp w - 1 - w) := by
  have hser : ∀ x : ℝ,
      HasSum (fun n => x ^ (n + 2) / ((n + 2).factorial : ℝ)) (Real.exp x - (1 + x)) := by
    intro x
    have h := NormedSpace.expSeries_div_hasSum_exp x
    rw [← Real.exp_eq_exp_ℝ] at h
    have h2 := (hasSum_nat_add_iff' 2).mpr h
    simpa [Finset.sum_range_succ] using h2
  have hle := hasSum_le (fun n => ?_) (hser (a * w)) ((hser w).mul_left (a ^ 2))
  · linarith
  · have heq : (a * w) ^ (n + 2) / ((n + 2).factorial : ℝ) =
        a ^ n * (a ^ 2 * (w ^ (n + 2) / ((n + 2).factorial : ℝ))) := by
      rw [mul_pow, pow_add a n 2]; ring
    rw [heq]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ha ha1)

/-- `−ln(1 − z) ≤ z + z²/(2(1 − z))` for `0 ≤ z < 1` (the series `Σ z^n/n` with `1/n ≤ 1/2` for `n ≥ 2`). -/
theorem neg_log_one_sub_le (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    -Real.log (1 - z) ≤ z + z ^ 2 / (2 * (1 - z)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hz1⟩)
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  have hg := (hasSum_geometric_of_lt_one hz hz1).mul_left (z ^ 2 / 2)
  have hle := hasSum_le (fun n => ?_) h1 hg
  · simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at hle
    have : z ^ 2 / (2 * (1 - z)) = z ^ 2 / 2 * (1 - z)⁻¹ := by rw [← div_div, div_eq_mul_inv]
    rw [this]; linarith
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc z ^ (n + 1 + 1) / ((↑(n + 1) : ℝ) + 1) ≤ z ^ (n + 1 + 1) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by push_cast; linarith)
      _ = z ^ 2 / 2 * z ^ n := by ring

/-! ## The subset condition -/

/-- A sub-multiset sum of a function nonnegative on the larger multiset is at most the larger sum. -/
theorem msum_map_le_of_le {α : Type*} {V W : Multiset α} (h : V ≤ W) (f : α → ℝ)
    (hf : ∀ c ∈ W, 0 ≤ f c) :
    (V.map f).sum ≤ (W.map f).sum := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.map_add, Multiset.sum_add]
  have : 0 ≤ (R.map f).sum := Multiset.sum_nonneg fun v hv => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hv
    exact hf c (Multiset.mem_add.mpr (Or.inr hc))
  linarith

/-- **The two-block bound** (SOUNDNESS-exactlow §3–§4): `x + y ≤ 1 − e^{−(a + b)}` for a high mass `x ≤ p_H` with
`a ≥ x/(1 − p_H)` and an exact mass `y ≤ s_E (1 − p_H)` with `b ≥ c_E y/(1 − p_H)`. -/
theorem subset_exp_bound {x y PH sE cE a b : ℝ} (hx : 0 ≤ x) (hxP : x ≤ PH) (hP : PH < 1) (hy : 0 ≤ y)
    (hyS : y ≤ sE * (1 - PH)) (hs : sE < 1) (hcE : 1 + sE / (2 * (1 - sE)) ≤ cE) (ha : x / (1 - PH) ≤ a)
    (hb : cE * y / (1 - PH) ≤ b) :
    x + y ≤ 1 - Real.exp (-(a + b)) := by
  have ht : 0 < 1 - PH := by linarith
  have hx1 : 0 < 1 - x := by linarith
  have htx : 1 - PH ≤ 1 - x := by linarith
  have hsE : 0 ≤ sE := by
    by_contra hneg
    push Not at hneg
    nlinarith
  set y' := y / (1 - x) with hy'
  have hy'0 : 0 ≤ y' := div_nonneg hy hx1.le
  have hy't : y' ≤ y / (1 - PH) := div_le_div_of_nonneg_left hy ht htx
  have hyt : y / (1 - PH) ≤ sE := (div_le_iff₀ ht).mpr hyS
  have hy's : y' ≤ sE := hy't.trans hyt
  have hy'1 : 0 < 1 - y' := by linarith
  have hs1 : 0 < 1 - sE := by linarith
  have hprod : 1 - x - y = (1 - x) * (1 - y') := by
    rw [hy']; field_simp
  -- the high block
  have hlx : -a ≤ Real.log (1 - x) := by
    have h := Real.one_sub_inv_le_log_of_pos hx1
    have h1 : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
    have h2 : x / (1 - x) ≤ x / (1 - PH) := div_le_div_of_nonneg_left hx ht htx
    linarith
  -- the exact block
  have hly : -b ≤ Real.log (1 - y') := by
    have h := neg_log_one_sub_le y' hy'0 (by linarith)
    have hq : y' / (2 * (1 - y')) ≤ sE / (2 * (1 - sE)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hc1 : 1 ≤ cE := by
      have : 0 ≤ sE / (2 * (1 - sE)) := by positivity
      linarith
    have hsq : y' ^ 2 / (2 * (1 - y')) = y' * (y' / (2 * (1 - y'))) := by ring
    have h3 : y' + y' ^ 2 / (2 * (1 - y')) ≤ cE * y' := by
      rw [hsq]
      have : y' * (y' / (2 * (1 - y'))) ≤ y' * (cE - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hy'0
      linarith
    have h4 : cE * y' ≤ cE * y / (1 - PH) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hy't (by linarith)
    linarith
  have hexp : Real.exp (-(a + b)) ≤ (1 - x) * (1 - y') := by
    calc Real.exp (-(a + b)) ≤ Real.exp (Real.log (1 - x) + Real.log (1 - y')) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (1 - x) * (1 - y') := by rw [Real.exp_add, Real.exp_log hx1, Real.exp_log hy'1]
  linarith

/-- **The subset condition** over the exact classes `csE` and the high classes `csH` (entries `(v, μ, p)`). -/
theorem subset_cond (csE csH : List (ℝ × ℝ≥0 × ℝ)) {PH sE cE : ℝ} (hP : PH < 1) (hs : sE < 1)
    (hcE : 1 + sE / (2 * (1 - sE)) ≤ cE)
    (hpE : ∀ c ∈ csE, 0 ≤ c.2.2 ∧ cE * c.2.2 / (1 - PH) ≤ c.2.1)
    (hpH : ∀ c ∈ csH, 0 ≤ c.2.2 ∧ c.2.2 / (1 - PH) ≤ c.2.1)
    (hsumE : (csE.map fun c => c.2.2).sum ≤ sE * (1 - PH)) (hsumH : (csH.map fun c => c.2.2).sum ≤ PH) :
    ∀ U : Multiset (ℝ × ℝ≥0 × ℝ), U ≤ ((csE ++ csH : List (ℝ × ℝ≥0 × ℝ)) : Multiset _) →
      (U.map fun c => c.2.2).sum ≤ 1 - Real.exp (-(U.map fun c => (c.2.1 : ℝ)).sum) := by
  intro U hU
  have ht : 0 < 1 - PH := by linarith
  set E : Multiset (ℝ × ℝ≥0 × ℝ) := Multiset.ofList csE with hE
  set H : Multiset (ℝ × ℝ≥0 × ℝ) := Multiset.ofList csH with hH
  have hU' : U ≤ E + H := by rw [hE, hH, Multiset.coe_add]; exact hU
  set UE := U ∩ E with hUE
  set UH := U - UE with hUH
  have hUEle : UE ≤ E := Multiset.inter_le_right
  have hUsplit : U = UE + UH := (add_tsub_cancel_of_le Multiset.inter_le_left).symm
  have hUHle : UH ≤ H := by
    rw [Multiset.le_iff_count] at hU' ⊢
    intro c
    have := hU' c
    simp only [hUH, hUE, Multiset.count_sub, Multiset.count_inter, Multiset.count_add] at this ⊢
    omega
  have memE : ∀ c ∈ UE, c ∈ csE := fun c hc => Multiset.mem_coe.mp (Multiset.mem_of_le hUEle hc)
  have memH : ∀ c ∈ UH, c ∈ csH := fun c hc => Multiset.mem_coe.mp (Multiset.mem_of_le hUHle hc)
  have hsE : ∀ V : Multiset (ℝ × ℝ≥0 × ℝ), V ≤ E →
      (V.map fun c => c.2.2).sum ≤ (csE.map fun c => c.2.2).sum :=
    fun V hV => by
      have := msum_map_le_of_le hV (fun c => c.2.2) (fun c hc => (hpE c (Multiset.mem_coe.mp hc)).1)
      simpa [hE] using this
  have hsH : ∀ V : Multiset (ℝ × ℝ≥0 × ℝ), V ≤ H →
      (V.map fun c => c.2.2).sum ≤ (csH.map fun c => c.2.2).sum :=
    fun V hV => by
      have := msum_map_le_of_le hV (fun c => c.2.2) (fun c hc => (hpH c (Multiset.mem_coe.mp hc)).1)
      simpa [hH] using this
  have hx : 0 ≤ (UH.map fun c => c.2.2).sum :=
    Multiset.sum_nonneg fun v hv => by
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hv; exact (hpH c (memH c hc)).1
  have hy : 0 ≤ (UE.map fun c => c.2.2).sum :=
    Multiset.sum_nonneg fun v hv => by
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hv; exact (hpE c (memE c hc)).1
  have ha : (UH.map fun c => c.2.2).sum / (1 - PH) ≤ (UH.map fun c => (c.2.1 : ℝ)).sum := by
    rw [div_eq_mul_inv, ← Multiset.sum_map_mul_right]
    exact Multiset.sum_map_le_sum_map _ _ fun c hc => by
      rw [← div_eq_mul_inv]; exact (hpH c (memH c hc)).2
  have hb : cE * (UE.map fun c => c.2.2).sum / (1 - PH) ≤ (UE.map fun c => (c.2.1 : ℝ)).sum := by
    rw [mul_div_assoc, div_eq_mul_inv, ← Multiset.sum_map_mul_right, ← Multiset.sum_map_mul_left]
    exact Multiset.sum_map_le_sum_map _ _ fun c hc => by
      rw [← div_eq_mul_inv, ← mul_div_assoc]; exact (hpE c (memE c hc)).2
  have key := subset_exp_bound hx ((hsH UH hUHle).trans hsumH) hP hy ((hsE UE hUEle).trans hsumE) hs hcE
    ha hb
  rw [hUsplit, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add]
  rw [add_comm, add_comm (Multiset.map _ UE).sum]
  exact key

end leanSphincs.V2
