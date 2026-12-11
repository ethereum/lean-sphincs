module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-!
# Expectations under a probability mass function

`expect μ f` is the expectation `∑' a, μ a * f a` of a function with values in `ℝ≥0∞`. The second proof
(`Proof/V2/`) states its step kernels as `PMF`s (PHASE1A-errata, Erratum 8: the kernel decomposition) and
compares potentials through these expectations. `unif α` is the uniform law on a finite type (a uniform
kept view, a uniform randomizer).
-/

open ENNReal

namespace leanSphincs.V2

/-- The expectation of `f` under `μ`. -/
noncomputable def expect {α : Type} (μ : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, μ a * f a

/-- The uniform law on a nonempty finite type. -/
noncomputable def unif (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _))

/-- The Bernoulli law: `true` with probability `p`. -/
noncomputable def bern (p : ℝ≥0∞) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then p else 1 - p) (by simp [add_tsub_cancel_of_le hp])

section

variable {α β : Type}

theorem expect_mono (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : expect μ f ≤ expect μ g :=
  tsum_le_tsum fun a => mul_le_mul_right (h a) _

theorem expect_mono_support (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ μ.support, f a ≤ g a) :
    expect μ f ≤ expect μ g := by
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_right (h a ha) _
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

theorem expect_pure (a : α) (f : α → ℝ≥0∞) : expect (PMF.pure a) f = f a := by
  unfold expect
  rw [tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]
  simp [PMF.pure_apply]

theorem expect_const (μ : PMF α) (c : ℝ≥0∞) : expect μ (fun _ => c) = c := by
  unfold expect
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem expect_le_const (μ : PMF α) {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, f a ≤ c) : expect μ f ≤ c :=
  (expect_mono μ h).trans (expect_const μ c).le

theorem expect_add (μ : PMF α) (f g : α → ℝ≥0∞) :
    expect μ (fun a => f a + g a) = expect μ f + expect μ g := by
  unfold expect
  simp_rw [mul_add]
  exact tsum_add

theorem expect_const_mul (μ : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expect μ (fun a => c * f a) = c * expect μ f := by
  unfold expect
  simp_rw [mul_left_comm _ c]
  exact ENNReal.tsum_mul_left

theorem expect_finset_sum {ι : Type*} (μ : PMF α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    expect μ (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expect μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expect_const μ 0
  | insert i s hi ih => simp only [Finset.sum_insert hi, expect_add, ih]

/-- The expectation of `1 - f` is `1 -` the expectation of `f`, for `f ≤ 1`. -/
theorem expect_one_sub (μ : PMF α) {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    expect μ (fun a => 1 - f a) = 1 - expect μ f := by
  have hsum : expect μ (fun a => 1 - f a) + expect μ f = 1 := by
    rw [← expect_add]
    simp_rw [tsub_add_cancel_of_le (hf _)]
    exact expect_const μ 1
  have hfin : expect μ f ≠ ⊤ := ne_top_of_le_ne_top one_ne_top (expect_le_const μ hf)
  exact ENNReal.eq_sub_of_add_eq hfin hsum

/-- Expectations agree when the functions agree on the support. -/
theorem expect_congr_support (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ μ.support, f a = g a) :
    expect μ f = expect μ g :=
  le_antisymm (expect_mono_support μ fun a ha => (h a ha).le) (expect_mono_support μ fun a ha => (h a ha).ge)

/-- `expect_one_sub` for `f ≤ 1` on the support only. -/
theorem expect_one_sub_support (μ : PMF α) {f : α → ℝ≥0∞} (hf : ∀ a ∈ μ.support, f a ≤ 1) :
    expect μ (fun a => 1 - f a) = 1 - expect μ f := by
  have h := expect_one_sub μ (f := fun a => min (f a) 1) fun a => min_le_right _ _
  have h1 : expect μ (fun a => 1 - f a) = expect μ (fun a => 1 - min (f a) 1) :=
    expect_congr_support μ fun a ha => by rw [min_eq_left (hf a ha)]
  have h2 : expect μ f = expect μ (fun a => min (f a) 1) :=
    expect_congr_support μ fun a ha => by rw [min_eq_left (hf a ha)]
  rw [h1, h2, h]

theorem expect_map (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    expect (μ.map g) f = expect μ (fun a => f (g a)) := by
  unfold expect
  simp_rw [PMF.map_apply]
  simp_rw [ENNReal.tsum_mul_right.symm]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (g a) fun b hb => by simp [hb]]
  simp

theorem expect_bind (μ : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    expect (μ.bind k) f = expect μ (fun a => expect (k a) f) := by
  unfold expect
  simp_rw [PMF.bind_apply, ENNReal.tsum_mul_right.symm, ENNReal.tsum_mul_left.symm]
  rw [tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => by ring

end

end leanSphincs.V2
