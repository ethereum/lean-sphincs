module

public import Proof.V2.Cert.LawInst
public import Proof.V2.Cert.LawNum
public import Proof.V2.Cert.LawSubset

@[expose] public section

/-!
# The low law and its moment generating function (SOUNDNESS-exactlow §2; PHASE2-v2 §2.4)

`lowLaw λ RL` (`𝓛_low`) is the value of an instance conditioned on load `≤ RL`; the low part of the dominating law
is the sum of `L = 2^b` independent copies (`Proof/V2/Cert/LawChernoff.lean`). This file has
- its expectation as a ratio (`expect_lowLaw`);
- **the per-load bound** (`expect_exp_valLaw_le`): `E[e^{θ V} | r] ≤ 1 + y_r` with
  `y_r = θ m1_r + (m2_r/v_r²)(e^{θ v_r} − 1 − θ v_r)` (`exp_le_quad`, `0 ≤ V ≤ v_r`, the exact moments);
- **the low moment generating function** (`expect_exp_lowLaw_le`):
  `E_{𝓛_low} e^{θ V} ≤ 1 + (Σ_{1 ≤ r ≤ RL} P(r) y_r)/P(load ≤ RL)`.
-/

open ENNReal NNReal

namespace leanSphincs.V2

open Cert

variable [Params]

/-! ## The low law -/

theorem zero_mem_support_poisPMF (lam : ℝ≥0) : (0 : ℕ) ∈ (poisPMF lam).support := by
  rw [PMF.mem_support_iff, poisPMF_zero_apply]
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- `𝓛_low`: the value of one instance conditioned on load `≤ RL` (SOUNDNESS-exactlow §2). -/
noncomputable def lowLaw (lam : ℝ≥0) (RL : ℕ) : PMF ℝ :=
  ((poisPMF lam).filter {r | r ≤ RL} ⟨0, Nat.zero_le _, zero_mem_support_poisPMF lam⟩).bind valLaw

/-! ## The per-load moment generating function -/

/-- **The per-load bound** (PHASE2-v2 §2.4): for `0 ≤ x ≤ v`, `θ ≥ 0`,
`e^{θ x} ≤ 1 + θ x + (x/v)² (e^{θ v} − 1 − θ v)`. -/
theorem exp_le_quad (θ x v : ℝ) (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hxv : x ≤ v) (hv : 0 < v) :
    Real.exp (θ * x) ≤ 1 + θ * x + (x / v) ^ 2 * (Real.exp (θ * v) - 1 - θ * v) := by
  have h := exp_mul_sub_le (x / v) (θ * v) (div_nonneg hx hv.le) ((div_le_one hv).2 hxv) (mul_nonneg hθ hv.le)
  have he : x / v * (θ * v) = θ * x := by field_simp
  rwa [he] at h

/-- An instance with no signature has value `0`. -/
theorem valLaw_zero : valLaw 0 = PMF.pure 0 := by
  have h : instValue (0 : Multiset (FTree → FLeaf)) = 0 := by
    have : (0 : ℝ) ^ forsTrees = 0 := zero_pow (Nat.pos_iff_ne_zero.1 Params.forsTrees_pos)
    simp [instValue, this]
  rw [valLaw, tuplesLaw, iidSum_zero, PMF.pure_map, h]

/-- The low cumulant term `y_r = θ m1_r + (m2_r/v_r²)(e^{θ v_r} − 1 − θ v_r)` of load `r` (exact moments). -/
noncomputable def lowY (θ : ℝ) (r : ℕ) : ℝ :=
  θ * ((treeMom r 1 : ℝ) ^ 16 / 2 ^ (160 * r + 44)) +
    (treeMom r 2 : ℝ) ^ 16 / (2 ^ (160 * r) * (r : ℝ) ^ 32) *
      (Real.exp (θ * ((r : ℝ) ^ 16 / 2 ^ 44)) - 1 - θ * ((r : ℝ) ^ 16 / 2 ^ 44))

theorem lowY_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) : 0 ≤ lowY θ r := by
  unfold lowY
  have h := Real.add_one_le_exp (θ * ((r : ℝ) ^ 16 / 2 ^ 44))
  have : 0 ≤ Real.exp (θ * ((r : ℝ) ^ 16 / 2 ^ 44)) - 1 - θ * ((r : ℝ) ^ 16 / 2 ^ 44) := by linarith
  positivity

/-- **The per-load moment generating function** (PHASE2-v2 §2.4): `E[e^{θ V} | r] ≤ 1 + y_r` for `r ≥ 1`. -/
theorem expect_exp_valLaw_le (hk : forsTrees = 16) (ha : forsHeight = 10) (r : ℕ) (hr : 1 ≤ r) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    expect (valLaw r) (fun x => ENNReal.ofReal (Real.exp (θ * x))) ≤ ENNReal.ofReal (1 + lowY θ r) := by
  set v : ℝ := (r : ℝ) ^ 16 / 2 ^ 44 with hvdef
  set C : ℝ := Real.exp (θ * v) - 1 - θ * v with hC
  have hv : 0 < v := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  have hC0 : 0 ≤ C := by have := Real.add_one_le_exp (θ * v); linarith
  have hk0 : 0 ≤ C / v ^ 2 := by positivity
  calc expect (valLaw r) (fun x => ENNReal.ofReal (Real.exp (θ * x)))
      ≤ expect (valLaw r) (fun x => (1 + ENNReal.ofReal θ * ENNReal.ofReal x) +
          ENNReal.ofReal (C / v ^ 2) * ENNReal.ofReal (x ^ 2)) := by
        refine expect_mono_support _ fun x hx => ?_
        obtain ⟨hx0, hxv⟩ := valLaw_support hk r x hx
        have h := exp_le_quad θ x v hθ hx0 hxv hv
        rw [← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_mul hk0, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (mul_nonneg hθ hx0),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hk0 (sq_nonneg x))]
        refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
        rw [div_pow, hC]
        field_simp
    _ = (1 + ENNReal.ofReal θ * expect (valLaw r) fun x => ENNReal.ofReal x) +
          ENNReal.ofReal (C / v ^ 2) * expect (valLaw r) fun x => ENNReal.ofReal (x ^ 2) := by
        rw [expect_add, expect_add, expect_const, expect_const_mul, expect_const_mul]
    _ = ENNReal.ofReal (1 + lowY θ r) := by
        rw [expect_valLaw_id hk ha, expect_valLaw_sq hk ha, ← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_mul hk0,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold lowY
        rw [← hvdef, ← hC, hvdef]
        field_simp
        ring

/-! ## The low law and its moment generating function -/

theorem list_sum_map_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem tsum_indicator_le (RL : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑' r, ({r | r ≤ RL} : Set ℕ).indicator g r = ∑ r ∈ Finset.range (RL + 1), g r := by
  rw [tsum_eq_sum (s := Finset.range (RL + 1)) fun r hr =>
    Set.indicator_of_notMem (by simpa [Nat.lt_succ_iff] using hr) _]
  exact Finset.sum_congr rfl fun r hr => Set.indicator_of_mem (by simpa [Nat.lt_succ_iff] using hr) _

/-- `E_{𝓛_low} g = (Σ_{r ≤ RL} P(r) E[g(V) | r]) / P(load ≤ RL)`. -/
theorem expect_lowLaw (lam : ℝ≥0) (RL : ℕ) (g : ℝ → ℝ≥0∞) :
    expect (lowLaw lam RL) g =
      (∑ r ∈ Finset.range (RL + 1), poisPMF lam r * expect (valLaw r) g) *
        (∑ r ∈ Finset.range (RL + 1), poisPMF lam r)⁻¹ := by
  rw [lowLaw, expect_bind, expect]
  calc ∑' r, ((poisPMF lam).filter {r | r ≤ RL} ⟨0, Nat.zero_le _, zero_mem_support_poisPMF lam⟩) r *
        expect (valLaw r) g
      = ∑' r, ({r | r ≤ RL} : Set ℕ).indicator (fun r => poisPMF lam r * expect (valLaw r) g) r *
          (∑' r, ({r | r ≤ RL} : Set ℕ).indicator (poisPMF lam) r)⁻¹ := by
        refine tsum_congr fun r => ?_
        rw [PMF.filter_apply]
        by_cases hr : r ∈ ({r | r ≤ RL} : Set ℕ)
        · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, mul_right_comm]
        · simp [Set.indicator_of_notMem hr]
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_indicator_le, tsum_indicator_le]

theorem poisR_sum_pos (lam : ℝ≥0) (RL : ℕ) : 0 < ∑ r ∈ Finset.range (RL + 1), poisR lam r := by
  rw [Finset.sum_range_succ']
  have h0 : 0 < poisR lam 0 := by simp [poisR, Real.exp_pos]
  have := Finset.sum_nonneg fun r (_ : r ∈ Finset.range RL) => poisR_nonneg lam.coe_nonneg (r + 1)
  linarith

/-- **The low moment generating function**: `E_{𝓛_low} e^{θ V} ≤ 1 + (Σ_{1 ≤ r ≤ RL} P(r) y_r)/P(load ≤ RL)`. -/
theorem expect_exp_lowLaw_le (hk : forsTrees = 16) (ha : forsHeight = 10) (lam : ℝ≥0) (RL : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    expect (lowLaw lam RL) (fun x => ENNReal.ofReal (Real.exp (θ * x))) ≤
      ENNReal.ofReal (1 + (∑ r ∈ Finset.range RL, poisR lam (r + 1) * lowY θ (r + 1)) /
        ∑ r ∈ Finset.range (RL + 1), poisR lam r) := by
  set P := ∑ r ∈ Finset.range (RL + 1), poisR lam r with hP
  set Y := ∑ r ∈ Finset.range RL, poisR lam (r + 1) * lowY θ (r + 1) with hY
  have hP0 : 0 < P := poisR_sum_pos lam RL
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun r _ => mul_nonneg (poisR_nonneg lam.coe_nonneg _) (lowY_nonneg hθ _)
  have hden : (∑ r ∈ Finset.range (RL + 1), poisPMF lam r) = ENNReal.ofReal P := by
    rw [hP, ENNReal.ofReal_sum_of_nonneg fun r _ => poisR_nonneg lam.coe_nonneg r]
    rfl
  have hnum : (∑ r ∈ Finset.range (RL + 1), poisPMF lam r *
      expect (valLaw r) fun x => ENNReal.ofReal (Real.exp (θ * x))) ≤ ENNReal.ofReal (P + Y) := by
    have hPY : P + Y = ∑ r ∈ Finset.range RL, poisR lam (r + 1) * (1 + lowY θ (r + 1)) + poisR lam 0 := by
      rw [hP, hY, Finset.sum_range_succ']
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      ring
    have hterm : ∀ r ∈ Finset.range RL, 0 ≤ poisR lam (r + 1) * (1 + lowY θ (r + 1)) := fun r _ =>
      mul_nonneg (poisR_nonneg lam.coe_nonneg _) (by linarith [lowY_nonneg hθ (r + 1)])
    rw [hPY, ENNReal.ofReal_add (Finset.sum_nonneg hterm) (poisR_nonneg lam.coe_nonneg 0),
      ENNReal.ofReal_sum_of_nonneg hterm, Finset.sum_range_succ']
    refine add_le_add (Finset.sum_le_sum fun r _ => ?_) ?_
    · rw [ENNReal.ofReal_mul (poisR_nonneg lam.coe_nonneg _), poisPMF_apply_eq_poisR]
      exact mul_le_mul_right (expect_exp_valLaw_le hk ha (r + 1) (Nat.le_add_left 1 r) hθ) _
    · rw [valLaw_zero, expect_pure, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one,
        poisPMF_apply_eq_poisR]
  rw [expect_lowLaw, hden]
  calc _ ≤ ENNReal.ofReal (P + Y) * (ENNReal.ofReal P)⁻¹ := mul_le_mul_left hnum _
    _ = ENNReal.ofReal ((P + Y) / P) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hP0]
    _ = ENNReal.ofReal (1 + Y / P) := by
        rw [add_div, div_self hP0.ne']

end leanSphincs.V2
