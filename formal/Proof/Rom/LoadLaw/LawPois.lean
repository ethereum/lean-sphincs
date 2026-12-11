module

public import Proof.Rom.LoadLaw.Law
public import Proof.Rom.LoadLaw.Round
public import Proof.Rom.Lib.StochOrder

@[expose] public section

/-!
# The Poisson tables of the load law

For `Z ∼ Pois(μ)` with `μ = MU/2^128` exactly (`fxN MU`):
- **the window table** (`windowPm_sound`, `pois_window_up`): if `windowOk` passes, the table `pm` (indices
  `klo..khi`) bounds the law of the clamp `W = min(max(Z, klo), khi)` pointwise,
  `P(W = klo + j) ≤ pm_j / 2^128`, and `ex / 2^128 ≥ E(Z − khi)⁺`. The proof is the ratio induction
  (`Rlo_k ≤ R_k 2^128 ≤ Rhi_k`, `R_k = p_k/p_m`), the normalisation anchor `p_m ≤ 2^128/S_lo`, the lower tail
  `P(Z ≤ klo − 1) ≤ p_{klo−1}/(1 − (klo−1)/μ)`, the upper tail `P(Z ≥ khi) ≤ p_khi/(1 − μ/(khi+1))` and the
  excess `E(Z − khi)⁺ ≤ p_{khi+1}/(1 − μ/(khi+2))²`;
- **the truncated table** (`poisTable_sound`, `pois_pmf_up`): if `poisOk` passes, `P(min(Z, kmax) = j) ≤ pm_j/2^128`
  for `j ≤ kmax` and `ex/2^128 ≥ E(Z − kmax)⁺` (`t_0 = e^{−μ}` up, `t_{k+1} = t_k μ/(k + 1)` up, and the two
  geometric tails).
-/

open ENNReal NNReal

namespace leanSphincs.Rom

open LoadLaw

/-- `a / 2^128` as a nonnegative real (an exact dyadic intensity). -/
noncomputable def fxN (a : ℕ) : ℝ≥0 := ⟨fxR a, fxR_nonneg a⟩

@[simp] theorem coe_fxN (a : ℕ) : ((fxN a : ℝ≥0) : ℝ) = fxR a := rfl

/-- `min(max(k, lo), hi)`. -/
def clampN (lo hi k : ℕ) : ℕ := min (max k lo) hi

/-! ## Poisson weights: recursion and geometric comparison -/

theorem poisR_succ (a : ℝ) (n : ℕ) : poisR a (n + 1) = poisR a n * a / (n + 1) := by
  unfold poisR
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

/-- Going up from `K`, the weights decay at least geometrically with ratio `a/(K+1)`. -/
theorem poisR_add_le {a : ℝ} (ha : 0 ≤ a) (K : ℕ) :
    ∀ i : ℕ, poisR a (K + i) ≤ poisR a K * (a / (K + 1)) ^ i
  | 0 => by simp
  | i + 1 => by
    have ih := poisR_add_le ha K i
    have h1 : a / (((K + i : ℕ) : ℝ) + 1) ≤ a / (K + 1) :=
      div_le_div_of_nonneg_left ha (by positivity) (by push_cast; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
    rw [← add_assoc, poisR_succ, pow_succ]
    calc poisR a (K + i) * a / (((K + i : ℕ) : ℝ) + 1) = poisR a (K + i) * (a / (((K + i : ℕ) : ℝ) + 1)) := by
          ring
      _ ≤ (poisR a K * (a / (K + 1)) ^ i) * (a / (K + 1)) :=
          mul_le_mul ih h1 (div_nonneg ha (by positivity))
            (mul_nonneg (poisR_nonneg ha K) (pow_nonneg (div_nonneg ha (by positivity)) i))
      _ = _ := by ring

/-- Going down from `K`, the weights decay at least geometrically with ratio `K/a`. -/
theorem poisR_sub_le {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∀ (i n : ℕ), n + i = K → poisR a n ≤ poisR a K * (K / a) ^ i
  | 0, n, h => by subst h; simp
  | i + 1, n, h => by
    have ih := poisR_sub_le ha K i (n + 1) (by omega)
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have e : poisR a n = poisR a (n + 1) * ((n + 1) / a) := by
      rw [poisR_succ]
      field_simp
    have h1 : ((n : ℝ) + 1) / a ≤ K / a :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show n + 1 ≤ K by omega)) ha.le
    rw [e, pow_succ]
    calc poisR a (n + 1) * ((n + 1) / a) ≤ (poisR a K * (K / a) ^ i) * (K / a) :=
          mul_le_mul ih h1 (by positivity)
            (mul_nonneg (poisR_nonneg ha.le K) (pow_nonneg (by positivity) i))
      _ = _ := by ring

theorem hasSum_poisR (a : ℝ≥0) : HasSum (fun n => poisR a n) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure a

/-- Any window of consecutive weights has mass at most `1`. -/
theorem sum_poisR_le_one (a : ℝ≥0) (k0 N : ℕ) : ∑ i ∈ Finset.range N, poisR a (k0 + i) ≤ 1 := by
  have e := Finset.sum_Ico_eq_sum_range (fun k => poisR a k) k0 (k0 + N)
  simp only [Nat.add_sub_cancel_left] at e
  rw [← e, ← (hasSum_poisR a).tsum_eq]
  exact Summable.sum_le_tsum _ (fun i _ => poisR_nonneg (NNReal.coe_nonneg a) i) (hasSum_poisR a).summable

/-! ## Poisson tails -/

theorem expect_poisPMF (a : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    expect (poisPMF a) f = ∑' k, ENNReal.ofReal (poisR a k) * f k := rfl

theorem expect_poisPMF_eq (a : ℝ≥0) (K : ℕ) :
    expect (poisPMF a) (fun k => if k = K then 1 else 0) = ENNReal.ofReal (poisR a K) := by
  rw [expect_poisPMF]
  simp

theorem tsum_eq_tsum_add_of_lt {f : ℕ → ℝ≥0∞} (K : ℕ) (h : ∀ k < K, f k = 0) :
    ∑' k, f k = ∑' i, f (i + K) := by
  rw [(CompleteLattice.summable (f := fun n => f (n + K))).hasSum.sum_range_add.tsum_eq,
    Finset.sum_eq_zero fun k hk => h k (Finset.mem_range.1 hk), zero_add]

/-- **Upper tail**: `P(Z ≥ K) ≤ p_K / (1 − a/(K+1))` for `a < K + 1`. -/
theorem pois_upper_tail (a : ℝ≥0) (K : ℕ) (h : (a : ℝ) < K + 1) :
    expect (poisPMF a) (fun k => if K ≤ k then 1 else 0) ≤
      ENNReal.ofReal (poisR a K / (1 - a / (K + 1))) := by
  set r : ℝ := a / (K + 1) with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; exact h
  rw [expect_poisPMF, tsum_eq_tsum_add_of_lt K (fun k hk => by simp [Nat.not_le.2 hk])]
  have hs : Summable fun i : ℕ => poisR a K * r ^ i := (summable_geometric_of_lt_one r0 r1).mul_left _
  calc ∑' i, ENNReal.ofReal (poisR a (i + K)) * (if K ≤ i + K then 1 else 0)
        ≤ ∑' i, ENNReal.ofReal (poisR a K * r ^ i) := _root_.tsum_le_tsum fun i => by
          rw [ite_eq_left (Nat.le_add_left K i), mul_one, add_comm]
          exact ENNReal.ofReal_le_ofReal (poisR_add_le (NNReal.coe_nonneg a) K i)
    _ = ENNReal.ofReal (∑' i, poisR a K * r ^ i) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun i => mul_nonneg (poisR_nonneg (NNReal.coe_nonneg a) K) (pow_nonneg r0 i)) hs).symm
    _ = _ := by rw [_root_.tsum_mul_left, tsum_geometric_of_lt_one r0 r1, div_eq_mul_inv]

/-- **Lower tail**: `P(Z ≤ K) ≤ p_K / (1 − K/a)` for `K < a`. -/
theorem pois_lower_tail (a : ℝ≥0) (K : ℕ) (h : (K : ℝ) < a) :
    expect (poisPMF a) (fun k => if k ≤ K then 1 else 0) ≤ ENNReal.ofReal (poisR a K / (1 - K / a)) := by
  have ha : (0 : ℝ) < a := lt_of_le_of_lt K.cast_nonneg h
  set r : ℝ := K / a with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := by rw [hr, div_lt_one ha]; exact h
  rw [expect_poisPMF, tsum_eq_sum (s := Finset.range (K + 1)) (fun k hk => by
    simp only [Finset.mem_range, not_lt] at hk
    simp [show ¬ k ≤ K by omega])]
  rw [Finset.sum_congr rfl (fun k hk => by
      rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), mul_one]),
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ => poisR_nonneg ha.le k)]
  apply ENNReal.ofReal_le_ofReal
  calc ∑ k ∈ Finset.range (K + 1), poisR a k ≤ ∑ k ∈ Finset.range (K + 1), poisR a K * r ^ (K - k) :=
        Finset.sum_le_sum fun k hk => poisR_sub_le ha K (K - k) k (by simp at hk; omega)
    _ = ∑ i ∈ Finset.range (K + 1), poisR a K * r ^ i := by
        rw [← Finset.sum_range_reflect (fun i => poisR a K * r ^ i) (K + 1)]
        simp only [Nat.add_sub_cancel]
    _ ≤ ∑' i, poisR a K * r ^ i :=
        Summable.sum_le_tsum _ (fun i _ => mul_nonneg (poisR_nonneg ha.le K) (pow_nonneg r0 i))
          ((summable_geometric_of_lt_one r0 r1).mul_left _)
    _ = _ := by rw [_root_.tsum_mul_left, tsum_geometric_of_lt_one r0 r1, div_eq_mul_inv]

/-- **Excess**: `E(Z − K)⁺ ≤ p_{K+1} / (1 − a/(K+2))²` for `a < K + 2`. -/
theorem pois_excess (a : ℝ≥0) (K : ℕ) (h : (a : ℝ) < K + 2) :
    expect (poisPMF a) (fun k => ENNReal.ofReal ((k : ℝ) - K)) ≤
      ENNReal.ofReal (poisR a (K + 1) / (1 - a / (K + 2)) ^ 2) := by
  set r : ℝ := a / (K + 2) with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; exact h
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg r0]
  have hS : HasSum (fun i : ℕ => poisR a (K + 1) * ((i : ℝ) * r ^ i + r ^ i))
      (poisR a (K + 1) * (r / (1 - r) ^ 2 + (1 - r)⁻¹)) :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_lt_one r0 r1)).mul_left _
  rw [expect_poisPMF, tsum_eq_tsum_add_of_lt (K + 1) (fun k hk => by
    have : (k : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 hk
    rw [ENNReal.ofReal_of_nonpos (show (k : ℝ) - K ≤ 0 by linarith), mul_zero])]
  calc ∑' i, ENNReal.ofReal (poisR a (i + (K + 1))) * ENNReal.ofReal (((i + (K + 1) : ℕ) : ℝ) - K)
        ≤ ∑' i : ℕ, ENNReal.ofReal (poisR a (K + 1) * ((i : ℝ) * r ^ i + r ^ i)) :=
        _root_.tsum_le_tsum fun i => by
          rw [← ENNReal.ofReal_mul (poisR_nonneg (NNReal.coe_nonneg a) _)]
          apply ENNReal.ofReal_le_ofReal
          have hb := poisR_add_le (NNReal.coe_nonneg a) (K + 1) i
          have e1 : ((K + 1 : ℕ) : ℝ) + 1 = K + 2 := by push_cast; ring
          rw [e1, ← hr, add_comm (K + 1) i] at hb
          have e2 : (((i + (K + 1) : ℕ) : ℝ) - K) = i + 1 := by push_cast; ring
          rw [e2]
          calc poisR a (i + (K + 1)) * (i + 1) ≤ (poisR a (K + 1) * r ^ i) * (i + 1) :=
                mul_le_mul_of_nonneg_right hb (by positivity)
            _ = _ := by ring
    _ = ENNReal.ofReal (poisR a (K + 1) * (r / (1 - r) ^ 2 + (1 - r)⁻¹)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun i => mul_nonneg (poisR_nonneg (NNReal.coe_nonneg a) _) (by positivity))
            hS.summable, hS.tsum_eq]
    _ = _ := by
          have : 1 - r ≠ 0 := (sub_pos.2 r1).ne'
          congr 1
          field_simp
          ring

/-! ## Fixed-point divisors -/

theorem fxR_mul_Fx (a : ℕ) : fxR (a * Fx) = a := by
  unfold fxR
  rw [Nat.cast_mul, cast_Fx]
  field_simp

theorem fxR_lt_natCast_iff (MU K : ℕ) : fxR MU < K ↔ MU < K * Fx := by
  rw [← fxR_lt_fxR (a := MU) (b := K * Fx), fxR_mul_Fx]

theorem fxR_tailDiv_le {MU K : ℕ} (h : MU < (K + 1) * Fx) :
    fxR (((K + 1) * Fx - MU) / (K + 1)) ≤ 1 - fxR MU / (K + 1) := by
  calc fxR (((K + 1) * Fx - MU) / (K + 1)) ≤ fxR ((K + 1) * Fx - MU) / ((K + 1 : ℕ) : ℝ) := fxR_div_le _ _
    _ = 1 - fxR MU / (K + 1) := by
      rw [fxR_sub h.le, fxR_mul_Fx]
      push_cast
      field_simp

theorem fxR_lowDiv_le {MU c : ℕ} (h : c * Fx < MU) :
    fxR ((MU - c * Fx) * Fx / MU) ≤ 1 - c / fxR MU := by
  have hMU : (MU : ℝ) ≠ 0 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) h).ne'
  calc fxR ((MU - c * Fx) * Fx / MU) ≤ fxR ((MU - c * Fx) * Fx) / MU := fxR_div_le _ _
    _ = 1 - c / fxR MU := by
      rw [fxR_mul_Fx, Nat.cast_sub h.le]
      unfold fxR
      push_cast [cast_Fx]
      field_simp

theorem fxR_exDiv_le {MU K : ℕ} (h : MU < (K + 2) * Fx) :
    fxR (((K + 2) * Fx - MU) ^ 2 / ((K + 2) ^ 2 * Fx)) ≤ (1 - fxR MU / (K + 2)) ^ 2 := by
  calc _ ≤ fxR (((K + 2) * Fx - MU) ^ 2) / (((K + 2) ^ 2 * Fx : ℕ) : ℝ) := fxR_div_le _ _
    _ = _ := by
      unfold fxR
      rw [Nat.cast_pow, Nat.cast_sub h.le]
      push_cast [cast_Fx]
      field_simp

/-- A real bound `x/y` is dominated by a rounded-up quotient `divUp u d` with `x ≤ u` and `d ≤ y`. -/
theorem ofReal_div_le_fxR_divUp {x y : ℝ} {u d : ℕ} (hx0 : 0 ≤ x) (hx : x ≤ fxR u) (hd : 0 < d)
    (hdy : fxR d ≤ y) : ENNReal.ofReal (x / y) ≤ ENNReal.ofReal (fxR (divUp u d)) := by
  have hd' : 0 < fxR d := div_pos (by exact_mod_cast hd) (by positivity)
  apply ENNReal.ofReal_le_ofReal
  calc x / y ≤ x / fxR d := div_le_div_of_nonneg_left hx0 hd' hdy
    _ ≤ fxR u / fxR d := div_le_div_of_nonneg_right hx hd'.le
    _ ≤ fxR (divUp u d) := le_fxR_divUp u hd

/-! ## The ratio walks -/

/-- `x = (hi, lo)` brackets `p_k` relative to the anchor `P`: `lo·P ≤ p_k ≤ hi·P` at scale `2^128`. -/
def RatioBd (μ P : ℝ) (k : ℕ) (x : ℕ × ℕ) : Prop := fxR x.2 * P ≤ poisR μ k ∧ poisR μ k ≤ fxR x.1 * P

theorem ratioBd_up {MU : ℕ} {P : ℝ} (hP : 0 ≤ P) {k hi lo : ℕ} (h : RatioBd (fxR MU) P k (hi, lo)) :
    RatioBd (fxR MU) P (k + 1) (cdiv (hi * MU) ((k + 1) * Fx), lo * MU / ((k + 1) * Fx)) := by
  obtain ⟨h1, h2⟩ := h
  have hk : 0 < (k + 1) * Fx := Nat.mul_pos k.succ_pos Fx_pos
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have e : ∀ a : ℕ, fxR (a * MU) / (((k + 1) * Fx : ℕ) : ℝ) = fxR a * (fxR MU / (k + 1)) := fun a => by
    unfold fxR
    push_cast [cast_Fx]
    field_simp
  have hμ : 0 ≤ fxR MU / (k + 1) := div_nonneg (fxR_nonneg _) (by positivity)
  simp only at h1 h2
  refine ⟨?_, ?_⟩
  · show fxR (lo * MU / ((k + 1) * Fx)) * P ≤ poisR (fxR MU) (k + 1)
    rw [poisR_succ]
    calc fxR (lo * MU / ((k + 1) * Fx)) * P ≤ fxR lo * (fxR MU / (k + 1)) * P :=
          mul_le_mul_of_nonneg_right ((fxR_div_le _ _).trans (e lo).le) hP
      _ = (fxR lo * P) * (fxR MU / (k + 1)) := by ring
      _ ≤ poisR (fxR MU) k * (fxR MU / (k + 1)) := mul_le_mul_of_nonneg_right h1 hμ
      _ = _ := by ring
  · show poisR (fxR MU) (k + 1) ≤ fxR (cdiv (hi * MU) ((k + 1) * Fx)) * P
    rw [poisR_succ]
    calc poisR (fxR MU) k * fxR MU / (k + 1) = poisR (fxR MU) k * (fxR MU / (k + 1)) := by ring
      _ ≤ (fxR hi * P) * (fxR MU / (k + 1)) := mul_le_mul_of_nonneg_right h2 hμ
      _ = (fxR hi * (fxR MU / (k + 1))) * P := by ring
      _ ≤ fxR (cdiv (hi * MU) ((k + 1) * Fx)) * P :=
          mul_le_mul_of_nonneg_right ((e hi).symm.le.trans (le_fxR_ceilDiv _ hk)) hP

theorem ratioBd_down {MU : ℕ} (hMU : 0 < MU) {P : ℝ} (hP : 0 ≤ P) {k hi lo : ℕ} (hk : 0 < k)
    (h : RatioBd (fxR MU) P k (hi, lo)) :
    RatioBd (fxR MU) P (k - 1) (cdiv (hi * k * Fx) MU, lo * k * Fx / MU) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2 ⊢
  have hMU' : (MU : ℝ) ≠ 0 := by exact_mod_cast hMU.ne'
  have hμ : 0 < fxR MU := div_pos (by exact_mod_cast hMU) (by positivity)
  have e : ∀ a : ℕ, fxR (a * (n + 1) * Fx) / (MU : ℝ) = fxR a * ((n + 1) / fxR MU) := fun a => by
    unfold fxR
    push_cast [cast_Fx]
    field_simp
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have epn : poisR (fxR MU) n = poisR (fxR MU) (n + 1) * ((n + 1) / fxR MU) := by
    rw [poisR_succ]
    field_simp
  have hq : 0 ≤ ((n : ℝ) + 1) / fxR MU := div_nonneg (by positivity) hμ.le
  refine ⟨?_, ?_⟩
  · show fxR (lo * (n + 1) * Fx / MU) * P ≤ poisR (fxR MU) n
    rw [epn]
    calc fxR (lo * (n + 1) * Fx / MU) * P ≤ fxR lo * ((n + 1) / fxR MU) * P :=
          mul_le_mul_of_nonneg_right ((fxR_div_le _ _).trans (e lo).le) hP
      _ = (fxR lo * P) * ((n + 1) / fxR MU) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hq
  · show poisR (fxR MU) n ≤ fxR (cdiv (hi * (n + 1) * Fx) MU) * P
    rw [epn]
    calc poisR (fxR MU) (n + 1) * ((n + 1) / fxR MU) ≤ (fxR hi * P) * ((n + 1) / fxR MU) :=
          mul_le_mul_of_nonneg_right h2 hq
      _ = (fxR hi * ((n + 1) / fxR MU)) * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((e hi).symm.le.trans (le_fxR_ceilDiv _ hMU)) hP

theorem ratiosUp_length (MU : ℕ) : ∀ n k hi lo, (ratiosUp MU n k hi lo).length = n
  | 0, _, _, _ => rfl
  | n + 1, k, hi, lo => by simp [ratiosUp, ratiosUp_length MU n]

theorem ratiosDown_length (MU : ℕ) : ∀ n k hi lo, (ratiosDown MU n k hi lo).length = n
  | 0, _, _, _ => rfl
  | n + 1, k, hi, lo => by simp [ratiosDown, ratiosDown_length MU n]

theorem ratiosUp_bd {MU : ℕ} {P : ℝ} (hP : 0 ≤ P) : ∀ (n k hi lo : ℕ), RatioBd (fxR MU) P k (hi, lo) →
    ∀ i < n, RatioBd (fxR MU) P (k + 1 + i) ((ratiosUp MU n k hi lo).getD i (0, 0))
  | 0, _, _, _, _, i, hin => absurd hin (Nat.not_lt_zero _)
  | n + 1, k, hi, lo, h, i, hin => by
    have h' := ratioBd_up hP h
    cases i with
    | zero => simpa [ratiosUp] using h'
    | succ i =>
      have := ratiosUp_bd hP n (k + 1) _ _ h' i (by omega)
      simp only [ratiosUp, List.getD_cons_succ]
      rwa [show k + 1 + (i + 1) = k + 1 + 1 + i by omega]

theorem ratiosDown_bd {MU : ℕ} (hMU : 0 < MU) {P : ℝ} (hP : 0 ≤ P) : ∀ (n k hi lo : ℕ), n ≤ k →
    RatioBd (fxR MU) P k (hi, lo) →
    ∀ i < n, RatioBd (fxR MU) P (k - 1 - i) ((ratiosDown MU n k hi lo).getD i (0, 0))
  | 0, _, _, _, _, _, i, hin => absurd hin (Nat.not_lt_zero _)
  | n + 1, k, hi, lo, hnk, h, i, hin => by
    have h' := ratioBd_down hMU hP (by omega : 0 < k) h
    cases i with
    | zero => simpa [ratiosDown] using h'
    | succ i =>
      have := ratiosDown_bd hMU hP n (k - 1) _ _ (by omega) h' i (by omega)
      simp only [ratiosDown, List.getD_cons_succ]
      rwa [show k - 1 - (i + 1) = k - 1 - 1 - i by omega]

/-- The sum of the lower brackets of a list of consecutive brackets, times the anchor, is at most the sum
of the corresponding weights. -/
theorem sum_lo_le {μ P : ℝ} : ∀ (l : List (ℕ × ℕ)) (k0 : ℕ),
    (∀ i < l.length, RatioBd μ P (k0 + i) (l.getD i (0, 0))) →
    fxR ((l.map (·.2)).sum) * P ≤ ∑ i ∈ Finset.range l.length, poisR μ (k0 + i)
  | [], _, _ => by simp [fxR_zero]
  | x :: l, k0, h => by
    have h0 : fxR x.2 * P ≤ poisR μ k0 := by simpa using (h 0 (by simp)).1
    have ih := sum_lo_le l (k0 + 1) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      rwa [List.getD_cons_succ, show k0 + (i + 1) = k0 + 1 + i by omega] at this)
    have e : ∑ i ∈ Finset.range l.length, poisR μ (k0 + (i + 1)) =
        ∑ i ∈ Finset.range l.length, poisR μ (k0 + 1 + i) :=
      Finset.sum_congr rfl fun i _ => by rw [add_comm i 1, ← add_assoc]
    simp only [List.map_cons, List.sum_cons, fxR_add, List.length_cons, Finset.sum_range_succ', e,
      add_zero]
    linarith

/-- The normalisation anchor: a bracket `hi` of `p_k/P` gives `p_k ≤ divUp(hi, S)` once `S·P ≤ 1`. -/
theorem poisR_le_divUp {μ P : ℝ} {S : ℕ} (hS : 0 < S) (hPS : fxR S * P ≤ 1) {k : ℕ} {x : ℕ × ℕ}
    (h : RatioBd μ P k x) : poisR μ k ≤ fxR (divUp x.1 S) := by
  have hS' : 0 < fxR S := div_pos (by exact_mod_cast hS) (by positivity)
  have hP : P ≤ 1 / fxR S := by rw [le_div_iff₀ hS']; linarith
  calc poisR μ k ≤ fxR x.1 * P := h.2
    _ ≤ fxR x.1 * (1 / fxR S) := mul_le_mul_of_nonneg_left hP (fxR_nonneg _)
    _ = fxR x.1 / fxR S := by ring
    _ ≤ _ := le_fxR_divUp _ hS

/-! ## List bookkeeping -/

theorem length_mapLast (f : ℕ → ℕ) : ∀ l : List ℕ, (mapLast f l).length = l.length
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys => by simp [mapLast, length_mapLast f (y :: ys)]

theorem getD_mapLast (f : ℕ → ℕ) : ∀ (l : List ℕ) (j : ℕ), j < l.length →
    (mapLast f l).getD j 0 = if j + 1 = l.length then f (l.getD j 0) else l.getD j 0
  | [], j, h => absurd h (by simp)
  | [x], j, h => by
    simp only [List.length_singleton, Nat.lt_one_iff] at h
    subst h
    simp [mapLast]
  | x :: y :: ys, 0, _ => by simp [mapLast]
  | x :: y :: ys, j + 1, h => by
    simp only [mapLast, List.getD_cons_succ]
    rw [getD_mapLast f (y :: ys) j (by simp at h ⊢; omega)]
    simp

theorem length_mapHead (f : ℕ → ℕ) (l : List ℕ) : (mapHead f l).length = l.length := by
  cases l <;> rfl

theorem getD_mapHead (f : ℕ → ℕ) (l : List ℕ) (j : ℕ) (hl : l ≠ []) :
    (mapHead f l).getD j 0 = if j = 0 then f (l.getD 0 0) else l.getD j 0 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => cases j <;> simp [mapHead]

theorem getD_map_of_lt {α β : Type} (f : α → β) (l : List α) {j : ℕ} (hj : j < l.length) (d : α) (e : β) :
    (l.map f).getD j e = f (l.getD j d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-! ## Clamps -/

theorem clampN_eq_lo_iff {lo hi k : ℕ} (h : lo < hi) : clampN lo hi k = lo ↔ k ≤ lo := by
  unfold clampN; omega

theorem clampN_eq_hi_iff {lo hi k : ℕ} (h : lo < hi) : clampN lo hi k = hi ↔ hi ≤ k := by
  unfold clampN; omega

theorem clampN_eq_iff {lo hi k c : ℕ} (h1 : lo < c) (h2 : c < hi) : clampN lo hi k = c ↔ k = c := by
  unfold clampN; omega

/-! ## The window walks -/

theorem natCast_lt_fxR_iff (c MU : ℕ) : (c : ℝ) < fxR MU ↔ c * Fx < MU := by
  rw [← fxR_mul_Fx c, fxR_lt_fxR]

theorem ratioBd_anchor (MU m : ℕ) : RatioBd (fxR MU) (poisR (fxR MU) m) m (Fx, Fx) := by
  simp [RatioBd, fxR_Fx]

/-- The down walk of the window brackets `p_{m−1−i}` relative to `p_m`. -/
theorem windowRatios_down_bd {MU klo khi : ℕ} (hMU : 0 < MU) (hlo : klo ≤ MU / Fx) :
    ∀ i < (windowRatios MU klo khi).down.length, RatioBd (fxR MU) (poisR (fxR MU) (MU / Fx)) (MU / Fx - 1 - i)
      ((windowRatios MU klo khi).down.getD i (0, 0)) := by
  intro i hi
  simp only [windowRatios, ratiosDown_length] at hi ⊢
  exact ratiosDown_bd hMU (poisR_nonneg (fxR_nonneg _) _) _ _ _ _ (by split_ifs at hi ⊢ <;> omega)
    (ratioBd_anchor MU _) i hi

/-- The up walk of the window brackets `p_{m+1+i}` relative to `p_m`. -/
theorem windowRatios_up_bd {MU klo khi : ℕ} :
    ∀ i < (windowRatios MU klo khi).up.length, RatioBd (fxR MU) (poisR (fxR MU) (MU / Fx)) (MU / Fx + 1 + i)
      ((windowRatios MU klo khi).up.getD i (0, 0)) := by
  intro i hi
  simp only [windowRatios, ratiosUp_length] at hi ⊢
  exact ratiosUp_bd (poisR_nonneg (fxR_nonneg _) _) _ _ _ _ (ratioBd_anchor MU _) i hi

theorem windowRatios_down_length (MU klo khi : ℕ) :
    (windowRatios MU klo khi).down.length = MU / Fx - klo + (if 0 < klo then 1 else 0) := by
  simp [windowRatios, ratiosDown_length]

theorem windowRatios_up_length (MU klo khi : ℕ) :
    (windowRatios MU klo khi).up.length = khi - MU / Fx + 1 := by
  simp [windowRatios, ratiosUp_length]

theorem windowRatios_m (MU klo khi : ℕ) : (windowRatios MU klo khi).m = MU / Fx := rfl

theorem windowRatios_table_length {MU klo khi : ℕ} (hlo : klo ≤ MU / Fx) (hhi : MU / Fx < khi) :
    ((windowRatios MU klo khi).table klo khi).length = khi + 1 - klo := by
  simp only [WindowRatios.table, List.length_append, List.length_reverse, List.length_take, List.length_cons,
    windowRatios_down_length, windowRatios_up_length, windowRatios_m]
  split_ifs <;> omega

/-- The table entry `j` brackets `p_{klo+j}` relative to `p_m`. -/
theorem windowRatios_table_bd {MU klo khi : ℕ} (hMU : 0 < MU) (hlo : klo ≤ MU / Fx) (hhi : MU / Fx < khi) :
    ∀ j < khi + 1 - klo, RatioBd (fxR MU) (poisR (fxR MU) (MU / Fx)) (klo + j)
      (((windowRatios MU klo khi).table klo khi).getD j (0, 0)) := by
  intro j hj
  have hdl := windowRatios_down_length MU klo khi
  have hul := windowRatios_up_length MU klo khi
  have hd := windowRatios_down_bd (khi := khi) hMU hlo
  have hu := windowRatios_up_bd (MU := MU) (klo := klo) (khi := khi)
  have htl : ((windowRatios MU klo khi).down.take (MU / Fx - klo)).reverse.length = MU / Fx - klo := by
    simp only [List.length_reverse, List.length_take, hdl]
    omega
  simp only [WindowRatios.table, windowRatios_m, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy j (MU / Fx - klo) with hj1 | rfl | hj1
  · have hlt : (List.take (MU / Fx - klo) (windowRatios MU klo khi).down).length = MU / Fx - klo := by
      simpa using htl
    rw [List.getElem?_append_left (by rw [htl]; exact hj1), List.getElem?_reverse (by rw [hlt]; exact hj1),
      List.getElem?_take, hlt, ite_eq_left (by omega)]
    have hi : MU / Fx - klo - 1 - j < (windowRatios MU klo khi).down.length := by
      rw [hdl]; omega
    have := hd _ hi
    rw [show MU / Fx - 1 - (MU / Fx - klo - 1 - j) = klo + j by omega] at this
    rwa [List.getD_eq_getElem?_getD] at this
  · rw [List.getElem?_append_right (by rw [htl]), htl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
      show klo + (MU / Fx - klo) = MU / Fx by omega]
    exact ratioBd_anchor MU _
  · rw [List.getElem?_append_right (by rw [htl]; omega), htl,
      show j - (MU / Fx - klo) = (j - (MU / Fx - klo) - 1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_take, ite_eq_left (by omega)]
    have hi : j - (MU / Fx - klo) - 1 < (windowRatios MU klo khi).up.length := by
      rw [hul]; omega
    have := hu _ hi
    rw [show MU / Fx + 1 + (j - (MU / Fx - klo) - 1) = klo + j by omega] at this
    rwa [List.getD_eq_getElem?_getD] at this

/-! ## The truncated walk -/

theorem poisSeq_length (MU : ℕ) : ∀ n k t, (poisSeq MU n k t).length = n + 1
  | 0, _, _ => rfl
  | n + 1, k, t => by simp [poisSeq, poisSeq_length MU n]

/-- Every entry of `poisSeq` from an upper bound of `p_k` is an upper bound of the corresponding weight. -/
theorem poisSeq_bd {MU : ℕ} : ∀ n k t, poisR (fxR MU) k ≤ fxR t →
    ∀ i ≤ n, poisR (fxR MU) (k + i) ≤ fxR ((poisSeq MU n k t).getD i 0)
  | 0, k, t, h, i, hi => by
    obtain rfl : i = 0 := by omega
    simpa [poisSeq] using h
  | n + 1, k, t, h, i, hi => by
    have h' : poisR (fxR MU) (k + 1) ≤ fxR (cdiv (mulUp t MU) (k + 1)) := by
      rw [poisR_succ]
      calc poisR (fxR MU) k * fxR MU / (k + 1) ≤ fxR t * fxR MU / (k + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (fxR_nonneg _)) (by positivity)
        _ ≤ fxR (mulUp t MU) / ((k + 1 : ℕ) : ℝ) := by
            push_cast
            exact div_le_div_of_nonneg_right (le_fxR_mulUp t MU) (by positivity)
        _ ≤ _ := le_fxR_ceilDiv _ k.succ_pos
    cases i with
    | zero => simpa [poisSeq] using h
    | succ i =>
      have := poisSeq_bd n (k + 1) _ h' i (by omega)
      simp only [poisSeq, List.getD_cons_succ]
      rwa [show k + (i + 1) = k + 1 + i by omega]

/-! ## Soundness of the tables -/

/-- **The window table**: if `windowOk` accepts the window `[klo, khi]` of `K ∼ Pois(μ)`, then `windowPm` has one
entry per point of the window, entry `j` bounds `P(clamp(K, klo, khi) = klo + j)`, and the excess bounds
`E(K − khi)⁺`. -/
theorem windowPm_sound {stop MU klo khi : ℕ} (h : windowOk stop MU klo khi = true) :
    (windowPm MU klo khi).1.length = khi + 1 - klo ∧
    (∀ j < khi + 1 - klo,
      expect (poisPMF (fxN MU)) (fun k => if clampN klo khi k = klo + j then 1 else 0) ≤
        ENNReal.ofReal (fxR ((windowPm MU klo khi).1.getD j 0))) ∧
    expect (poisPMF (fxN MU)) (fun k => ENNReal.ofReal ((k : ℝ) - khi)) ≤
      ENNReal.ofReal (fxR (windowPm MU klo khi).2) := by
  simp only [windowOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hMU, hlo⟩, hhi⟩, -⟩, -⟩, hS⟩, hlow⟩, hkhi⟩, hd⟩, hd2⟩ := h
  rw [windowRatios_m] at hlo hhi hlow
  have hμlt : fxR MU < khi + 1 := by
    have := (fxR_lt_natCast_iff MU (khi + 1)).2 hkhi
    push_cast at this
    exact this
  set w := windowRatios MU klo khi with hw
  set tab := w.table klo khi with htab
  set sLo := w.sLo klo khi with hsLo
  have hP : 0 ≤ poisR (fxR MU) (MU / Fx) := poisR_nonneg (fxR_nonneg _) _
  have hlen : tab.length = khi + 1 - klo := windowRatios_table_length hlo hhi
  have htb := windowRatios_table_bd hMU hlo hhi
  have hSP : fxR sLo * poisR (fxR MU) (MU / Fx) ≤ 1 := by
    have := sum_lo_le tab klo (by rw [hlen]; exact htb)
    rw [hlen] at this
    exact this.trans (sum_poisR_le_one (fxN MU) klo _)
  have hUp : ∀ k x, RatioBd (fxR MU) (poisR (fxR MU) (MU / Fx)) k x → poisR (fxR MU) k ≤ fxR (divUp x.1 sLo) :=
    fun k x hx => poisR_le_divUp hS hSP hx
  set pm0 := tab.map fun x => divUp x.1 sLo with hpm0def
  have hpm0len : pm0.length = khi + 1 - klo := by rw [List.length_map, hlen]
  have hpm0 : ∀ j < khi + 1 - klo, poisR (fxR MU) (klo + j) ≤ fxR (pm0.getD j 0) := fun j hj => by
    rw [getD_map_of_lt _ _ (hlen ▸ hj) (0, 0)]
    exact hUp _ _ (htb j hj)
  set c := divUp (divUp (w.down.getD (MU / Fx - klo) (0, 0)).1 sLo) ((MU - (klo - 1) * Fx) * Fx / MU) with hc
  set pm1 := if 0 < klo then mapHead (· + c) pm0 else pm0 with hpm1def
  have hpm1len : pm1.length = khi + 1 - klo := by
    rw [hpm1def]; split_ifs <;> simp [length_mapHead, hpm0len]
  have hpm1 : ∀ j < khi + 1 - klo, pm1.getD j 0 = if j = 0 ∧ 0 < klo then pm0.getD 0 0 + c else pm0.getD j 0 := by
    intro j hj
    rw [hpm1def]
    by_cases hk : 0 < klo
    · rw [ite_eq_left hk, getD_mapHead _ _ _ (List.ne_nil_of_length_pos (by omega))]
      by_cases hj0 : j = 0
      · simp [hj0, hk]
      · simp [hj0]
    · simp [hk]
  have hpm : (windowPm MU klo khi).1 = mapLast (fun p => divUp p (((khi + 1) * Fx - MU) / (khi + 1))) pm1 := rfl
  have hex : (windowPm MU klo khi).2 = divUp (divUp (w.up.getD (khi - MU / Fx) (0, 0)).1 sLo)
      (((khi + 2) * Fx - MU) ^ 2 / ((khi + 2) ^ 2 * Fx)) := rfl
  refine ⟨by rw [hpm, length_mapLast, hpm1len], fun j hj => ?_, ?_⟩
  · rw [hpm, getD_mapLast _ _ _ (by rw [hpm1len]; exact hj), hpm1len]
    by_cases hjL : j + 1 = khi + 1 - klo
    · rw [ite_eq_left hjL, hpm1 j hj, ite_eq_right (by omega)]
      have hkj : klo + j = khi := by omega
      have hind : (fun k => if clampN klo khi k = klo + j then (1 : ℝ≥0∞) else 0) =
          fun k => if khi ≤ k then 1 else 0 := by
        funext k
        rw [hkj]
        exact if_congr (clampN_eq_hi_iff (by omega)) rfl rfl
      rw [hind]
      refine (pois_upper_tail (fxN MU) khi hμlt).trans ?_
      exact ofReal_div_le_fxR_divUp (poisR_nonneg (fxR_nonneg _) _) (hkj ▸ hpm0 j hj) hd (fxR_tailDiv_le hkhi)
    · rw [ite_eq_right hjL]
      by_cases hj0 : j = 0
      · subst hj0
        rw [hpm1 0 hj]
        have hind : (fun k => if clampN klo khi k = klo + 0 then (1 : ℝ≥0∞) else 0) =
            fun k => if k ≤ klo then 1 else 0 := by
          funext k
          exact if_congr (clampN_eq_lo_iff (by omega)) rfl rfl
        rw [hind]
        by_cases hk : 0 < klo
        · rw [ite_eq_left ⟨rfl, hk⟩]
          obtain ⟨⟨-, hc1⟩, hc2⟩ := hlow.resolve_left (by omega)
          have hsplit : (fun k => if k ≤ klo then (1 : ℝ≥0∞) else 0) =
              fun k => (if k = klo then 1 else 0) + (if k ≤ klo - 1 then 1 else 0) := by
            funext k
            by_cases h1 : k = klo
            · simp [h1, show ¬ klo ≤ klo - 1 by omega]
            · by_cases h2 : k ≤ klo - 1
              · simp [h1, h2, show k ≤ klo by omega]
              · simp [h1, h2, show ¬ k ≤ klo by omega]
          rw [hsplit, expect_add, expect_poisPMF_eq, fxR_add,
            ENNReal.ofReal_add (fxR_nonneg _) (fxR_nonneg _)]
          refine add_le_add (ENNReal.ofReal_le_ofReal (by simpa using hpm0 0 hj)) ?_
          refine (pois_lower_tail (fxN MU) (klo - 1) ((natCast_lt_fxR_iff _ _).2 hc1)).trans ?_
          have hi : MU / Fx - klo < w.down.length := by
            rw [hw, windowRatios_down_length, ite_eq_left hk]; omega
          have hdb := windowRatios_down_bd (khi := khi) hMU hlo _ hi
          rw [show MU / Fx - 1 - (MU / Fx - klo) = klo - 1 by omega] at hdb
          exact ofReal_div_le_fxR_divUp (poisR_nonneg (fxR_nonneg _) _) (hUp _ _ hdb) hc2 (fxR_lowDiv_le hc1)
        · rw [ite_eq_right (by omega)]
          have hk0 : klo = 0 := by omega
          have hind0 : (fun k => if k ≤ klo then (1 : ℝ≥0∞) else 0) = fun k => if k = 0 then 1 else 0 := by
            funext k
            exact if_congr (by omega) rfl rfl
          rw [hind0, expect_poisPMF_eq]
          exact ENNReal.ofReal_le_ofReal (by simpa [hk0] using hpm0 0 hj)
      · rw [hpm1 j hj, ite_eq_right (by omega)]
        have hind : (fun k => if clampN klo khi k = klo + j then (1 : ℝ≥0∞) else 0) =
            fun k => if k = klo + j then 1 else 0 := by
          funext k
          exact if_congr (clampN_eq_iff (by omega) (by omega)) rfl rfl
        rw [hind, expect_poisPMF_eq]
        exact ENNReal.ofReal_le_ofReal (hpm0 j hj)
  · rw [hex]
    refine (pois_excess (fxN MU) khi (by simp only [coe_fxN]; linarith)).trans ?_
    have hi : khi - MU / Fx < w.up.length := by
      rw [hw, windowRatios_up_length]; omega
    have hub := windowRatios_up_bd (klo := klo) (khi := khi) _ hi
    rw [show MU / Fx + 1 + (khi - MU / Fx) = khi + 1 by omega] at hub
    exact ofReal_div_le_fxR_divUp (poisR_nonneg (fxR_nonneg _) _) (hUp _ _ hub) hd2
      (fxR_exDiv_le (lt_of_lt_of_le hkhi (Nat.mul_le_mul_right _ (by omega))))

/-- **The truncated table**: if `poisOk` accepts `kmax` for `K ∼ Pois(μ)`, then `poisTable` has `kmax + 1` entries,
entry `j` bounds `P(min(K, kmax) = j)`, and the excess bounds `E(K − kmax)⁺`. -/
theorem poisTable_sound {stop MU kmax : ℕ} (h : poisOk stop MU kmax = true) :
    (poisTable MU kmax).1.length = kmax + 1 ∧
    (∀ j ≤ kmax,
      expect (poisPMF (fxN MU)) (fun k => if min k kmax = j then 1 else 0) ≤
        ENNReal.ofReal (fxR ((poisTable MU kmax).1.getD j 0))) ∧
    expect (poisPMF (fxN MU)) (fun k => ENNReal.ofReal ((k : ℝ) - kmax)) ≤
      ENNReal.ofReal (fxR (poisTable MU kmax).2) := by
  simp only [poisOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hlt⟩, hd⟩, hd2⟩ := h
  have hμ0 : poisR (fxR MU) 0 ≤ fxR (expNegUp MU) := by simpa [poisR] using le_fxR_expNegUp MU
  have hpm : (poisTable MU kmax).1 = (poisTerms MU kmax).take kmax ++
      [divUp ((poisTerms MU kmax).getD kmax 0) (((kmax + 1) * Fx - MU) / (kmax + 1))] := by
    simp only [poisTable]
  have hex : (poisTable MU kmax).2 = divUp ((poisTerms MU kmax).getD (kmax + 1) 0)
      (((kmax + 2) * Fx - MU) ^ 2 / ((kmax + 2) ^ 2 * Fx)) := by
    simp only [poisTable]
  have hT : poisTerms MU kmax = poisSeq MU (kmax + 1) 0 (expNegUp MU) := by simp only [poisTerms]
  generalize ht : poisTerms MU kmax = t at hpm hex hT
  subst hT
  have htlen : (poisSeq MU (kmax + 1) 0 (expNegUp MU)).length = kmax + 2 := poisSeq_length MU (kmax + 1) 0 _
  have htb : ∀ i ≤ kmax + 1, poisR (fxR MU) i ≤ fxR ((poisSeq MU (kmax + 1) 0 (expNegUp MU)).getD i 0) :=
    fun i hi => by
      have := poisSeq_bd (kmax + 1) 0 (expNegUp MU) hμ0 i hi
      rwa [Nat.zero_add] at this
  set t := poisSeq MU (kmax + 1) 0 (expNegUp MU) with htdef
  have hμlt : fxR MU < kmax + 1 := by
    have := (fxR_lt_natCast_iff MU (kmax + 1)).2 hlt
    push_cast at this
    exact this
  have htk : (t.take kmax).length = kmax := by simp [htlen]
  refine ⟨by rw [hpm]; simp [htlen], fun j hj => ?_, ?_⟩
  · rw [hpm]
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · have e : (t.take kmax ++ [divUp (t.getD kmax 0) (((kmax + 1) * Fx - MU) / (kmax + 1))]).getD j 0 =
          t.getD j 0 := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [htk]; exact hj), List.getElem?_take, ite_eq_left hj]
      rw [e]
      have hind : (fun k => if min k kmax = j then (1 : ℝ≥0∞) else 0) = fun k => if k = j then 1 else 0 := by
        funext k
        exact if_congr (by omega) rfl rfl
      rw [hind, expect_poisPMF_eq]
      exact ENNReal.ofReal_le_ofReal (htb j (by omega))
    · have e : (t.take j ++ [divUp (t.getD j 0) (((j + 1) * Fx - MU) / (j + 1))]).getD j 0 =
          divUp (t.getD j 0) (((j + 1) * Fx - MU) / (j + 1)) := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [htk]), htk, Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
      rw [e]
      have hind : (fun k => if min k j = j then (1 : ℝ≥0∞) else 0) = fun k => if j ≤ k then 1 else 0 := by
        funext k
        exact if_congr (by omega) rfl rfl
      rw [hind]
      refine (pois_upper_tail (fxN MU) j hμlt).trans ?_
      exact ofReal_div_le_fxR_divUp (poisR_nonneg (fxR_nonneg _) _) (htb j (by omega)) hd (fxR_tailDiv_le hlt)
  · rw [hex]
    refine (pois_excess (fxN MU) kmax (by simp only [coe_fxN]; linarith)).trans ?_
    exact ofReal_div_le_fxR_divUp (poisR_nonneg (fxR_nonneg _) _) (htb (kmax + 1) le_rfl) hd2
      (fxR_exDiv_le (lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ (by omega))))

end leanSphincs.Rom
