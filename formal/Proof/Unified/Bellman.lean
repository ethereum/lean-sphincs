module

public import Proof.LazyRun.Saturation
public import Mathlib.Order.CompletePartialOrder
public import Proof.Classification.Win

@[expose] public section

/-! Survival functions of the random-oracle bound, with `S = 2^digestBits`. The survival budget after `p` probes
with `r` queries left is `budget p r = (1 - r / (S - p)) (1 - 1 / S)^r`. The function
`bellmanA p r u := min (budget p r) (u ^ r)` satisfies the probe step
(`bellmanA p (r + 1) u ≤ probeFactor p * (1 - 1 / space) * bellmanA (p + 1) r u`, `bellmanA_probe`) and the
digest step (`bellmanA p (r + 1) u ≤ u * bellmanA p r u`, `bellmanA_digest`). -/

open ENNReal

namespace leanSphincs.Security.Unified

variable [Params]

open Concrete HiddenDebt EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-! ### Exact survival budget `budget` (linear probe factor × geometric fresh factor) -/

/-- Tight survival budget after `probes` probes with `remaining` queries left:
`(1 - remaining / (S - probes)) * (1 - 1 / S) ^ remaining`. -/
noncomputable def budget (probes remaining : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((spaceReal - probes - remaining) / (spaceReal - probes) * (1 - 1 / spaceReal) ^ remaining)

theorem budget_le_one (probes remaining : ℕ) (hbudget : (probes + remaining : ℝ) < spaceReal) :
    budget probes remaining ≤ 1 := by
  rw [budget, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hden : 0 < spaceReal - probes := by linarith
  have h1 : (spaceReal - probes - remaining) / (spaceReal - probes) ≤ 1 :=
    (div_le_one hden).mpr (by linarith [(Nat.cast_nonneg remaining : (0 : ℝ) ≤ remaining)])
  have h2 : 0 ≤ (spaceReal - probes - remaining) / (spaceReal - probes) :=
    div_nonneg (by linarith) hden.le
  have h1s_nn : 0 ≤ 1 - 1 / spaceReal := by
    have hge : (1 : ℝ) ≤ spaceReal := by
      unfold spaceReal; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    rw [sub_nonneg, div_le_one hsp]; exact hge
  have h1s_le : 1 - 1 / spaceReal ≤ 1 := by linarith [div_pos one_pos hsp]
  have hpow : (1 - 1 / spaceReal) ^ remaining ≤ 1 := pow_le_one₀ h1s_nn h1s_le
  nlinarith

theorem budget_succ_le (probes remaining : ℕ) (hbudget : (probes + remaining + 1 : ℝ) ≤ spaceReal) :
    budget probes (remaining + 1) ≤ budget probes remaining := by
  rw [budget, budget]
  apply ENNReal.ofReal_le_ofReal
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hden : 0 < spaceReal - probes := by linarith
  have h1s_nn : 0 ≤ 1 - 1 / spaceReal := by
    have hge : (1 : ℝ) ≤ spaceReal := by
      unfold spaceReal; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    rw [sub_nonneg, div_le_one hsp]; exact hge
  have h1s_le : 1 - 1 / spaceReal ≤ 1 := by linarith [div_pos one_pos hsp]
  push_cast
  have hlow : 0 ≤ (spaceReal - probes - (remaining + 1)) / (spaceReal - probes) :=
    div_nonneg (by linarith) hden.le
  have hord : (spaceReal - probes - (remaining + 1)) / (spaceReal - probes) ≤
      (spaceReal - probes - remaining) / (spaceReal - probes) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  have hpow : (1 - 1 / spaceReal) ^ (remaining + 1) ≤ (1 - 1 / spaceReal) ^ remaining := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg h1s_nn _) h1s_le
  exact mul_le_mul hord hpow (pow_nonneg h1s_nn _) (hlow.trans hord)

theorem budget_probe (probes remaining : ℕ) (hbudget : (probes + remaining + 1 : ℝ) < spaceReal) :
    budget probes (remaining + 1) = probeFactor probes * (1 - 1 / space) * budget (probes + 1) remaining := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hden : 0 < spaceReal - probes - 1 := by linarith [(Nat.cast_nonneg remaining : (0 : ℝ) ≤ remaining)]
  have hden' : 0 < spaceReal - probes := by linarith
  have hfactor : 0 ≤ 1 - 1 / (spaceReal - probes) := by
    rw [sub_nonneg, div_le_one hden']; linarith
  have h1s_nn : 0 ≤ 1 - 1 / spaceReal := by
    have hge : (1 : ℝ) ≤ spaceReal := by
      unfold spaceReal; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    rw [sub_nonneg, div_le_one hsp]; exact hge
  have hfresh : (1 : ℝ≥0∞) - 1 / space = ENNReal.ofReal (1 - 1 / spaceReal) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hsp,
      ENNReal.ofReal_one]
    congr 1; unfold space spaceReal
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hden1 : spaceReal - ((probes : ℝ) + 1) ≠ 0 := by linarith
  have hden0 : spaceReal - (probes : ℝ) ≠ 0 := hden'.ne'
  rw [budget, budget, probeFactor, hfresh, ← ENNReal.ofReal_mul hfactor,
    ← ENNReal.ofReal_mul (mul_nonneg hfactor h1s_nn)]
  congr 1
  push_cast
  have key : (spaceReal - probes - (remaining + 1)) / (spaceReal - probes) =
      (1 - 1 / (spaceReal - probes)) * ((spaceReal - (probes + 1) - remaining) / (spaceReal - (probes + 1))) := by
    field_simp; ring
  rw [key, pow_succ']; ring

/-! ### Exact multiplicative cover + probe survival `bellmanA` -/

noncomputable def bellmanA (p r : ℕ) (u : ℝ≥0∞) : ℝ≥0∞ :=
  min (budget p r) (u ^ r)

theorem bellmanA_le_one (p r : ℕ) (u : ℝ≥0∞) (hb : (p + r : ℝ) < spaceReal) : bellmanA p r u ≤ 1 :=
  (min_le_left _ _).trans (budget_le_one p r hb)

theorem bellmanA_le_budget (p r : ℕ) (u : ℝ≥0∞) : bellmanA p r u ≤ budget p r :=
  min_le_left _ _

theorem bellmanA_mono_u (p r : ℕ) {u v : ℝ≥0∞} (h : u ≤ v) :
    bellmanA p r u ≤ bellmanA p r v :=
  min_le_min le_rfl (pow_le_pow_left' h r)

theorem bellmanA_anti_r (p : ℕ) {r : ℕ} {u : ℝ≥0∞} (hu : u ≤ 1)
    (hb : (p + r + 1 : ℝ) < spaceReal) :
    bellmanA p (r + 1) u ≤ bellmanA p r u := by
  refine min_le_min ?_ ?_
  · exact budget_succ_le p r hb.le
  · rw [pow_succ']
    exact mul_le_of_le_one_left' hu

/-! ### Probe step for `bellmanA` (Bernoulli bound) -/

theorem budget_le_probeFactor_mul_fresh_pow (p r : ℕ) (hb : (p + r : ℝ) < spaceReal) :
    budget p r ≤ (probeFactor p * (1 - 1 / space)) ^ r := by
  unfold budget probeFactor
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hpos : (0 : ℝ) < spaceReal - p := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  have h1s : (0 : ℝ) ≤ 1 - 1 / spaceReal := by
    have hge : (1 : ℝ) ≤ spaceReal := by
      unfold spaceReal
      exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    rw [sub_nonneg, div_le_one hsp]
    exact hge
  have hp1 : (0 : ℝ) ≤ (spaceReal - p - 1) / (spaceReal - p) := by
    by_cases hr : r = 0
    · subst hr
      have : (p : ℝ) < spaceReal := by simpa using hb
      have hnat : p < 2 ^ digestBits := by
        have : (p : ℝ) < (2 ^ digestBits : ℕ) := by simpa [spaceReal] using this
        exact_mod_cast this
      have : (p : ℝ) + 1 ≤ spaceReal := by
        unfold spaceReal; exact_mod_cast (Nat.succ_le_of_lt hnat)
      exact div_nonneg (by linarith) hpos.le
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr
      exact div_nonneg (by linarith) hpos.le
  have hfresh : (1 : ℝ≥0∞) - 1 / space = ENNReal.ofReal (1 - 1 / spaceReal) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hsp,
      ENNReal.ofReal_one]
    congr 1
    unfold space spaceReal
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hp1_eq : 1 - 1 / (spaceReal - p) = (spaceReal - p - 1) / (spaceReal - p) := by
    field_simp [hpos.ne']
  rw [hp1_eq, hfresh, ← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_pow (mul_nonneg hp1 h1s)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1s r)
  have hbern : 1 + (r : ℝ) * (-(1 / (spaceReal - p))) ≤ (1 + -(1 / (spaceReal - p))) ^ r := by
    apply one_add_mul_le_pow
    have hge1 : (1 : ℝ) ≤ spaceReal - p := by
      have : (p : ℝ) < (2 ^ digestBits : ℕ) := by
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        simpa [spaceReal] using (by linarith : (p : ℝ) < spaceReal)
      have hnat : p < 2 ^ digestBits := by exact_mod_cast this
      unfold spaceReal
      have : p + 1 ≤ 2 ^ digestBits := Nat.succ_le_of_lt hnat
      have : (p : ℝ) + 1 ≤ (2 ^ digestBits : ℕ) := by exact_mod_cast this
      push_cast at this
      linarith
    have : 1 / (spaceReal - p) ≤ 1 := by rw [div_le_one hpos]; exact hge1
    linarith
  have heq1 : 1 + (r : ℝ) * (-(1 / (spaceReal - p))) = (spaceReal - p - r) / (spaceReal - p) := by
    field_simp [hpos.ne']; ring
  have heq2 : 1 + -(1 / (spaceReal - p)) = (spaceReal - p - 1) / (spaceReal - p) := by
    field_simp [hpos.ne']; ring
  rw [heq1, heq2] at hbern
  exact hbern

theorem mul_min_ennreal (c a b : ℝ≥0∞) : c * min a b = min (c * a) (c * b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_right h c)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_right h c)]

theorem bellmanA_probe (p r : ℕ) (u : ℝ≥0∞) (hb : (p + r + 1 : ℝ) < spaceReal) :
    bellmanA p (r + 1) u ≤ probeFactor p * (1 - 1 / space) * bellmanA (p + 1) r u := by
  unfold bellmanA
  rw [mul_min_ennreal]
  refine le_min ?_ ?_
  · calc min (budget p (r + 1)) (u ^ (r + 1)) ≤ budget p (r + 1) := min_le_left _ _
      _ = probeFactor p * (1 - 1 / space) * budget (p + 1) r := budget_probe p r hb
  · set f := probeFactor p * (1 - 1 / space) with hf
    rcases le_total u f with huf | hfu
    · calc min (budget p (r + 1)) (u ^ (r + 1)) ≤ u ^ (r + 1) := min_le_right _ _
        _ = u * u ^ r := pow_succ' u r
        _ ≤ f * u ^ r := mul_le_mul_left huf _
    · have hle : budget p (r + 1) ≤ f ^ (r + 1) := by
        have hb' : (p : ℝ) + ((r + 1 : ℕ) : ℝ) < spaceReal := by push_cast; linarith
        exact budget_le_probeFactor_mul_fresh_pow p (r + 1) hb'
      calc min (budget p (r + 1)) (u ^ (r + 1)) ≤ budget p (r + 1) := min_le_left _ _
        _ ≤ f ^ (r + 1) := hle
        _ = f * f ^ r := pow_succ' f r
        _ ≤ f * u ^ r := mul_le_mul_right (pow_le_pow_left' hfu r) _

/-! ### Digest step for `bellmanA` (log-concavity of `budget`) -/

theorem budget_step_ratio_pow_le (p r : ℕ) (hb : (p + r + 1 : ℝ) < spaceReal) :
    ((spaceReal - p - r - 1) / (spaceReal - p - r)) ^ r ≤ (spaceReal - p - r) / (spaceReal - p) := by
  have hden0 : (0 : ℝ) < spaceReal - p - r := by linarith
  have hdenp : (0 : ℝ) < spaceReal - p := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  -- Induction on r: prove for all k ≤ r, ((N - p - r - 1)/(N - p - r))^k ≤ (N - p - k)/(N - p)
  suffices h : ∀ k : ℕ, k ≤ r →
      ((spaceReal - p - r - 1) / (spaceReal - p - r)) ^ k ≤ (spaceReal - p - k) / (spaceReal - p) by
    exact h r le_rfl
  intro k hk
  induction k with
  | zero => simp [div_self hdenp.ne']
  | succ k ih =>
      have hk' : k ≤ r := Nat.le_of_succ_le hk
      have hih := ih hk'
      have hk1 : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
      have hposk : (0 : ℝ) < spaceReal - p - k := by linarith
      have hfac0 : (0 : ℝ) ≤ (spaceReal - p - r - 1) / (spaceReal - p - r) :=
        div_nonneg (by linarith) hden0.le
      have hfac_le : (spaceReal - p - r - 1) / (spaceReal - p - r) ≤
          (spaceReal - p - (k + 1 : ℕ)) / (spaceReal - p - k) := by
        rw [div_le_div_iff₀ hden0 hposk]
        push_cast
        nlinarith
      calc ((spaceReal - p - r - 1) / (spaceReal - p - r)) ^ (k + 1)
          = ((spaceReal - p - r - 1) / (spaceReal - p - r)) ^ k *
              ((spaceReal - p - r - 1) / (spaceReal - p - r)) := pow_succ _ k
        _ ≤ ((spaceReal - p - k) / (spaceReal - p)) *
              ((spaceReal - p - (k + 1 : ℕ)) / (spaceReal - p - k)) := by
            apply mul_le_mul hih hfac_le hfac0
            exact div_nonneg hposk.le hdenp.le
        _ = (spaceReal - p - (k + 1 : ℕ)) / (spaceReal - p) := by
            field_simp [hposk.ne', hdenp.ne']

theorem bellmanA_digest (p r : ℕ) (u : ℝ≥0∞) (hb : (p + r + 1 : ℝ) < spaceReal) :
    bellmanA p (r + 1) u ≤ u * bellmanA p r u := by
  unfold bellmanA
  rw [mul_min_ennreal]
  refine le_min ?_ ?_
  · rcases le_total (budget p (r + 1)) (u * budget p r) with hle | hge
    · exact (min_le_left _ _).trans hle
    · -- Since u * budget p r ≤ budget p (r + 1), u ≤ ratio, so u^r ≤ budget p r!
      have hu_le : u ≤ ENNReal.ofReal (((spaceReal - p - r - 1) / (spaceReal - p - r)) * (1 - 1 / spaceReal)) := by
        have hpos1 : (0 : ℝ) < spaceReal - p - r := by linarith
        have hposp : (0 : ℝ) < spaceReal - p := by
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
          linarith
        have h1s_pos : (0 : ℝ) < 1 - 1 / spaceReal := by
          have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
          have hgt1 : (1 : ℝ) < spaceReal := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
          rw [sub_pos, div_lt_one hsp]
          exact hgt1
        have hbud_pos : (0 : ℝ) < ((spaceReal - p - r) / (spaceReal - p)) * (1 - 1 / spaceReal) ^ r := by
          positivity
        have hbud_ne0 : budget p r ≠ 0 := by
          unfold budget
          exact (ENNReal.ofReal_pos.2 hbud_pos).ne'
        have hbud_netop : budget p r ≠ ⊤ := ENNReal.ofReal_ne_top
        have hmul_eq : ENNReal.ofReal (((spaceReal - p - r - 1) / (spaceReal - p - r)) * (1 - 1 / spaceReal)) *
            budget p r = budget p (r + 1) := by
          unfold budget
          rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (by linarith) hpos1.le) h1s_pos.le)]
          congr 1
          rw [pow_succ]
          push_cast
          field_simp [hpos1.ne', hposp.ne']
          ring
        rw [← hmul_eq] at hge
        exact (ENNReal.mul_le_mul_iff_left hbud_ne0 hbud_netop).1 hge
      have hpow_le : u ^ r ≤ budget p r := by
        have hpos1 : (0 : ℝ) < spaceReal - p - r := by linarith
        have h1s_nonneg : (0 : ℝ) ≤ 1 - 1 / spaceReal := by
          have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
          have hgt1 : (1 : ℝ) < spaceReal := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
          rw [sub_nonneg, div_le_one hsp]; linarith
        have hfac0 : (0 : ℝ) ≤ ((spaceReal - p - r - 1) / (spaceReal - p - r)) * (1 - 1 / spaceReal) :=
          mul_nonneg (div_nonneg (by linarith) hpos1.le) h1s_nonneg
        calc u ^ r ≤ (ENNReal.ofReal (((spaceReal - p - r - 1) / (spaceReal - p - r)) * (1 - 1 / spaceReal))) ^ r :=
              pow_le_pow_left' hu_le r
          _ = ENNReal.ofReal ((((spaceReal - p - r - 1) / (spaceReal - p - r)) * (1 - 1 / spaceReal)) ^ r) :=
              (ENNReal.ofReal_pow hfac0 r).symm
          _ ≤ budget p r := by
              unfold budget
              apply ENNReal.ofReal_le_ofReal
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right (budget_step_ratio_pow_le p r hb) (pow_nonneg h1s_nonneg r)
      calc min (budget p (r + 1)) (u ^ (r + 1)) ≤ u ^ (r + 1) := min_le_right _ _
        _ = u * u ^ r := pow_succ' u r
        _ ≤ u * budget p r := mul_le_mul_right hpow_le u
  · calc min (budget p (r + 1)) (u ^ (r + 1)) ≤ u ^ (r + 1) := min_le_right _ _
      _ = u * u ^ r := pow_succ' u r

end leanSphincs.Security.Unified
