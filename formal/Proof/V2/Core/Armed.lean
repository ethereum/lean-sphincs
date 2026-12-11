module

public import Proof.Unified.Bellman
public import Proof.V2.Core.Params

@[expose] public section

/-!
# The armed budget `A_C(p, n)` (PHASE1B-v2 §1.2, §2)

- `B(p, n) = ∏_{i<n} r_{p,i} = (1 − ν)^n (S − p − n)/(S − p)`: the existing core's `Unified.budget`.
- `D_C(n) = (1 − C)^n` and `A_C(p, n) = min(B(p, n), D_C(n))`: the existing core's `Unified.bellmanA p n (1 − C)`.

Lemmas A1 (probe) and A2 (digest) are the existing core's `bellmanA_probe` and `bellmanA_digest`. A5 (any step)
and A6 (monotonicity) are stated here. Everything is in `ℝ≥0∞`, as the existing core.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open Security.HiddenDebt (spaceReal space probeFactor)

/-- `B(p, n)`, the exact armed budget (PHASE1B-v2 §1.2). -/
noncomputable abbrev armedB (p n : ℕ) : ℝ≥0∞ := Security.Unified.budget p n

/-- `A_C(p, n) = min(B(p, n), (1 − C)^n)` (PHASE1B-v2 §1.2). -/
noncomputable def armedA (C : ℝ≥0∞) (p n : ℕ) : ℝ≥0∞ := Security.Unified.bellmanA p n (1 - C)

/-- `f_p` in `ℝ≥0∞`: the existing core's `probeFactor p · (1 − 1/S)`. -/
noncomputable def fPE (p : ℕ) : ℝ≥0∞ := probeFactor p * (1 - 1 / space)

/-- `B(p, n) = (1 − ν)^n (S − p − n)/(S − p)`. -/
theorem armedB_eq (p n : ℕ) :
    armedB p n = ENNReal.ofReal ((1 - nu) ^ n * ((spaceReal - p - n) / (spaceReal - p))) := by
  unfold armedB Security.Unified.budget nu
  congr 1
  ring

/-- `fPE p = f_p`. -/
theorem fPE_eq (p : ℕ) (hp : (p : ℝ) + 1 ≤ spaceReal) : fPE p = ENNReal.ofReal (fP p) := by
  have hS := Security.HiddenDebt.spaceReal_pos
  have hfresh : (1 : ℝ≥0∞) - 1 / space = ENNReal.ofReal (1 - nu) := by
    rw [ENNReal.ofReal_sub _ nu_pos.le, ENNReal.ofReal_one, nu, ENNReal.ofReal_div_of_pos hS, ENNReal.ofReal_one,
      ← Security.HiddenDebt.space_eq_ofReal]
  have ha : 0 ≤ 1 - aP p := by
    unfold aP
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  rw [fPE, fP, hfresh, probeFactor, mul_comm (1 - nu), ENNReal.ofReal_mul ha]
  rfl

/-- **A1** (probe; PHASE1B-v2 §2): `A(p, n+1) ≤ f_p A(p+1, n)`. The existing core's `bellmanA_probe`. -/
theorem armedA_probe (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedA C p (n + 1) ≤ fPE p * armedA C (p + 1) n :=
  Security.Unified.bellmanA_probe p n (1 - C) hb

/-- **A2** (digest; PHASE1B-v2 §2): `A(p, n+1) ≤ (1 − C) A(p, n)`. The existing core's `bellmanA_digest`. -/
theorem armedA_digest (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedA C p (n + 1) ≤ (1 - C) * armedA C p n :=
  Security.Unified.bellmanA_digest p n (1 - C) hb

/-- `B(p, n) ≤ (1 − ν)^{2n}`: each ratio `r_{p,i}` is at most `(1 − ν)²` (in closed form,
`(S − p − n)/(S − p) ≤ 1 − n/S ≤ (1 − ν)^n` by Bernoulli). -/
theorem armedB_le_pow (p n : ℕ) (hb : (p + n : ℝ) < spaceReal) :
    armedB p n ≤ ENNReal.ofReal ((1 - nu) ^ 2) ^ n := by
  have hS := Security.HiddenDebt.spaceReal_pos
  have h0 := nu_pos
  have h1 := nu_le_half
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hνS : nu * spaceReal = 1 := by rw [nu, one_div, inv_mul_cancel₀ hS.ne']
  have hbern : 1 + n * -nu ≤ (1 + -nu) ^ n := one_add_mul_le_pow (by linarith) n
  rw [← sub_eq_add_neg] at hbern
  have hfrac : (spaceReal - p - n) / (spaceReal - p) ≤ (1 - nu) ^ n := by
    rw [div_le_iff₀ (by linarith)]
    calc spaceReal - p - n ≤ (1 + n * -nu) * (spaceReal - p) := by
          nlinarith [mul_nonneg (mul_nonneg hn h0.le) hp]
      _ ≤ (1 - nu) ^ n * (spaceReal - p) := mul_le_mul_of_nonneg_right hbern (by linarith)
  rw [armedB_eq, ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul, two_mul, pow_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfrac (pow_nonneg one_sub_nu_pos.le n))

/-- One more step multiplies `B` by `r_{p,n} = (1 − ν)(1 − 1/(S − p − n)) ≤ (1 − ν)²`. -/
theorem armedB_succ_le (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedB p (n + 1) ≤ ENNReal.ofReal ((1 - nu) ^ 2) * armedB p n := by
  have hS := Security.HiddenDebt.spaceReal_pos
  have h0 := nu_pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hνS : nu * spaceReal = 1 := by rw [nu, one_div, inv_mul_cancel₀ hS.ne']
  have key : spaceReal - p - (n + 1) ≤ (1 - nu) * (spaceReal - p - n) := by
    nlinarith [mul_nonneg h0.le (add_nonneg hp hn)]
  have hq : 0 ≤ (1 - nu) ^ (n + 1) / (spaceReal - p) :=
    div_nonneg (pow_nonneg one_sub_nu_pos.le _) (by linarith)
  rw [armedB_eq, armedB_eq, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  calc (1 - nu) ^ (n + 1) * ((spaceReal - p - (n + 1)) / (spaceReal - p))
      = (1 - nu) ^ (n + 1) / (spaceReal - p) * (spaceReal - p - (n + 1)) := by ring
    _ ≤ (1 - nu) ^ (n + 1) / (spaceReal - p) * ((1 - nu) * (spaceReal - p - n)) :=
        mul_le_mul_of_nonneg_left key hq
    _ = (1 - nu) ^ 2 * ((1 - nu) ^ n * ((spaceReal - p - n) / (spaceReal - p))) := by ring

/-- **A5** (any step; PHASE1B-v2 §2): `A(p, n+1) ≤ (1 − γ⋆) A(p, n)`, with `1 − γ⋆ = (1 − ν)²`. If the minimum is
`B`, its ratio is at most `(1 − ν)²`; if it is `D^n` with `D = 1 − C ≤ (1 − ν)²`, the ratio of `D^n` is; otherwise
`B(p, n) ≤ (1 − ν)^{2n} ≤ D^n`, and the `B` ratio applies again. -/
theorem armedA_step (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedA C p (n + 1) ≤ ENNReal.ofReal (1 - gammaStar) * armedA C p n := by
  rw [one_sub_gammaStar]
  have hB := armedB_succ_le p n hb
  unfold armedA Security.Unified.bellmanA
  rcases le_total (armedB p n) ((1 - C) ^ n) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hB
  rw [min_eq_right h]
  rcases le_total (1 - C) (ENNReal.ofReal ((1 - nu) ^ 2)) with hD | hD
  · rw [pow_succ']
    exact (min_le_right _ _).trans (mul_le_mul_left hD _)
  · refine (min_le_left _ _).trans (hB.trans (mul_le_mul_right ?_ _))
    exact (armedB_le_pow p n (by linarith)).trans (pow_le_pow_left' hD n)

/-- **A6** (PHASE1B-v2 §2): `A` is nonincreasing in `p`. -/
theorem armedA_anti_p (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedA C (p + 1) n ≤ armedA C p n := by
  unfold armedA Security.Unified.bellmanA
  refine min_le_min ?_ le_rfl
  unfold Security.Unified.budget
  apply ENNReal.ofReal_le_ofReal
  have hS := Security.HiddenDebt.spaceReal_pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hS1 : 1 ≤ spaceReal := by have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; linarith
  have hpow : 0 ≤ (1 - 1 / spaceReal) ^ n := pow_nonneg (by rw [sub_nonneg, div_le_one hS]; exact hS1) n
  refine mul_le_mul_of_nonneg_right ?_ hpow
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **A6**: `A` is nonincreasing in `n`. -/
theorem armedA_anti_n (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedA C p (n + 1) ≤ armedA C p n :=
  Security.Unified.bellmanA_anti_r p (tsub_le_self) hb

/-- **A6**: `A` is nonincreasing in `C`. -/
theorem armedA_anti_C {C C' : ℝ≥0∞} (h : C ≤ C') (p n : ℕ) : armedA C' p n ≤ armedA C p n :=
  Security.Unified.bellmanA_mono_u p n (tsub_le_tsub_left h 1)

/-- **A6**: `A ≤ 1`. -/
theorem armedA_le_one (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n : ℝ) < spaceReal) : armedA C p n ≤ 1 :=
  Security.Unified.bellmanA_le_one p n (1 - C) hb

/-- **A6**: `min(B, rD) ≥ r·min(B, D)` for `r ≤ 1`, in the form used by L-Δc: a cover larger by `ΔC` costs at
most a factor `(1 − ΔC/(1 − C))^n`. -/
theorem armedA_cover_step (C ΔC : ℝ≥0∞) (hC : C + ΔC < 1) (p n : ℕ) :
    (1 - ΔC / (1 - C)) ^ n * armedA C p n ≤ armedA (C + ΔC) p n := by
  unfold armedA Security.Unified.bellmanA
  rw [Security.Unified.mul_min_ennreal]
  refine min_le_min (mul_le_of_le_one_left' (pow_le_one₀ zero_le tsub_le_self)) ?_
  rw [← mul_pow]
  refine pow_le_pow_left' (le_of_eq ?_) n
  have hC1 : C < 1 := lt_of_le_of_lt le_self_add hC
  have hne : 1 - C ≠ 0 := (tsub_pos_of_lt hC1).ne'
  have hnt : 1 - C ≠ ⊤ := ne_top_of_le_ne_top one_ne_top tsub_le_self
  rw [ENNReal.sub_mul fun _ _ => hnt, one_mul, ENNReal.div_mul_cancel hne hnt, tsub_tsub]

end leanSphincs.V2
