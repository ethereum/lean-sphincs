module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Elementary exponential inequalities for the closing functions

Real-variable facts behind the closing function `Φ⁺` (`PhiPlusAt`) of `Proof/Rom/Potential/Obl.lean`:
- `mul_one_sub_exp_neg_le`: `s ↦ (1 − e^{−s})/s` is nonincreasing (the concave `1 − e^{−s}` vanishes at `0`);
- `gain m κ u = m(1 − e^{−κu/m})`, the bonus `h` of `Φ⁺`: its bounds, its monotonicity in `m` and `κ`, its slope
  in `u`, and the ratio inequality `gain_ratio` behind the `u`-Lipschitz bound of `Φ⁺` in `c` (`phiNu_lip`);
- `one_sub_le_exp_neg_sub_sq`: `1 − u ≤ e^{−u − u²/2}` on `[0, 1)` (the comparison `P ≤ D` behind
  `SminusAt_eq_PAt`);
- `exp_neg_two_mul_mul_le`: `e^{−2δ}(1 + h + δ/2) ≤ 1 + h` (the monotonicity of `Φ⁺` in `u`, `PhiPlusAt_mono_u`);
- `exp_neg_quad_sub_le`: `t ↦ e^{−t(1+te)u}` loses at most `u` per unit of `t ≥ 0` when `u ≥ 2e` (the Lipschitz
  bound on `c ≥ 2`, `PhiPlusAt_lip_ge_two`).
-/

namespace leanSphincs.Rom

/-! ## Concavity of `1 − e^{−s}` -/

/-- `s′(1 − e^{−s}) ≤ s(1 − e^{−s′})` for `0 ≤ s′ ≤ s`: the concave `s ↦ 1 − e^{−s}` lies above its chord from
`0`, so `(1 − e^{−s})/s` is nonincreasing. -/
theorem mul_one_sub_exp_neg_le {s s' : ℝ} (hs' : 0 ≤ s') (hss : s' ≤ s) :
    s' * (1 - Real.exp (-s)) ≤ s * (1 - Real.exp (-s')) := by
  rcases (hs'.trans hss).eq_or_lt with hs | hs
  · subst hs
    obtain rfl := le_antisymm hss hs'
    simp
  have hs0 : s ≠ 0 := hs.ne'
  have hr0 : 0 ≤ s' / s := div_nonneg hs' hs.le
  have hr1 : s' / s ≤ 1 := (div_le_one hs).2 hss
  -- `e^{−s′} ≤ (1 − s′/s)e^0 + (s′/s)e^{−s}` by convexity of `exp`
  have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-s)) (sub_nonneg.2 hr1) hr0
    (sub_add_cancel 1 (s' / s))
  have harg : (1 - s' / s) • (0 : ℝ) + (s' / s) • (-s) = -s' := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp
  rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
  have h := mul_le_mul_of_nonneg_left hconv hs.le
  have e : s * (1 - s' / s + s' / s * Real.exp (-s)) = s - s' + s' * Real.exp (-s) := by
    field_simp
  rw [e] at h
  linarith

/-! ## The gain `m(1 − e^{−κu/m})` -/

/-- The gain `m(1 − e^{−κu/m})`; it is `0` when `m = 0` (`κ/0 = 0` in Lean). -/
noncomputable def gain (m k u : ℝ) : ℝ := m * (1 - Real.exp (-(k / m * u)))

theorem gain_zero_left (k u : ℝ) : gain 0 k u = 0 := by
  simp [gain]

theorem gain_nonneg {m k u : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hu : 0 ≤ u) : 0 ≤ gain m k u :=
  mul_nonneg hm (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (div_nonneg hk hm) hu))))

/-- `m(1 − e^{−κu/m}) ≤ κu`, from `1 − e^{−x} ≤ x`. -/
theorem gain_le {m k u : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hu : 0 ≤ u) : gain m k u ≤ k * u := by
  rcases hm.eq_or_lt with rfl | hm
  · rw [gain_zero_left]
    exact mul_nonneg hk hu
  have hm0 : m ≠ 0 := hm.ne'
  have h1 : 1 - Real.exp (-(k / m * u)) ≤ k / m * u := by
    linarith [Real.add_one_le_exp (-(k / m * u))]
  calc gain m k u ≤ m * (k / m * u) := mul_le_mul_of_nonneg_left h1 hm.le
    _ = k * u := by field_simp

/-- The gain is nondecreasing in `κ`. -/
theorem gain_mono_k {m k k' u : ℝ} (hm : 0 ≤ m) (hkk : k ≤ k') (hu : 0 ≤ u) : gain m k u ≤ gain m k' u := by
  unfold gain
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) 1) hm
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hkk hm) hu

/-- **The ratio inequality**: if `m/κ ≤ m′/κ′`, then `κ′·gain(m, κ) ≤ κ·gain(m′, κ′)`. With `s = κu/m ≥ s′ = κ′u/m′`
this is `mul_one_sub_exp_neg_le` scaled by `mm′/u`. -/
theorem gain_ratio {m m' k k' u : ℝ} (hm : 0 < m) (hm' : 0 < m') (hk' : 0 ≤ k') (hmk : m * k' ≤ m' * k)
    (hu : 0 ≤ u) : k' * gain m k u ≤ k * gain m' k' u := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [gain]
  have hm0 : m ≠ 0 := hm.ne'
  have hm0' : m' ≠ 0 := hm'.ne'
  have hu0 : u ≠ 0 := hu.ne'
  have hss : k' / m' * u ≤ k / m * u :=
    mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hm' hm).2 (by linarith)) hu.le
  have key := mul_le_mul_of_nonneg_left
    (mul_one_sub_exp_neg_le (mul_nonneg (div_nonneg hk' hm'.le) hu.le) hss) (mul_pos hm hm').le
  unfold gain
  refine le_of_mul_le_mul_left ?_ hu
  calc u * (k' * (m * (1 - Real.exp (-(k / m * u)))))
      = m * m' * (k' / m' * u * (1 - Real.exp (-(k / m * u)))) := by field_simp
    _ ≤ m * m' * (k / m * u * (1 - Real.exp (-(k' / m' * u)))) := key
    _ = u * (k * (m' * (1 - Real.exp (-(k' / m' * u))))) := by field_simp

/-- The gain is nondecreasing in `m > 0` (`gain_ratio` at `κ′ = κ`). -/
theorem gain_mono_m {m m' k u : ℝ} (hm : 0 < m) (hmm : m ≤ m') (hk : 0 ≤ k) (hu : 0 ≤ u) :
    gain m k u ≤ gain m' k u := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [gain]
  exact le_of_mul_le_mul_left
    (gain_ratio hm (hm.trans_le hmm) hk.le (mul_le_mul_of_nonneg_right hmm hk.le) hu) hk

/-- The gain grows by at most `κ` per unit of `u`: `gain(m, κ, u′) ≤ gain(m, κ, u) + κ(u′ − u)` for `u ≤ u′`. -/
theorem gain_le_add {m k u u' : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hu : 0 ≤ u) (huu : u ≤ u') :
    gain m k u' ≤ gain m k u + k * (u' - u) := by
  rcases hm.eq_or_lt with rfl | hm
  · rw [gain_zero_left, gain_zero_left, zero_add]
    exact mul_nonneg hk (sub_nonneg.2 huu)
  have hm0 : m ≠ 0 := hm.ne'
  have ha : Real.exp (-(k / m * u)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (div_nonneg hk hm.le) hu))
  have hb : 1 - Real.exp (-(k / m * (u' - u))) ≤ k / m * (u' - u) := by
    linarith [Real.add_one_le_exp (-(k / m * (u' - u)))]
  have hb0 : 0 ≤ 1 - Real.exp (-(k / m * (u' - u))) := sub_nonneg.2
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (div_nonneg hk hm.le) (sub_nonneg.2 huu))))
  have hsplit : Real.exp (-(k / m * u')) = Real.exp (-(k / m * u)) * Real.exp (-(k / m * (u' - u))) := by
    rw [← Real.exp_add]
    ring_nf
  have hmb : m * (k / m * (u' - u)) = k * (u' - u) := by field_simp
  -- `m e^{−a}(1 − e^{−b}) ≤ m b`
  have h : m * (Real.exp (-(k / m * u)) * (1 - Real.exp (-(k / m * (u' - u))))) ≤ m * (k / m * (u' - u)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos (-(k / m * u))]) hm.le
  unfold gain
  rw [hsplit]
  linarith

/-! ## Further exponential inequalities -/

/-- `1 − u ≤ e^{−u − u²/2}` on `[0, 1)`: `−log(1 − u) = Σ_n u^{n+1}/(n + 1) ≥ u + u²/2`. -/
theorem one_sub_le_exp_neg_sub_sq {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) : 1 - u ≤ Real.exp (-u - u ^ 2 / 2) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rwa [abs_of_nonneg hu])
  have h2 := sum_le_hasSum (Finset.range 2)
    (fun i _ => div_nonneg (pow_nonneg hu _) (by positivity)) hs
  norm_num [Finset.sum_range_succ] at h2
  calc 1 - u = Real.exp (Real.log (1 - u)) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (-u - u ^ 2 / 2) := Real.exp_le_exp.2 (by linarith)

/-- `e^{−2δ}(1 + h + δ/2) ≤ 1 + h` for `δ, h ≥ 0`: the log-slope `−2` beats a linear gain of slope `½`. -/
theorem exp_neg_two_mul_mul_le {δ h : ℝ} (hδ : 0 ≤ δ) (hh : 0 ≤ h) :
    Real.exp (-(2 * δ)) * (1 + h + δ / 2) ≤ 1 + h := by
  have e1 : 1 + δ / 2 ≤ Real.exp (δ / 2) := by linarith [Real.add_one_le_exp (δ / 2)]
  have e2 : Real.exp (-(2 * δ)) * Real.exp (δ / 2) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have e3 : 0 < Real.exp (-(2 * δ)) := Real.exp_pos _
  have h1 : 1 + h + δ / 2 ≤ (1 + h) * Real.exp (δ / 2) := by nlinarith
  calc Real.exp (-(2 * δ)) * (1 + h + δ / 2) ≤ Real.exp (-(2 * δ)) * ((1 + h) * Real.exp (δ / 2)) :=
        mul_le_mul_of_nonneg_left h1 e3.le
    _ = (1 + h) * (Real.exp (-(2 * δ)) * Real.exp (δ / 2)) := by ring
    _ ≤ (1 + h) * 1 := mul_le_mul_of_nonneg_left e2 (by linarith)
    _ = 1 + h := mul_one _

/-- `t ↦ e^{−t(1+te)u}` loses at most `u` per unit on `t ≥ 0` when `u ≥ 2e ≥ 0`: its slope
`−u(1 + 2te)e^{−t(1+te)u}` is `≥ −u`, as `e^{t(1+te)u} ≥ 1 + tu ≥ 1 + 2te`. -/
theorem exp_neg_quad_sub_le {e t t' u : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (htt : t ≤ t') (hu : 2 * e ≤ u) :
    Real.exp (-(t * (1 + t * e) * u)) - Real.exp (-(t' * (1 + t' * e) * u)) ≤ u * (t' - t) := by
  have hu0 : 0 ≤ u := by linarith
  have hd : ∀ x : ℝ, HasDerivAt (fun x => -Real.exp (-(x * (1 + x * e) * u)))
      (Real.exp (-(x * (1 + x * e) * u)) * ((1 + 2 * x * e) * u)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -(x * (1 + x * e) * u)) (-((1 + 2 * x * e) * u)) x := by
      have := (((hasDerivAt_id' x).mul (((hasDerivAt_id' x).mul_const e).const_add 1)).mul_const u).neg
      convert this using 1
      ring
    convert h1.exp.neg using 1
    ring
  have hslope : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      deriv (fun x => -Real.exp (-(x * (1 + x * e) * u))) x ≤ u := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(hd x).deriv]
    have hX : x * u ≤ x * (1 + x * e) * u := by
      nlinarith [mul_nonneg (mul_nonneg hx0.le hx0.le) (mul_nonneg he hu0)]
    have h1 : 1 + 2 * x * e ≤ Real.exp (x * (1 + x * e) * u) :=
      calc 1 + 2 * x * e ≤ x * u + 1 := by nlinarith [mul_nonneg hx0.le (sub_nonneg.2 hu)]
        _ ≤ Real.exp (x * u) := Real.add_one_le_exp _
        _ ≤ Real.exp (x * (1 + x * e) * u) := Real.exp_le_exp.2 hX
    have h2 : Real.exp (-(x * (1 + x * e) * u)) * (1 + 2 * x * e) ≤ 1 :=
      calc Real.exp (-(x * (1 + x * e) * u)) * (1 + 2 * x * e)
          ≤ Real.exp (-(x * (1 + x * e) * u)) * Real.exp (x * (1 + x * e) * u) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-(x * (1 + x * e) * u)) * ((1 + 2 * x * e) * u)
        = Real.exp (-(x * (1 + x * e) * u)) * (1 + 2 * x * e) * u := by ring
      _ ≤ 1 * u := mul_le_mul_of_nonneg_right h2 hu0
      _ = u := one_mul u
  have hmvt := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) hslope t ht t' (ht.trans htt) htt
  beta_reduce at hmvt
  linarith

end leanSphincs.Rom
