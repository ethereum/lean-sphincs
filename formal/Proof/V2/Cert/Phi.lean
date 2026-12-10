module

public import Proof.V2.Core.Obl
public import Proof.V2.Cert.Round

@[expose] public section

/-!
# The rounded `φ_ε` (PHASE2-v2 §3.1; PHASE2-v3 §2.7) and the `u`-slope of `Φ⁺`

The pieces of `phiUp`, `dphiUp` and `phi0Lo` (`Proof/V2/Cert/Defs.lean`) against `Φ⁺_ε` at `ε = 2^-120`
(`epsFx = 2^8` at scale `2^128`):
- `κ` is exact (`cast_kappaFx`); `mFx false` and `mFx true` bound `m` from below and above;
- `sminusDn ≤ S⁻`, `hDn ≤ h ≤ hUp`, through the generic rounded gains `fxR_gainDn_le` and `le_fxR_gainUp`;
- **the slope bound** `PhiPlusAt_le_slope` (PHASE2-v2 §3.1): on `[u₀, u₁] ⊆ [0, 1]`, `Φ⁺` rises by at most
  `max(−P′, −D′)(u₀)(1 + h(u₁)) − S⁻(u₁)h′(u₁)` per unit of `u` (`−P′`, `−D′` and `h′` decrease in `u`, `h` and `S⁻`
  increase and decrease), by the mean value theorem on each branch of the `min`.
-/

namespace leanSphincs.V2

open Cert

variable [Params]

/-! ## `ε`, `κ` and `m` -/

theorem fxR_epsFx : fxR epsFx = epsCert := by
  unfold fxR epsFx epsCert
  norm_num

theorem Fx_div_two : Fx / 2 = 2 ^ 127 := by
  unfold Fx
  norm_num

theorem fxR_Fx_div_two : fxR (Fx / 2) = 1 / 2 := by
  rw [Fx_div_two]
  unfold fxR
  norm_num

/-- `κ` is exact: `kappaFx c = 2^128 κ_ε(c)`. -/
theorem cast_kappaFx (c : ℕ) : ((kappaFx c : ℤ) : ℝ) = 2 ^ 128 * kappaAt epsCert (fxR c) := by
  have h2 : ((Fx : ℕ) : ℤ) / 2 = 2 ^ 127 := by
    unfold Fx
    norm_num
  unfold kappaFx kappaAt
  rw [h2]
  unfold Fx fxR epsFx epsCert
  push_cast
  rw [mul_sub, mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  · congr 1 <;> ring
  · norm_num

theorem kappaFx_nonpos_iff (c : ℕ) : kappaFx c ≤ 0 ↔ kappaAt epsCert (fxR c) ≤ 0 := by
  rw [← Int.cast_nonpos (R := ℝ), cast_kappaFx]
  have : (0 : ℝ) < 2 ^ 128 := by positivity
  constructor <;> intro h <;> nlinarith

theorem fxR_toNat_kappaFx (c : ℕ) (h : 0 < kappaAt epsCert (fxR c)) :
    fxR (kappaFx c).toNat = kappaAt epsCert (fxR c) := by
  have h0 : 0 ≤ kappaFx c := le_of_not_ge fun h' => not_le.2 h ((kappaFx_nonpos_iff c).1 h')
  have e : (((kappaFx c).toNat : ℕ) : ℝ) = ((kappaFx c : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg h0)
    simpa only [Int.cast_natCast] using this
  rw [show fxR (kappaFx c).toNat = (((kappaFx c).toNat : ℕ) : ℝ) / 2 ^ 128 from rfl, e, cast_kappaFx]
  field_simp

/-- `2 − c − ε > 0` where `κ > 0`, as a natural-number inequality at scale `2^128`. -/
theorem add_epsFx_lt (c : ℕ) (h : 0 < kappaAt epsCert (fxR c)) : c + epsFx < 2 * Fx := by
  rw [← fxR_lt_fxR, fxR_add, fxR_natMul, fxR_Fx, fxR_epsFx]
  have := kappaAt_le_two_sub epsCert (fxR c)
  push_cast
  linarith

theorem fxR_branch (c : ℕ) (h : 0 < kappaAt epsCert (fxR c)) :
    fxR (2 * Fx - c - epsFx) = 2 - fxR c - epsCert := by
  have := add_epsFx_lt c h
  rw [Nat.sub_sub, fxR_sub this.le, fxR_add, fxR_natMul, fxR_Fx, fxR_epsFx]
  push_cast
  ring

theorem mAt_eps_of_pos (c : ℕ) (h : 0 < kappaAt epsCert (fxR c)) :
    mAt epsCert (fxR c) (17 * fxR c) = min (1 / 1261)
      (min (if 0 < 17 * fxR c then (2 - fxR c - epsCert) / (17 * fxR c) else 1) (kappaAt epsCert (fxR c) / 35)) := by
  unfold mAt
  rw [ite_eq_right (not_le.2 h)]

theorem fxR_c_pos {c : ℕ} (hc : c ≠ 0) : 0 < 17 * fxR c := by
  have : 0 < fxR c := by
    unfold fxR
    have : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
    positivity
  linarith

/-- `mFx false` rounds `m` down. -/
theorem fxR_mFx_false_le (c : ℕ) : fxR (mFx false c) ≤ mAt epsCert (fxR c) (17 * fxR c) := by
  by_cases hk : kappaFx c ≤ 0
  · have : mFx false c = 0 := by
      unfold mFx
      simp [hk]
    rw [this, fxR_zero]
    exact mAt_nonneg _ _ _
  have hκ : 0 < kappaAt epsCert (fxR c) := not_le.1 fun h => hk ((kappaFx_nonpos_iff c).2 h)
  have hmf : mFx false c = min (Fx / 1261) (min (if c = 0 then Fx else divDn (2 * Fx - c - epsFx) (17 * c))
      ((kappaFx c).toNat / 35)) := by
    unfold mFx
    simp [hk]
  rw [mAt_eps_of_pos c hκ, hmf, fxR_min, fxR_min]
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · calc fxR (Fx / 1261) ≤ fxR Fx / ((1261 : ℕ) : ℝ) := fxR_div_le _ _
      _ = 1 / 1261 := by rw [fxR_Fx]; norm_num
  · by_cases hc : c = 0
    · subst hc
      simp [fxR_Fx, fxR_zero]
    · rw [ite_eq_right hc, ite_eq_left (fxR_c_pos hc)]
      calc fxR (divDn (2 * Fx - c - epsFx) (17 * c)) ≤ fxR (2 * Fx - c - epsFx) / fxR (17 * c) :=
            fxR_divDn_le _ (by omega)
        _ = (2 - fxR c - epsCert) / (17 * fxR c) := by rw [fxR_branch c hκ, fxR_natMul]; push_cast; ring
  · calc fxR ((kappaFx c).toNat / 35) ≤ fxR (kappaFx c).toNat / ((35 : ℕ) : ℝ) := fxR_div_le _ _
      _ = kappaAt epsCert (fxR c) / 35 := by rw [fxR_toNat_kappaFx c hκ]; norm_num

/-- `mFx true` rounds `m` up. -/
theorem le_fxR_mFx_true (c : ℕ) : mAt epsCert (fxR c) (17 * fxR c) ≤ fxR (mFx true c) := by
  by_cases hk : kappaFx c ≤ 0
  · rw [mAt_of_kappa_nonpos _ ((kappaFx_nonpos_iff c).1 hk)]
    exact fxR_nonneg _
  have hκ : 0 < kappaAt epsCert (fxR c) := not_le.1 fun h => hk ((kappaFx_nonpos_iff c).2 h)
  have hmf : mFx true c = min ((Fx + 1260) / 1261) (min (if c = 0 then Fx else divUp (2 * Fx - c - epsFx)
      (17 * c)) (((kappaFx c).toNat + 34) / 35)) := by
    unfold mFx
    simp [hk]
  rw [mAt_eps_of_pos c hκ, hmf, fxR_min, fxR_min]
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · calc (1 : ℝ) / 1261 = fxR Fx / ((1261 : ℕ) : ℝ) := by rw [fxR_Fx]; norm_num
      _ ≤ fxR ((Fx + 1260) / 1261) := by
        have h := le_fxR_ceilDiv Fx (k := 1261) (by norm_num)
        rwa [show Fx + 1261 - 1 = Fx + 1260 by omega] at h
  · by_cases hc : c = 0
    · subst hc
      simp [fxR_Fx, fxR_zero]
    · rw [ite_eq_right hc, ite_eq_left (fxR_c_pos hc)]
      calc (2 - fxR c - epsCert) / (17 * fxR c) = fxR (2 * Fx - c - epsFx) / fxR (17 * c) := by
            rw [fxR_branch c hκ, fxR_natMul]; push_cast; ring
        _ ≤ fxR (divUp (2 * Fx - c - epsFx) (17 * c)) := le_fxR_divUp _ (by omega)
  · calc kappaAt epsCert (fxR c) / 35 = fxR (kappaFx c).toNat / ((35 : ℕ) : ℝ) := by
          rw [fxR_toNat_kappaFx c hκ]; norm_num
      _ ≤ fxR (((kappaFx c).toNat + 34) / 35) := by
        have h := le_fxR_ceilDiv (kappaFx c).toNat (k := 35) (by norm_num)
        rwa [show (kappaFx c).toNat + 35 - 1 = (kappaFx c).toNat + 34 by omega] at h

/-! ## The rounded gains, `S⁻` and `h` -/

/-- The rounded-down gain `mulDn m (1 − expNegUp(divDn(mulDn κ u) m))` is at most `gain m₀ κ₀ u` for
`fxR m ≤ m₀` and `fxR κ ≤ κ₀`. -/
theorem fxR_gainDn_le {m k u : ℕ} {m₀ k₀ : ℝ} (hm : 0 < m) (hmm : fxR m ≤ m₀) (hk : fxR k ≤ k₀) :
    fxR (mulDn m (Fx - expNegUp (divDn (mulDn k u) m))) ≤ gain m₀ k₀ (fxR u) := by
  have hM : 0 < fxR m := by
    unfold fxR
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hX : fxR (divDn (mulDn k u) m) ≤ fxR k * fxR u / fxR m :=
    (fxR_divDn_le _ hm).trans (div_le_div_of_nonneg_right (fxR_mulDn_le k u) hM.le)
  have hE : Real.exp (-(fxR k / fxR m * fxR u)) ≤ fxR (expNegUp (divDn (mulDn k u) m)) :=
    (Real.exp_le_exp.2 (by rw [div_mul_eq_mul_div]; linarith)).trans (le_fxR_expNegUp _)
  have h1 : fxR (Fx - expNegUp (divDn (mulDn k u) m)) ≤ 1 - Real.exp (-(fxR k / fxR m * fxR u)) :=
    fxR_sub_le (by rw [fxR_Fx]; linarith) (sub_nonneg.2 (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg (div_nonneg (fxR_nonneg k) hM.le) (fxR_nonneg u)))))
  calc fxR (mulDn m (Fx - expNegUp (divDn (mulDn k u) m)))
      ≤ fxR m * fxR (Fx - expNegUp (divDn (mulDn k u) m)) := fxR_mulDn_le _ _
    _ ≤ gain (fxR m) (fxR k) (fxR u) := mul_le_mul_of_nonneg_left h1 hM.le
    _ ≤ gain m₀ (fxR k) (fxR u) := gain_mono_m hM hmm (fxR_nonneg k) (fxR_nonneg u)
    _ ≤ gain m₀ k₀ (fxR u) := gain_mono_k (hM.le.trans hmm) hk (fxR_nonneg u)

/-- The rounded-up gain `mulUp m (1 − expNegDn(divUp(mulUp κ u) m))` is at least `gain m₀ κ₀ u` for
`0 < m₀ ≤ fxR m` and `0 ≤ κ₀ ≤ fxR κ`. -/
theorem le_fxR_gainUp {m k u : ℕ} {m₀ k₀ : ℝ} (hm₀ : 0 < m₀) (hmm : m₀ ≤ fxR m) (hk₀ : 0 ≤ k₀)
    (hk : k₀ ≤ fxR k) :
    gain m₀ k₀ (fxR u) ≤ fxR (mulUp m (Fx - expNegDn (divUp (mulUp k u) m))) := by
  have hM : 0 < fxR m := hm₀.trans_le hmm
  have hX : fxR k * fxR u / fxR m ≤ fxR (divUp (mulUp k u) m) :=
    (div_le_div_of_nonneg_right (le_fxR_mulUp k u) hM.le).trans (le_fxR_divUp _ (pos_of_fxR_pos hM))
  have hE : fxR (expNegDn (divUp (mulUp k u) m)) ≤ Real.exp (-(fxR k / fxR m * fxR u)) :=
    (fxR_expNegDn_le _).trans (Real.exp_le_exp.2 (by rw [div_mul_eq_mul_div]; linarith))
  have h1 : 1 - Real.exp (-(fxR k / fxR m * fxR u)) ≤ fxR (Fx - expNegDn (divUp (mulUp k u) m)) := by
    have := sub_le_fxR_sub Fx (expNegDn (divUp (mulUp k u) m))
    rw [fxR_Fx] at this
    linarith
  calc gain m₀ k₀ (fxR u) ≤ gain (fxR m) k₀ (fxR u) := gain_mono_m hm₀ hmm hk₀ (fxR_nonneg u)
    _ ≤ gain (fxR m) (fxR k) (fxR u) := gain_mono_k hM.le hk (fxR_nonneg u)
    _ ≤ fxR m * fxR (Fx - expNegDn (divUp (mulUp k u) m)) := mul_le_mul_of_nonneg_left h1 hM.le
    _ ≤ fxR (mulUp m (Fx - expNegDn (divUp (mulUp k u) m))) := le_fxR_mulUp _ _

set_option exponentiation.threshold 400 in
/-- `c(1 + cε)u` rounded up. -/
theorem le_fxR_ccuUp (c u : ℕ) : fxR c * (1 + fxR c * epsCert) * fxR u ≤ fxR (ccuUp c u) := by
  refine le_trans (le_of_eq ?_) (le_fxR_ceilDiv (c * u * (2 ^ 248 + c)) (k := 2 ^ 376) (by positivity))
  unfold fxR epsCert
  push_cast
  field_simp
  ring

set_option exponentiation.threshold 400 in
/-- `c(1 + cε)u` rounded down. -/
theorem fxR_ccuDn_le (c u : ℕ) : fxR (ccuDn c u) ≤ fxR c * (1 + fxR c * epsCert) * fxR u := by
  refine le_trans (fxR_div_le (c * u * (2 ^ 248 + c)) (2 ^ 376)) (le_of_eq ?_)
  unfold fxR epsCert
  push_cast
  field_simp
  ring

/-- `sminusDn` rounds `S⁻ = min(P, D)` down. -/
theorem fxR_sminusDn_le (c u : ℕ) (hu : u ≤ Fx) :
    fxR (sminusDn c u) ≤ SminusAt epsCert (fxR c) (fxR u) := by
  have hu1 := fxR_le_one hu
  unfold sminusDn SminusAt PAt DAt
  rw [fxR_min]
  refine min_le_min ?_ ?_
  · have h1 : (1 + epsCert) * fxR u ≤ fxR (mulUp (Fx + epsFx) u) := by
      rw [← fxR_epsFx, ← fxR_Fx, ← fxR_add]
      exact le_fxR_mulUp _ _
    calc fxR (mulDn (Fx - u) (expNegDn (mulUp (Fx + epsFx) u)))
        ≤ fxR (Fx - u) * fxR (expNegDn (mulUp (Fx + epsFx) u)) := fxR_mulDn_le _ _
      _ ≤ (1 - fxR u) * Real.exp (-((1 + epsCert) * fxR u)) := by
        rw [fxR_sub hu, fxR_Fx]
        exact mul_le_mul_of_nonneg_left ((fxR_expNegDn_le _).trans (Real.exp_le_exp.2 (by linarith)))
          (by linarith)
  · exact (fxR_expNegDn_le _).trans (Real.exp_le_exp.2 (neg_le_neg (le_fxR_ccuUp c u)))

/-- `hDn` rounds `h` down. -/
theorem fxR_hDn_le (c u : ℕ) : fxR (hDn c u) ≤ hAt epsCert (fxR c) (17 * fxR c) (fxR u) := by
  unfold hDn
  dsimp only
  split_ifs with hm
  · rw [fxR_zero]
    exact hAt_nonneg _ _ _ (fxR_nonneg u)
  have hκ : 0 < kappaAt epsCert (fxR c) := by
    by_contra h
    apply hm
    unfold mFx
    simp [(kappaFx_nonpos_iff c).2 (not_lt.1 h)]
  rw [hAt_eq_gain]
  exact fxR_gainDn_le (Nat.pos_of_ne_zero hm) (fxR_mFx_false_le c) (fxR_toNat_kappaFx c hκ).le

/-- `hUp` rounds `h` up. -/
theorem le_fxR_hUp (c u : ℕ) : hAt epsCert (fxR c) (17 * fxR c) (fxR u) ≤ fxR (hUp c u) := by
  by_cases hκ : kappaAt epsCert (fxR c) ≤ 0
  · rw [hAt_of_kappa_nonpos _ _ hκ]
    exact fxR_nonneg _
  have hκ' := not_le.1 hκ
  have hle := le_fxR_mFx_true c
  have hmpos := mAt_pos (17 * fxR c) hκ'
  have hm0 : mFx true c ≠ 0 := fun h => by rw [h, fxR_zero] at hle; linarith
  unfold hUp
  dsimp only
  rw [ite_eq_right hm0, hAt_eq_gain]
  exact le_fxR_gainUp hmpos hle hκ'.le (fxR_toNat_kappaFx c hκ').ge

/-! ## The `u`-slope of `Φ⁺` (PHASE2-v2 §3.1) -/

/-- One branch of the `min`: if `0 ≤ −Q′ ≤ N`, `0 ≤ 1 + H ≤ 1 + H_m` and `Q·H′ ≥ G` on `(u₀, u)`, then
`1 − Q(1 + H)` rises by at most `N(1 + H_m) − G` per unit (the mean value theorem). -/
theorem one_sub_mul_sub_le {Q Q' H H' : ℝ → ℝ} {u0 u N Hm G : ℝ} (hQ : ∀ v, HasDerivAt Q (Q' v) v)
    (hH : ∀ v, HasDerivAt H (H' v) v) (h0 : u0 ≤ u)
    (hQ' : ∀ v ∈ Set.Ioo u0 u, 0 ≤ -Q' v ∧ -Q' v ≤ N) (hHv : ∀ v ∈ Set.Ioo u0 u, 0 ≤ 1 + H v ∧ H v ≤ Hm)
    (hG : ∀ v ∈ Set.Ioo u0 u, G ≤ Q v * H' v) :
    (1 - Q u * (1 + H u)) - (1 - Q u0 * (1 + H u0)) ≤ (N * (1 + Hm) - G) * (u - u0) := by
  have hd : ∀ v, HasDerivAt (fun v => 1 - Q v * (1 + H v)) (-(Q' v * (1 + H v) + Q v * H' v)) v := fun v =>
    ((hQ v).mul ((hH v).const_add 1)).const_sub 1
  refine (convex_Icc u0 u).image_sub_le_mul_sub_of_deriv_le
    (fun v _ => (hd v).continuousAt.continuousWithinAt)
    (fun v _ => (hd v).differentiableAt.differentiableWithinAt) (fun v hv => ?_) u0 (Set.left_mem_Icc.2 h0)
    u (Set.right_mem_Icc.2 h0) h0
  rw [interior_Icc] at hv
  rw [(hd v).deriv]
  obtain ⟨hq0, hqN⟩ := hQ' v hv
  obtain ⟨hh0, hhm⟩ := hHv v hv
  have := mul_le_mul hqN (by linarith : 1 + H v ≤ 1 + Hm) hh0 (hq0.trans hqN)
  linarith [hG v hv]

/-- **The slope bound** (PHASE2-v2 §3.1). For `0 ≤ u₀ ≤ u ≤ u₁ ≤ 1` and any `g ≤ S⁻(u₁)·h′(u₁)`, with
`h′(v) = m(κ/m)e^{−κv/m}` (`κe^{−κv/m}` if `m > 0`, else `0`) and `a = c(1 + ce)`:
`Φ⁺(u) ≤ Φ⁺(u₀) + (u − u₀)(max(−P′(u₀), −D′(u₀))(1 + h(u₁)) − g)`, where
`−P′(u₀) = (2 + e − (1+e)u₀)e^{−(1+e)u₀}` and `−D′(u₀) = a e^{−au₀}`. -/
theorem PhiPlusAt_le_slope {e c chat u0 u1 u g : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hu0 : 0 ≤ u0) (h0 : u0 ≤ u)
    (h1 : u ≤ u1) (hu1 : u1 ≤ 1)
    (hg : g ≤ SminusAt e c u1 * (mAt e c chat * (kappaAt e c / mAt e c chat) *
      Real.exp (-(kappaAt e c / mAt e c chat * u1)))) :
    PhiPlusAt e c chat u ≤ PhiPlusAt e c chat u0 + (u - u0) *
      (max ((2 + e - (1 + e) * u0) * Real.exp (-((1 + e) * u0)))
        (c * (1 + c * e) * Real.exp (-(c * (1 + c * e) * u0))) * (1 + hAt e c chat u1) - g) := by
  set m := mAt e c chat with hm
  set k := kappaAt e c with hk
  set a := c * (1 + c * e) with ha
  have ha0 : 0 ≤ a := mul_nonneg hc (by positivity)
  have hm0 : 0 ≤ m := mAt_nonneg e c chat
  have hr : 0 ≤ k / m := by
    by_cases hk0 : k ≤ 0
    · rw [hm, mAt_of_kappa_nonpos chat hk0, div_zero]
    · exact div_nonneg (not_le.1 hk0).le hm0
  -- the gain and its derivative
  have hHd : ∀ v, HasDerivAt (fun v => hAt e c chat v) (m * (k / m) * Real.exp (-(k / m * v))) v := by
    intro v
    exact ((((hasDerivAt_id' v).const_mul (k / m)).neg.exp.const_sub 1).const_mul m).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hHmono : ∀ v, v ≤ u1 → hAt e c chat v ≤ hAt e c chat u1 := fun v hv =>
    mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left hv hr))) 1) hm0
  have hH'mono : ∀ v, v ≤ u1 → m * (k / m) * Real.exp (-(k / m * u1)) ≤ m * (k / m) * Real.exp (-(k / m * v)) :=
    fun v hv => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hv hr)))
      (mul_nonneg hm0 hr)
  have hH'0 : 0 ≤ m * (k / m) * Real.exp (-(k / m * u1)) := mul_nonneg (mul_nonneg hm0 hr) (Real.exp_pos _).le
  have hS0 := SminusAt_nonneg e c hu1
  have hHv : ∀ v ∈ Set.Ioo u0 u, 0 ≤ 1 + hAt e c chat v ∧ hAt e c chat v ≤ hAt e c chat u1 := fun v hv =>
    ⟨by linarith [hAt_nonneg e c chat (hu0.trans hv.1.le)], hHmono v (hv.2.le.trans h1)⟩
  have hH1 : 0 ≤ 1 + hAt e c chat u1 := by linarith [hAt_nonneg e c chat (hu0.trans (h0.trans h1))]
  -- `P` and `D` with their derivatives
  have hPd : ∀ v, HasDerivAt (fun v => PAt e v) (-((2 + e - (1 + e) * v) * Real.exp (-((1 + e) * v)))) v := by
    intro v
    exact (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v)).mul
      ((hasDerivAt_id' v).const_mul (1 + e)).neg.exp).congr_deriv
        (by simp only [Pi.neg_apply, Pi.sub_apply]; ring)
  have hDd : ∀ v, HasDerivAt (fun v => DAt e c v) (-(a * Real.exp (-(a * v)))) v := by
    intro v
    exact (((hasDerivAt_id' v).const_mul a).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hu01 : u0 ≤ 1 := h0.trans (h1.trans hu1)
  have hNP : 0 ≤ (2 + e - (1 + e) * u0) * Real.exp (-((1 + e) * u0)) :=
    mul_nonneg (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + e) (sub_nonneg.2 hu01)])
      (Real.exp_pos _).le
  have hNPmono : ∀ v ∈ Set.Ioo u0 u, 0 ≤ (2 + e - (1 + e) * v) * Real.exp (-((1 + e) * v)) ∧
      (2 + e - (1 + e) * v) * Real.exp (-((1 + e) * v)) ≤
        (2 + e - (1 + e) * u0) * Real.exp (-((1 + e) * u0)) := fun v hv => by
    have hv1 : v ≤ 1 := hv.2.le.trans (h1.trans hu1)
    have hev : (1 + e) * u0 ≤ (1 + e) * v := mul_le_mul_of_nonneg_left hv.1.le (by linarith)
    refine ⟨mul_nonneg (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + e) (sub_nonneg.2 hv1)])
      (Real.exp_pos _).le, mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + e) (sub_nonneg.2 hu01)])⟩
  have hNDmono : ∀ v ∈ Set.Ioo u0 u, 0 ≤ a * Real.exp (-(a * v)) ∧
      a * Real.exp (-(a * v)) ≤ a * Real.exp (-(a * u0)) := fun v hv =>
    ⟨mul_nonneg ha0 (Real.exp_pos _).le, mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hv.1.le ha0))) ha0⟩
  -- `Q(v) h′(v) ≥ S⁻(u₁) h′(u₁) ≥ g` for `Q ∈ {P, D}`
  have hG : ∀ Q : ℝ → ℝ, (∀ v, v ≤ u1 → SminusAt e c u1 ≤ Q v) →
      ∀ v ∈ Set.Ioo u0 u, g ≤ Q v * (m * (k / m) * Real.exp (-(k / m * v))) := fun Q hQ v hv =>
    hg.trans (mul_le_mul (hQ v (hv.2.le.trans h1)) (hH'mono v (hv.2.le.trans h1)) hH'0
      (hS0.trans (hQ v (hv.2.le.trans h1))))
  have hPge : ∀ v, v ≤ u1 → SminusAt e c u1 ≤ PAt e v := fun v hv =>
    (min_le_left _ _).trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left hv (by linarith)))) (Real.exp_pos _).le (by linarith))
  have hDge : ∀ v, v ≤ u1 → SminusAt e c u1 ≤ DAt e c v := fun v hv =>
    (min_le_right _ _).trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hv ha0)))
  have hmaxP := le_max_left ((2 + e - (1 + e) * u0) * Real.exp (-((1 + e) * u0))) (a * Real.exp (-(a * u0)))
  have hmaxD := le_max_right ((2 + e - (1 + e) * u0) * Real.exp (-((1 + e) * u0))) (a * Real.exp (-(a * u0)))
  have hdu : 0 ≤ u - u0 := sub_nonneg.2 h0
  unfold PhiPlusAt SminusAt
  rcases le_total (PAt e u) (DAt e c u) with hPD | hPD
  · rw [min_eq_left hPD]
    have hb := one_sub_mul_sub_le hPd hHd h0 (fun v hv => by simp only [neg_neg]; exact hNPmono v hv) hHv
      (hG _ hPge)
    beta_reduce at hb
    have h2 := mul_le_mul_of_nonneg_right (min_le_left (PAt e u0) (DAt e c u0))
      (by linarith [hAt_nonneg e c chat hu0] : 0 ≤ 1 + hAt e c chat u0)
    have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_right hmaxP hH1) g) hdu
    linarith
  · rw [min_eq_right hPD]
    have hb := one_sub_mul_sub_le hDd hHd h0 (fun v hv => by simp only [neg_neg]; exact hNDmono v hv) hHv
      (hG _ hDge)
    beta_reduce at hb
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (PAt e u0) (DAt e c u0))
      (by linarith [hAt_nonneg e c chat hu0] : 0 ≤ 1 + hAt e c chat u0)
    have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_right hmaxD hH1) g) hdu
    linarith

/-! ## The pieces of `dphiUp` -/

/-- `−P′(u₀) = (2 + ε − (1+ε)u₀)e^{−(1+ε)u₀}`, rounded up. -/
theorem le_fxR_negP (u0 : ℕ) (hu0 : u0 ≤ Fx) :
    (2 + epsCert - (1 + epsCert) * fxR u0) * Real.exp (-((1 + epsCert) * fxR u0)) ≤
      fxR (mulUp (2 * Fx + epsFx - mulDn (Fx + epsFx) u0) (expNegUp (mulDn (Fx + epsFx) u0))) := by
  have hε : 0 ≤ epsCert := by unfold epsCert; positivity
  have hU := fxR_le_one hu0
  have hm : fxR (mulDn (Fx + epsFx) u0) ≤ (1 + epsCert) * fxR u0 := by
    have := fxR_mulDn_le (Fx + epsFx) u0
    rwa [fxR_add, fxR_Fx, fxR_epsFx] at this
  have h1 : 2 + epsCert - (1 + epsCert) * fxR u0 ≤ fxR (2 * Fx + epsFx - mulDn (Fx + epsFx) u0) := by
    have := sub_le_fxR_sub (2 * Fx + epsFx) (mulDn (Fx + epsFx) u0)
    rw [fxR_add, fxR_natMul, fxR_Fx, fxR_epsFx] at this
    push_cast at this
    linarith
  have h2 : Real.exp (-((1 + epsCert) * fxR u0)) ≤ fxR (expNegUp (mulDn (Fx + epsFx) u0)) :=
    (Real.exp_le_exp.2 (by linarith)).trans (le_fxR_expNegUp _)
  have h0 : 0 ≤ 2 + epsCert - (1 + epsCert) * fxR u0 := by
    have := mul_le_mul_of_nonneg_left hU (by linarith : (0 : ℝ) ≤ 1 + epsCert)
    linarith
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le (h0.trans h1)).trans (le_fxR_mulUp _ _)

/-- `−D′(u₀) = c(1 + cε)e^{−c(1+cε)u₀}`, rounded up. -/
theorem le_fxR_negD (c u0 : ℕ) :
    fxR c * (1 + fxR c * epsCert) * Real.exp (-(fxR c * (1 + fxR c * epsCert) * fxR u0)) ≤
      fxR (mulUp ((c * (2 ^ 248 + c) + 2 ^ 248 - 1) / 2 ^ 248) (expNegUp (ccuDn c u0))) := by
  have ha : fxR c * (1 + fxR c * epsCert) ≤ fxR ((c * (2 ^ 248 + c) + 2 ^ 248 - 1) / 2 ^ 248) := by
    refine le_trans (le_of_eq ?_) (le_fxR_ceilDiv (c * (2 ^ 248 + c)) (k := 2 ^ 248) (by positivity))
    unfold fxR epsCert
    push_cast
    ring
  have h2 : Real.exp (-(fxR c * (1 + fxR c * epsCert) * fxR u0)) ≤ fxR (expNegUp (ccuDn c u0)) :=
    (Real.exp_le_exp.2 (neg_le_neg (fxR_ccuDn_le c u0))).trans (le_fxR_expNegUp _)
  have h0 : 0 ≤ fxR c * (1 + fxR c * epsCert) := by
    have := fxR_nonneg c
    unfold epsCert
    positivity
  exact (mul_le_mul ha h2 (Real.exp_pos _).le (h0.trans ha)).trans (le_fxR_mulUp _ _)

/-- The subtracted term of `dphiUp`, rounded down, is at most `S⁻(u₁)·h′(u₁)` with `h′(v) = m(κ/m)e^{−κv/m}`. -/
theorem fxR_gainTerm_le (c u1 : ℕ) (hu1 : u1 ≤ Fx) :
    fxR (if mFx false c = 0 then 0 else mulDn (mulDn (sminusDn c u1) (kappaFx c).toNat)
      (expNegDn (divUp (mulUp (kappaFx c).toNat u1) (mFx false c)))) ≤
    SminusAt epsCert (fxR c) (fxR u1) * (mAt epsCert (fxR c) (17 * fxR c) *
      (kappaAt epsCert (fxR c) / mAt epsCert (fxR c) (17 * fxR c)) *
      Real.exp (-(kappaAt epsCert (fxR c) / mAt epsCert (fxR c) (17 * fxR c) * fxR u1))) := by
  have hS0 := SminusAt_nonneg epsCert (fxR c) (fxR_le_one hu1)
  split_ifs with hm
  · rw [fxR_zero]
    by_cases hk : kappaAt epsCert (fxR c) ≤ 0
    · rw [mAt_of_kappa_nonpos _ hk]
      simp
    · exact mul_nonneg hS0 (mul_nonneg (mul_nonneg (mAt_nonneg _ _ _)
        (div_nonneg (not_le.1 hk).le (mAt_nonneg _ _ _))) (Real.exp_pos _).le)
  have hκ : 0 < kappaAt epsCert (fxR c) := by
    by_contra h
    apply hm
    unfold mFx
    simp [(kappaFx_nonpos_iff c).2 (not_lt.1 h)]
  have hMpos : 0 < mAt epsCert (fxR c) (17 * fxR c) := mAt_pos _ hκ
  have hMdn := fxR_mFx_false_le c
  have hMdn0 : 0 < fxR (mFx false c) := by
    unfold fxR
    have : (0 : ℝ) < mFx false c := by exact_mod_cast Nat.pos_of_ne_zero hm
    positivity
  have hK := fxR_toNat_kappaFx c hκ
  have hMK : mAt epsCert (fxR c) (17 * fxR c) * (kappaAt epsCert (fxR c) / mAt epsCert (fxR c) (17 * fxR c)) =
      kappaAt epsCert (fxR c) := by
    field_simp
  rw [hMK]
  have hKU : 0 ≤ kappaAt epsCert (fxR c) * fxR u1 := mul_nonneg hκ.le (fxR_nonneg _)
  have hX : kappaAt epsCert (fxR c) * fxR u1 / mAt epsCert (fxR c) (17 * fxR c) ≤
      fxR (divUp (mulUp (kappaFx c).toNat u1) (mFx false c)) :=
    calc kappaAt epsCert (fxR c) * fxR u1 / mAt epsCert (fxR c) (17 * fxR c)
        ≤ kappaAt epsCert (fxR c) * fxR u1 / fxR (mFx false c) := div_le_div_of_nonneg_left hKU hMdn0 hMdn
      _ = fxR (kappaFx c).toNat * fxR u1 / fxR (mFx false c) := by rw [hK]
      _ ≤ fxR (mulUp (kappaFx c).toNat u1) / fxR (mFx false c) :=
          div_le_div_of_nonneg_right (le_fxR_mulUp _ _) hMdn0.le
      _ ≤ fxR (divUp (mulUp (kappaFx c).toNat u1) (mFx false c)) :=
          le_fxR_divUp _ (Nat.pos_of_ne_zero hm)
  have hE : fxR (expNegDn (divUp (mulUp (kappaFx c).toNat u1) (mFx false c))) ≤
      Real.exp (-(kappaAt epsCert (fxR c) / mAt epsCert (fxR c) (17 * fxR c) * fxR u1)) :=
    (fxR_expNegDn_le _).trans (Real.exp_le_exp.2 (by rw [div_mul_eq_mul_div]; linarith))
  have hSK : fxR (mulDn (sminusDn c u1) (kappaFx c).toNat) ≤
      SminusAt epsCert (fxR c) (fxR u1) * kappaAt epsCert (fxR c) :=
    (fxR_mulDn_le _ _).trans (by rw [hK]; exact mul_le_mul_of_nonneg_right (fxR_sminusDn_le c u1 hu1) hκ.le)
  calc fxR (mulDn (mulDn (sminusDn c u1) (kappaFx c).toNat)
        (expNegDn (divUp (mulUp (kappaFx c).toNat u1) (mFx false c))))
      ≤ fxR (mulDn (sminusDn c u1) (kappaFx c).toNat) *
          fxR (expNegDn (divUp (mulUp (kappaFx c).toNat u1) (mFx false c))) := fxR_mulDn_le _ _
    _ ≤ SminusAt epsCert (fxR c) (fxR u1) * kappaAt epsCert (fxR c) *
          Real.exp (-(kappaAt epsCert (fxR c) / mAt epsCert (fxR c) (17 * fxR c) * fxR u1)) :=
        mul_le_mul hSK hE (fxR_nonneg _) (mul_nonneg hS0 hκ.le)
    _ = _ := by ring

/-- A cell top `t` at scale `2^G` read at scale `2^128`. -/
theorem fxR_mul_pow {G : ℕ} (hG : G ≤ 128) (t : ℕ) : fxR (t * 2 ^ (128 - G)) = (t : ℝ) / 2 ^ G := by
  have e : (2 : ℝ) ^ 128 = 2 ^ (128 - G) * 2 ^ G := by rw [← pow_add, Nat.sub_add_cancel hG]
  unfold fxR
  rw [e]
  push_cast
  field_simp

end leanSphincs.V2
