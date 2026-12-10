module

public import Proof.V2.Core.Risk
public import Proof.V2.Lib.Gain

@[expose] public section

/-!
# The closing functions and the numeric obligation (PHASE1B-v2 §8.2–§8.3; PHASE2-v2 §2.1, §3.2–§3.3)

With a `ν` slot `e` (exact `ν` in the obligation, `ε = 2^-120` in the certificate, PHASE2-v2 §2.1):
- `P(u) = (1 − u) e^{−(1+e)u}`, `D(c, u) = e^{−c(1+ce)u}`, `S⁻ = min(P, D)`;
- `κ = min(2 − c, ½) − e`, `m = min(1/1261, (2 − c − e)/ĉ, κ/35)` (`0` if `κ ≤ 0`), `h = m(1 − e^{−κu/m})`;
- `Φ⁺(c, ĉ, u) = 1 − S⁻(c, u)(1 + h(c, ĉ, u))`.

At `e = ν` these are the parameters of `Proof/V2/Core/Params.lean` (`mAt_nu`). The obligation (OBL) is
`E_{V∼Λ^{N+64}}[Φ⁺(c(V), ĉ(V), u)] ≤ 2u(1 − 2^-110)` for `u ∈ [812ν, ½)`, with `c = C/ν`, `ĉ = Ĉ/ν` the flag-free
functionals at the initial state completed by `N + 64` uniform views (PHASE1B-v2 §8.3).
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

/-! ## The functions (PHASE1B-v2 §8.2) -/

/-- `κ` with the `ν` slot `e`. -/
noncomputable def kappaAt (e c : ℝ) : ℝ := min (2 - c) (1 / 2) - e

/-- `m` with the `ν` slot `e` (the `ĉ = 0` branch read as absent, as in `mBranch`). -/
noncomputable def mAt (e c chat : ℝ) : ℝ :=
  if kappaAt e c ≤ 0 then 0
  else min (1 / 1261) (min (if 0 < chat then (2 - c - e) / chat else 1) (kappaAt e c / 35))

/-- `P(u) = (1 − u) e^{−(1+e)u}`. -/
noncomputable def PAt (e u : ℝ) : ℝ := (1 - u) * Real.exp (-((1 + e) * u))

/-- `D(c, u) = e^{−c(1+ce)u}`. -/
noncomputable def DAt (e c u : ℝ) : ℝ := Real.exp (-(c * (1 + c * e) * u))

/-- `S⁻(c, u) = min(P(u), D(c, u))`. -/
noncomputable def SminusAt (e c u : ℝ) : ℝ := min (PAt e u) (DAt e c u)

/-- `h(c, ĉ, u) = m(1 − e^{−κu/m})`; it is `0` when `m = 0` (`κ/0 = 0` in Lean). -/
noncomputable def hAt (e c chat u : ℝ) : ℝ :=
  mAt e c chat * (1 - Real.exp (-(kappaAt e c / mAt e c chat * u)))

/-- `Φ⁺(c, ĉ, u) = 1 − S⁻(c, u)(1 + h(c, ĉ, u))`. -/
noncomputable def PhiPlusAt (e c chat u : ℝ) : ℝ := 1 - SminusAt e c u * (1 + hAt e c chat u)

/-- `Φ⁺` at exact `ν`. -/
noncomputable def PhiPlus (c chat u : ℝ) : ℝ := PhiPlusAt nu c chat u

/-- The certificate's `ν` slot `ε = 2^-120` (PHASE2-v2 §2.1). -/
noncomputable def epsCert : ℝ := (1 / 2) ^ 120

/-- `φ_ν(c, u) = Φ⁺_ν(c, 17c, u)` (PHASE2-v2 §2.1; `17 = forsTrees + 1`). -/
noncomputable def phiNu (c u : ℝ) : ℝ := PhiPlus c (17 * c) u

/-- `φ_ε(c, u) = Φ⁺_ε(c, 17c, u)`. -/
noncomputable def phiEps (c u : ℝ) : ℝ := PhiPlusAt epsCert c (17 * c) u

theorem mAt_nu (c chat : ℝ) : mAt nu c chat = mPar c chat := rfl

/-- `ν = 2^-144`. -/
theorem nu_eq : nu = (1 / 2) ^ 144 := by
  unfold nu Security.HiddenDebt.spaceReal
  rw [digestBits_eq]
  norm_num

/-- `ν ≤ ε = 2^-120`. -/
theorem nu_le_epsCert : nu ≤ epsCert := by
  rw [nu_eq]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)

/-! ## The pieces of `Φ⁺`: `κ`, `m`, `h`, `P`, `D`, `S⁻` -/

theorem kappaAt_le_two_sub (e c : ℝ) : kappaAt e c ≤ 2 - c - e := by
  unfold kappaAt
  linarith [min_le_left (2 - c) (1 / 2 : ℝ)]

theorem kappaAt_le_half (e c : ℝ) (he : 0 ≤ e) : kappaAt e c ≤ 1 / 2 := by
  unfold kappaAt
  linarith [min_le_right (2 - c) (1 / 2 : ℝ)]

/-- `κ` is nonincreasing in the `ν` slot and in `c`. -/
theorem kappaAt_anti {e e' c c' : ℝ} (hee : e ≤ e') (hcc : c ≤ c') : kappaAt e' c' ≤ kappaAt e c := by
  unfold kappaAt
  linarith [min_le_min_right (1 / 2 : ℝ) (by linarith : 2 - c' ≤ 2 - c)]

/-- `c ↦ κ` is `1`-Lipschitz. -/
theorem kappaAt_sub_le {e c c' : ℝ} (hcc : c ≤ c') : kappaAt e c - kappaAt e c' ≤ c' - c := by
  unfold kappaAt
  rcases le_total (2 - c') (1 / 2 : ℝ) with h | h
  · rw [min_eq_left h]
    linarith [min_le_left (2 - c) (1 / 2 : ℝ)]
  · rw [min_eq_right h]
    linarith [min_le_right (2 - c) (1 / 2 : ℝ)]

theorem kappaAt_nonpos_of_two_le {e c : ℝ} (he : 0 ≤ e) (hc : 2 ≤ c) : kappaAt e c ≤ 0 := by
  unfold kappaAt
  linarith [min_le_left (2 - c) (1 / 2 : ℝ)]

theorem mAt_of_kappa_nonpos {e c : ℝ} (chat : ℝ) (h : kappaAt e c ≤ 0) : mAt e c chat = 0 := by
  unfold mAt
  rw [ite_eq_left h]

theorem mAt_pos {e c : ℝ} (chat : ℝ) (h : 0 < kappaAt e c) : 0 < mAt e c chat := by
  unfold mAt
  rw [ite_eq_right (not_le.2 h)]
  have hb : (0 : ℝ) < if 0 < chat then (2 - c - e) / chat else 1 := by
    split_ifs with hc
    · exact div_pos (h.trans_le (kappaAt_le_two_sub e c)) hc
    · exact one_pos
  exact lt_min (by norm_num) (lt_min hb (by linarith))

theorem mAt_nonneg (e c chat : ℝ) : 0 ≤ mAt e c chat := by
  by_cases h : kappaAt e c ≤ 0
  · rw [mAt_of_kappa_nonpos chat h]
  · exact (mAt_pos chat (not_le.1 h)).le

/-- `m` decreases when `κ` and the branch's numerator `2 − c − e` decrease and `ĉ` increases. -/
theorem mAt_anti {e e' c c' chat chat' : ℝ} (hk : kappaAt e' c' ≤ kappaAt e c)
    (hnum : 2 - c' - e' ≤ 2 - c - e) (hchat : 0 ≤ chat) (hch : chat ≤ chat') :
    mAt e' c' chat' ≤ mAt e c chat := by
  by_cases h' : kappaAt e' c' ≤ 0
  · rw [mAt_of_kappa_nonpos chat' h']
    exact mAt_nonneg e c chat
  have hκ' : 0 < kappaAt e' c' := not_le.1 h'
  have h : ¬kappaAt e c ≤ 0 := fun h => h' (hk.trans h)
  have hnum' : 0 < 2 - c' - e' := hκ'.trans_le (kappaAt_le_two_sub e' c')
  unfold mAt
  rw [ite_eq_right h', ite_eq_right h]
  refine le_min (min_le_left _ _) (le_min ?_ (((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)))
  rcases hchat.eq_or_lt with h0 | h0
  · rw [← h0, ite_eq_right (lt_irrefl 0)]
    exact (min_le_left _ _).trans (by norm_num)
  · rw [ite_eq_left h0, ite_eq_left (h0.trans_le hch)]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (div_le_div₀ (by linarith) hnum h0 hch))

/-- At `ĉ = 17c` with `0 ≤ c ≤ 2`, the branch `(2 − c − e)/ĉ` of `m` never binds (`17c < 35` and
`κ ≤ 2 − c − e`): `m = min(1/1261, κ/35)` (PHASE2-v2 §2.1). -/
theorem mAt_seventeen {e c : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hc2 : c ≤ 2) (hk : 0 < kappaAt e c) :
    mAt e c (17 * c) = min (1 / 1261) (kappaAt e c / 35) := by
  unfold mAt
  rw [ite_eq_right (not_le.2 hk)]
  congr 1
  refine min_eq_right ?_
  rcases hc.eq_or_lt with rfl | hc0
  · rw [ite_eq_right (by norm_num)]
    linarith [kappaAt_le_half e 0 he]
  · rw [ite_eq_left (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hc2 hk.le, kappaAt_le_two_sub e c]

theorem hAt_eq_gain (e c chat u : ℝ) : hAt e c chat u = gain (mAt e c chat) (kappaAt e c) u := rfl

theorem hAt_of_kappa_nonpos {e c : ℝ} (chat u : ℝ) (h : kappaAt e c ≤ 0) : hAt e c chat u = 0 := by
  rw [hAt_eq_gain, mAt_of_kappa_nonpos chat h, gain_zero_left]

theorem hAt_nonneg (e c chat : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ hAt e c chat u := by
  by_cases h : kappaAt e c ≤ 0
  · rw [hAt_of_kappa_nonpos chat u h]
  · exact gain_nonneg (mAt_nonneg e c chat) (not_le.1 h).le hu

/-- `h ≤ κu ≤ u/2`. -/
theorem hAt_le_half (e c chat : ℝ) {u : ℝ} (he : 0 ≤ e) (hu : 0 ≤ u) : hAt e c chat u ≤ u / 2 := by
  by_cases h : kappaAt e c ≤ 0
  · rw [hAt_of_kappa_nonpos chat u h]
    linarith
  · calc hAt e c chat u ≤ kappaAt e c * u := gain_le (mAt_nonneg e c chat) (not_le.1 h).le hu
      _ ≤ 1 / 2 * u := mul_le_mul_of_nonneg_right (kappaAt_le_half e c he) hu
      _ = u / 2 := by ring

/-- `h` decreases with `κ` and `m`. -/
theorem hAt_le_hAt {e e' c c' chat chat' u : ℝ} (hu : 0 ≤ u) (hk : kappaAt e' c' ≤ kappaAt e c)
    (hm : mAt e' c' chat' ≤ mAt e c chat) : hAt e' c' chat' u ≤ hAt e c chat u := by
  by_cases h' : kappaAt e' c' ≤ 0
  · rw [hAt_of_kappa_nonpos chat' u h']
    exact hAt_nonneg e c chat hu
  have hκ' : 0 < kappaAt e' c' := not_le.1 h'
  rw [hAt_eq_gain, hAt_eq_gain]
  exact (gain_mono_m (mAt_pos chat' hκ') hm hκ'.le hu).trans (gain_mono_k (mAt_nonneg e c chat) hk hu)

theorem PAt_nonneg (e : ℝ) {u : ℝ} (hu1 : u ≤ 1) : 0 ≤ PAt e u :=
  mul_nonneg (by linarith) (Real.exp_pos _).le

theorem PAt_le_one_sub {e u : ℝ} (he : 0 ≤ e) (hu : 0 ≤ u) (hu1 : u ≤ 1) : PAt e u ≤ 1 - u :=
  mul_le_of_le_one_right (by linarith)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) hu)))

/-- `P` is nonincreasing in the `ν` slot. -/
theorem PAt_anti {e e' u : ℝ} (hee : e ≤ e') (hu : 0 ≤ u) (hu1 : u ≤ 1) : PAt e' u ≤ PAt e u :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hu))) (by linarith)

/-- `D` is nonincreasing in the `ν` slot and in `c`. -/
theorem DAt_anti {e e' c c' u : ℝ} (he : 0 ≤ e) (hee : e ≤ e') (hc : 0 ≤ c) (hcc : c ≤ c') (hu : 0 ≤ u) :
    DAt e' c' u ≤ DAt e c u := by
  have h1 : 1 + c * e ≤ 1 + c' * e' := by nlinarith [mul_le_mul hcc hee he (hc.trans hcc)]
  have h2 : c * (1 + c * e) ≤ c' * (1 + c' * e') := mul_le_mul hcc h1 (by positivity) (hc.trans hcc)
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h2 hu))

theorem SminusAt_nonneg (e c : ℝ) {u : ℝ} (hu1 : u ≤ 1) : 0 ≤ SminusAt e c u :=
  le_min (PAt_nonneg e hu1) (Real.exp_pos _).le

/-- `P ≤ D` for `c ≤ 2` and `u ≥ 6e`: `P ≤ e^{−(2+e)u − u²/2}` (as `1 − u ≤ e^{−u−u²/2}`) and `D ≥ e^{−(2+4e)u}`,
and `(2 + 4e)u ≤ (2 + e)u + u²/2` iff `u ≥ 6e`. -/
theorem PAt_le_DAt {e c u : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hc2 : c ≤ 2) (hu : 6 * e ≤ u) (hu1 : u < 1) :
    PAt e u ≤ DAt e c u := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : c * (1 + c * e) ≤ 2 + 4 * e := by
    nlinarith [mul_nonneg (mul_nonneg he (sub_nonneg.2 hc2)) (by linarith : (0 : ℝ) ≤ 2 + c)]
  have h2 : c * (1 + c * e) * u ≤ (2 + e) * u + u ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hu0, mul_nonneg hu0 (sub_nonneg.2 hu)]
  unfold PAt DAt
  calc (1 - u) * Real.exp (-((1 + e) * u)) ≤ Real.exp (-u - u ^ 2 / 2) * Real.exp (-((1 + e) * u)) :=
        mul_le_mul_of_nonneg_right (one_sub_le_exp_neg_sub_sq hu0 hu1) (Real.exp_pos _).le
    _ = Real.exp (-((2 + e) * u + u ^ 2 / 2)) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (-(c * (1 + c * e) * u)) := Real.exp_le_exp.2 (by linarith)

/-- `S⁻ = P` for `c ≤ 2` and `u ≥ 6e`. -/
theorem SminusAt_eq_PAt {e c u : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hc2 : c ≤ 2) (hu : 6 * e ≤ u) (hu1 : u < 1) :
    SminusAt e c u = PAt e u :=
  min_eq_left (PAt_le_DAt he hc hc2 hu hu1)

/-- `Φ⁺ = 1 − S⁻` where `κ ≤ 0` (`m = 0`, so `h = 0`). -/
theorem PhiPlusAt_of_kappa_nonpos {e c : ℝ} (chat u : ℝ) (h : kappaAt e c ≤ 0) :
    PhiPlusAt e c chat u = 1 - SminusAt e c u := by
  unfold PhiPlusAt
  rw [hAt_of_kappa_nonpos chat u h]
  ring

/-- `Φ⁺` grows when `S⁻ ≥ 0` and `h ≥ 0` both shrink. -/
theorem PhiPlusAt_le_PhiPlusAt {e e' c c' chat chat' u : ℝ} (hS : SminusAt e' c' u ≤ SminusAt e c u)
    (hS0 : 0 ≤ SminusAt e' c' u) (hh : hAt e' c' chat' u ≤ hAt e c chat u) (hh0 : 0 ≤ hAt e' c' chat' u) :
    PhiPlusAt e c chat u ≤ PhiPlusAt e' c' chat' u := by
  unfold PhiPlusAt
  have := mul_le_mul hS (by linarith : 1 + hAt e' c' chat' u ≤ 1 + hAt e c chat u) (by linarith)
    (hS0.trans hS)
  linarith

/-! ## Facts (PHASE1B-v2 §8.2; PHASE2-v2 §2.1, §3.2, §3.3) -/

/-- `Φ⁺ ∈ [0, 1]` for `u ∈ [0, 1]` (PHASE2-v2 §2.1: `h ≤ κu ≤ u/2`). -/
theorem PhiPlusAt_mem (e c chat u : ℝ) (he : 0 ≤ e) (_hc : 0 ≤ c) (_hchat : 0 ≤ chat) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ PhiPlusAt e c chat u ∧ PhiPlusAt e c chat u ≤ 1 := by
  have hS0 := SminusAt_nonneg e c hu1
  have hS : SminusAt e c u ≤ 1 - u := (min_le_left _ _).trans (PAt_le_one_sub he hu hu1)
  have hh0 := hAt_nonneg e c chat hu
  have hh := hAt_le_half e c chat he hu
  have hprod := mul_le_mul hS (by linarith : 1 + hAt e c chat u ≤ 1 + u) (by linarith) (by linarith : 0 ≤ 1 - u)
  unfold PhiPlusAt
  constructor
  · nlinarith
  · nlinarith [mul_nonneg hS0 (by linarith : 0 ≤ 1 + hAt e c chat u)]

/-- **(F1)**: `Φ⁺` is nondecreasing in `c` and in `ĉ`. -/
theorem PhiPlusAt_mono (e c c' chat chat' u : ℝ) (he : 0 ≤ e) (hc : 0 ≤ c) (hcc : c ≤ c') (hchat : 0 ≤ chat)
    (hh : chat ≤ chat') (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    PhiPlusAt e c chat u ≤ PhiPlusAt e c' chat' u :=
  PhiPlusAt_le_PhiPlusAt (min_le_min le_rfl (DAt_anti he le_rfl hc hcc hu)) (SminusAt_nonneg e c' hu1)
    (hAt_le_hAt hu (kappaAt_anti le_rfl hcc) (mAt_anti (kappaAt_anti le_rfl hcc) (by linarith) hchat hh))
    (hAt_nonneg e c' chat' hu)

/-- **(F2)**: for `u ≥ 6e`, `Φ⁺` is nondecreasing in `u`. With `δ = u′ − u`: `S⁻(u′) ≤ S⁻(u)e^{−2δ}` (the log-slope
of `P` is `≤ −2`; where `D` may bind, `c ≥ 2` by (F3), so the log-slope of `D` is `−c(1 + ce) ≤ −2`),
`h(u′) ≤ h(u) + δ/2` (`κ ≤ ½`), and `e^{−2δ}(1 + h + δ/2) ≤ 1 + h`. -/
theorem PhiPlusAt_mono_u (e c chat u u' : ℝ) (he : 0 < e) (hc : 0 ≤ c) (_hchat : 0 ≤ chat) (hu : 6 * e ≤ u)
    (huu : u ≤ u') (hu' : u' ≤ 1 / 2) :
    PhiPlusAt e c chat u ≤ PhiPlusAt e c chat u' := by
  have hu0 : 0 ≤ u := by linarith
  have hδ : 0 ≤ u' - u := sub_nonneg.2 huu
  have hP : PAt e u' ≤ PAt e u * Real.exp (-(2 * (u' - u))) := by
    have h1 : 1 - u' ≤ (1 - u) * Real.exp (-(u' - u)) := by
      nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(u' - u))) (by linarith : (0 : ℝ) ≤ 1 - u),
        mul_nonneg hu0 hδ]
    have h2 : Real.exp (-((1 + e) * u')) ≤ Real.exp (-((1 + e) * u)) * Real.exp (-(u' - u)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg he.le hδ])
    unfold PAt
    calc (1 - u') * Real.exp (-((1 + e) * u'))
        ≤ ((1 - u) * Real.exp (-(u' - u))) * (Real.exp (-((1 + e) * u)) * Real.exp (-(u' - u))) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by linarith) (Real.exp_pos _).le)
      _ = (1 - u) * Real.exp (-((1 + e) * u)) * Real.exp (-(2 * (u' - u))) := by
          rw [show -(2 * (u' - u)) = -(u' - u) + -(u' - u) by ring, Real.exp_add]
          ring
  have hS : SminusAt e c u' ≤ SminusAt e c u * Real.exp (-(2 * (u' - u))) := by
    rcases lt_or_ge c 2 with hc2 | hc2
    · rw [SminusAt_eq_PAt he.le hc hc2.le (by linarith) (by linarith),
        SminusAt_eq_PAt he.le hc hc2.le hu (by linarith)]
      exact hP
    · have h2 : 2 ≤ c * (1 + c * e) := by nlinarith [mul_nonneg (mul_nonneg hc hc) he.le]
      have hD : DAt e c u' ≤ DAt e c u * Real.exp (-(2 * (u' - u))) := by
        unfold DAt
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 h2) hδ])
      unfold SminusAt
      rw [min_mul_of_nonneg _ _ (Real.exp_pos _).le]
      exact min_le_min hP hD
  have hh : hAt e c chat u' ≤ hAt e c chat u + (u' - u) / 2 := by
    by_cases hk : kappaAt e c ≤ 0
    · rw [hAt_of_kappa_nonpos chat u' hk, hAt_of_kappa_nonpos chat u hk]
      linarith
    · have hk0 : 0 ≤ kappaAt e c := (not_le.1 hk).le
      have hg : hAt e c chat u' ≤ hAt e c chat u + kappaAt e c * (u' - u) :=
        gain_le_add (mAt_nonneg e c chat) hk0 hu0 huu
      nlinarith [mul_le_mul_of_nonneg_right (kappaAt_le_half e c he.le) hδ]
  have hS0 := SminusAt_nonneg e c (by linarith : u ≤ 1)
  have hh0 := hAt_nonneg e c chat hu0
  have hh0' := hAt_nonneg e c chat (hu0.trans huu)
  have key := exp_neg_two_mul_mul_le hδ hh0
  have hprod : SminusAt e c u' * (1 + hAt e c chat u') ≤ SminusAt e c u * (1 + hAt e c chat u) :=
    calc SminusAt e c u' * (1 + hAt e c chat u')
        ≤ (SminusAt e c u * Real.exp (-(2 * (u' - u)))) * (1 + hAt e c chat u + (u' - u) / 2) :=
          mul_le_mul hS (by linarith) (by linarith) (mul_nonneg hS0 (Real.exp_pos _).le)
      _ = SminusAt e c u * (Real.exp (-(2 * (u' - u))) * (1 + hAt e c chat u + (u' - u) / 2)) := by ring
      _ ≤ SminusAt e c u * (1 + hAt e c chat u) := mul_le_mul_of_nonneg_left key hS0
  unfold PhiPlusAt
  linarith

/-- **(F3)**: for `c < 2` and `u ≥ 6e`, `S⁻ = P`. -/
theorem SminusAt_eq_P (e c u : ℝ) (he : 0 < e) (hc : 0 ≤ c) (hc2 : c < 2) (hu : 6 * e ≤ u) (hu1 : u < 1) :
    SminusAt e c u = PAt e u :=
  SminusAt_eq_PAt he.le hc hc2.le hu hu1

/-- **(F4)**: `Φ⁺` is nondecreasing in the `ν` slot (PHASE2-v2 §2.1), so the certificate may use `ε ≥ ν`. -/
theorem PhiPlusAt_mono_e (e e' c chat u : ℝ) (he : 0 ≤ e) (hee : e ≤ e') (hc : 0 ≤ c) (hchat : 0 ≤ chat)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    PhiPlusAt e c chat u ≤ PhiPlusAt e' c chat u :=
  PhiPlusAt_le_PhiPlusAt (min_le_min (PAt_anti hee hu hu1) (DAt_anti he hee hc le_rfl hu))
    (SminusAt_nonneg e' c hu1)
    (hAt_le_hAt hu (kappaAt_anti hee le_rfl) (mAt_anti (kappaAt_anti hee le_rfl) (by linarith) hchat le_rfl))
    (hAt_nonneg e' c chat hu)

/-! ## Lemma Lip (PHASE1B-v2 §8.2, PHASE2-v2 §3.3) -/

/-- **Lemma Lip on `c ≥ 2`**, any `ν` slot `e ≥ 0` and any `ĉ`, `ĉ′`: there `κ ≤ 0`, so `Φ⁺ = 1 − min(P, D)`, and
`c ↦ D(c, u)` loses at most `u` per unit when `u ≥ 2e` (`exp_neg_quad_sub_le`). -/
theorem PhiPlusAt_lip_ge_two {e c c' chat chat' u : ℝ} (he : 0 ≤ e) (hc : 2 ≤ c) (hcc : c ≤ c')
    (hu : 2 * e ≤ u) :
    PhiPlusAt e c' chat' u - PhiPlusAt e c chat u ≤ u * (c' - c) := by
  rw [PhiPlusAt_of_kappa_nonpos chat' u (kappaAt_nonpos_of_two_le he (hc.trans hcc)),
    PhiPlusAt_of_kappa_nonpos chat u (kappaAt_nonpos_of_two_le he hc)]
  have hD : DAt e c u - DAt e c' u ≤ u * (c' - c) := exp_neg_quad_sub_le he (by linarith) hcc hu
  have h0 : 0 ≤ u * (c' - c) := mul_nonneg (by linarith) (by linarith)
  unfold SminusAt
  rcases le_total (PAt e u) (DAt e c' u) with h | h
  · rw [min_eq_left h]
    linarith [min_le_left (PAt e u) (DAt e c u)]
  · rw [min_eq_right h]
    linarith [min_le_right (PAt e u) (DAt e c u)]

/-- For `0 ≤ c ≤ c′ ≤ 2`, `h(c, 17c, u) − h(c′, 17c′, u) ≤ u(c′ − c)`. Here `m = min(1/1261, κ/35)`
(`mAt_seventeen`), so `m/κ` is nonincreasing in `κ` and `gain_ratio` gives `κ′h(c) ≤ κh(c′)`; with `h(c) ≤ κu`,
`h(c) − h(c′) ≤ (κ − κ′)u ≤ (c′ − c)u`. -/
theorem hAt_seventeen_lip {e c c' u : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hcc : c ≤ c') (hc2 : c' ≤ 2) (hu : 0 ≤ u) :
    hAt e c (17 * c) u - hAt e c' (17 * c') u ≤ u * (c' - c) := by
  have hk'k : kappaAt e c' ≤ kappaAt e c := kappaAt_anti le_rfl hcc
  have hkk := kappaAt_sub_le (e := e) hcc
  by_cases h' : kappaAt e c' ≤ 0
  · rw [hAt_of_kappa_nonpos (17 * c') u h', sub_zero]
    by_cases h : kappaAt e c ≤ 0
    · rw [hAt_of_kappa_nonpos (17 * c) u h]
      exact mul_nonneg hu (by linarith)
    · have hle : hAt e c (17 * c) u ≤ kappaAt e c * u :=
        gain_le (mAt_nonneg e c (17 * c)) (not_le.1 h).le hu
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : kappaAt e c ≤ c' - c) hu]
  have hk' : 0 < kappaAt e c' := not_le.1 h'
  have hk : 0 < kappaAt e c := hk'.trans_le hk'k
  have hratio : kappaAt e c' * hAt e c (17 * c) u ≤ kappaAt e c * hAt e c' (17 * c') u := by
    rw [hAt_eq_gain, hAt_eq_gain]
    refine gain_ratio (mAt_pos _ hk) (mAt_pos _ hk') hk'.le ?_ hu
    rw [mAt_seventeen he hc (hcc.trans hc2) hk, mAt_seventeen he (hc.trans hcc) hc2 hk',
      min_mul_of_nonneg _ _ hk'.le, min_mul_of_nonneg _ _ hk.le]
    exact min_le_min (by nlinarith) (by nlinarith)
  have hle : hAt e c (17 * c) u ≤ kappaAt e c * u := gain_le (mAt_nonneg e c (17 * c)) hk.le hu
  have h1 : kappaAt e c * (hAt e c (17 * c) u - hAt e c' (17 * c') u) ≤
      kappaAt e c * ((kappaAt e c - kappaAt e c') * u) := by
    nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hk'k)]
  have h2 := le_of_mul_le_mul_left h1 hk
  nlinarith [mul_le_mul_of_nonneg_right hkk hu]

/-- **Lemma Lip on `c′ ≤ 2`** (exact `ν`): there `S⁻ = P` at both points ((F3)), so
`φ_ν(c′) − φ_ν(c) = P·(h(c) − h(c′)) ≤ h(c) − h(c′) ≤ u(c′ − c)`. -/
theorem phiNu_lip_le_two {c c' u : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (hc2 : c' ≤ 2) (hu : 812 * nu ≤ u)
    (hu1 : u ≤ 1 / 2) :
    phiNu c' u - phiNu c u ≤ u * (c' - c) := by
  have hnu := nu_pos
  have hu6 : 6 * nu ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hP0 := PAt_nonneg nu (by linarith : u ≤ 1)
  have hP1 : PAt nu u ≤ 1 := (PAt_le_one_sub hnu.le hu0 (by linarith)).trans (by linarith)
  have hlip := hAt_seventeen_lip hnu.le hc hcc hc2 hu0
  have hmono : hAt nu c' (17 * c') u ≤ hAt nu c (17 * c) u :=
    hAt_le_hAt hu0 (kappaAt_anti le_rfl hcc)
      (mAt_anti (kappaAt_anti le_rfl hcc) (by linarith) (by linarith) (by linarith))
  unfold phiNu PhiPlus PhiPlusAt
  rw [SminusAt_eq_PAt hnu.le (hc.trans hcc) hc2 hu6 (by linarith),
    SminusAt_eq_PAt hnu.le hc (hcc.trans hc2) hu6 (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hP1 (sub_nonneg.2 hmono)]

/-- **Lemma Lip** (PHASE1B-v2 §8.2, PHASE2-v2 §3.3; exact `ν`): for `u ∈ [812ν, ½]`, `c ↦ φ_ν(c, u)` is
nondecreasing and `u`-Lipschitz on `c ≥ 0`. -/
theorem phiNu_lip (c c' u : ℝ) (hc : 0 ≤ c) (hcc : c ≤ c') (hu : 812 * nu ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ phiNu c' u - phiNu c u ∧ phiNu c' u - phiNu c u ≤ u * (c' - c) := by
  have hnu := nu_pos
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  refine ⟨sub_nonneg.2 (PhiPlusAt_mono nu c c' (17 * c) (17 * c') u hnu.le hc hcc (by linarith) (by linarith)
    hu0 (by linarith)), ?_⟩
  rcases le_total c' 2 with hc2 | hc2
  · exact phiNu_lip_le_two hc hcc hc2 hu hu1
  rcases le_total 2 c with hc2' | hc2'
  · exact PhiPlusAt_lip_ge_two hnu.le hc2' hcc (by linarith)
  have h1 := phiNu_lip_le_two hc hc2' le_rfl hu hu1
  have h2 : phiNu c' u - phiNu 2 u ≤ u * (c' - 2) := PhiPlusAt_lip_ge_two hnu.le le_rfl hc2 (by linarith)
  linarith

/-- **Lemma Lip**, fixed `ĉ`, on `c ≥ 2` (PHASE1B-v2 §8.2, first case). -/
theorem PhiPlus_lip_ge_two (c c' chat u : ℝ) (hc : 2 ≤ c) (hcc : c ≤ c') (_hchat : 0 ≤ chat)
    (hu : 812 * nu ≤ u) (_hu1 : u ≤ 1 / 2) :
    PhiPlus c' chat u - PhiPlus c chat u ≤ u * (c' - c) :=
  PhiPlusAt_lip_ge_two nu_pos.le hc hcc (by linarith [nu_pos])

/-! ## The obligation (PHASE1B-v2 §8.3) -/

/-- `E_{V∼Λ^{N+64}}[Φ⁺(c(V), ĉ(V), u)]`: the initial state completed by `N + 64` uniform kept views. -/
noncomputable def oblExp (N : ℕ) (u : ℝ) : ℝ≥0∞ :=
  viewsAvg (N + 64)
    (fun W => ENNReal.ofReal (PhiPlus (HState.init.complete W).cR (HState.init.complete W).cHat u)) 0

/-- **(OBL)** (PHASE1B-v2 §8.3, SELECTION §5): `E_{Λ^{N+64}}[Φ⁺(c, ĉ, u)] ≤ 2u(1 − 2^-110)` for `u ∈ [812ν, ½)`. -/
def OBL (N : ℕ) : Prop :=
  ∀ u : ℝ, 812 * nu ≤ u → u < 1 / 2 → oblExp N u ≤ ENNReal.ofReal (2 * u * (1 - (1 / 2) ^ 110))

end leanSphincs.V2
