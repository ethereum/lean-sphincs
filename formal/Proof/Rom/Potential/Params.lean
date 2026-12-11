module

public import Proof.LazyRun.Saturation

@[expose] public section

/-!
# Constants of the potential

All in `ℝ`. `S = 2^144` (`spaceReal`, the hash-value space) and `ν = 1/S`. For `p` probes so far:
`a_p = 1/(S − p)`, `f_p = (1 − ν)(1 − a_p)`, `γ_p = 1 − f_p`; `γ⋆ = 2ν − ν²`; `r_{p,i} = (1 − ν)(1 − 1/(S − p − i))`.

The parameters of the class-U bonus `M` depend on the padded cover `c = C/ν` and cover-or-near `ĉ = Ĉ/ν`
(`Proof/Rom/Potential/Functionals.lean`): `κ = min(2 − c, ½) − ν`; `m = min(1/1261, (2 − c − ν)/ĉ, κ/35)` if `κ > 0`,
else `0`; `ρ = κ/m`; `E_n = (1 − ρν)^n`; `M_n = 1 + m(1 − E_n)`. The contact-class factor is
`θ = (1 − 36ν)/(1 − ν)²` and the ticket factor `ζ = 1 − ν/2`. `ζ` is a constant: it depends on no state
variable, so the potential stays monotone in the state.

The constants come from the WOTS+C code fixed by `Params.code`. A fresh encoding answer is within one unit deficit
of at most 1261 valid digit vectors (`Security.EncodingCode.neighborBound + 1`, the exact match included), so an
encoding query is bad or arms a key with probability at most `1261ν`. At a key that already has a unit deficit, an
encoding query is bad with probability at most `36ν`; this is the `36` in `θ`. `35 = 36 − 1` enters through
`θ ≥ 1 − 35ν`: the branch `κ/35` of `m` makes `ρ ≥ 35`, so `θ^n ≥ E_n`.
-/

namespace leanSphincs.Rom

variable [Params]

open Security.HiddenDebt (spaceReal)

/-- `ν = 1/S = 2^-144`. -/
noncomputable def nu : ℝ := 1 / spaceReal

/-- `a_p = 1/(S − p)`: the contact hazard at a hidden cell after `p` probes, each of which may have excluded one
value. -/
noncomputable def aP (p : ℕ) : ℝ := 1 / (spaceReal - p)

/-- `f_p = (1 − ν)(1 − a_p)`: the survival of a two-hazard probe. -/
noncomputable def fP (p : ℕ) : ℝ := (1 - nu) * (1 - aP p)

/-- `γ_p = 1 − f_p = a_p + ν − a_p ν`. -/
noncomputable def gammaP (p : ℕ) : ℝ := 1 - fP p

/-- `γ⋆ = 2ν − ν² = 1 − (1 − ν)²`, a lower bound for every `γ_p`. -/
noncomputable def gammaStar : ℝ := 2 * nu - nu ^ 2

/-- `θ = (1 − 36ν)/(1 − ν)²`, the per-step factor of the contact class C. -/
noncomputable def theta : ℝ := (1 - 36 * nu) / (1 - nu) ^ 2

/-- `ζ = 1 − ν/2`, the per-ticket factor. -/
noncomputable def zeta : ℝ := 1 - nu / 2

/-- `κ = min(2 − c, ½) − ν`. -/
noncomputable def kappa (c : ℝ) : ℝ := min (2 - c) (1 / 2) - nu

/-- The digest branch `(2 − c − ν)/ĉ` of `m`. At `ĉ = 0` (nothing covered or near) the branch is absent
(`+∞` on paper); `1` stands for it, which the `1/1261` branch dominates. -/
noncomputable def mBranch (c chat : ℝ) : ℝ := if 0 < chat then (2 - c - nu) / chat else 1

/-- `m = min(1/1261, (2 − c − ν)/ĉ, κ/35)` if `κ > 0`, else `0`. -/
noncomputable def mPar (c chat : ℝ) : ℝ :=
  if kappa c ≤ 0 then 0 else min (1 / 1261) (min (mBranch c chat) (kappa c / 35))

/-- `ρ = κ/m` (`0` when `m = 0`, where it is never used). -/
noncomputable def rho (c chat : ℝ) : ℝ := kappa c / mPar c chat

/-- `E_n = (1 − ρν)^n`. -/
noncomputable def Efac (c chat : ℝ) (n : ℕ) : ℝ := (1 - rho c chat * nu) ^ n

/-- `M_n = 1 + m(1 − E_n)`, the class-U bonus. -/
noncomputable def Mfac (c chat : ℝ) (n : ℕ) : ℝ := 1 + mPar c chat * (1 - Efac c chat n)

/-! ## Facts about the constants -/

theorem nu_pos : 0 < nu := by
  unfold nu
  exact div_pos one_pos Security.HiddenDebt.spaceReal_pos

/-- `1 − γ⋆ = (1 − ν)²`. -/
theorem one_sub_gammaStar : 1 - gammaStar = (1 - nu) ^ 2 := by
  unfold gammaStar; ring

/-- `S ≥ 2`. -/
theorem two_le_spaceReal : (2 : ℝ) ≤ spaceReal := by
  unfold Security.HiddenDebt.spaceReal
  have h : (1 : ℕ) ≤ digestBits := by unfold digestBits; have := Params.code.1; omega
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ digestBits := pow_le_pow_right₀ (by norm_num) h

/-- `ν ≤ ½`. -/
theorem nu_le_half : nu ≤ 1 / 2 := by
  unfold nu
  rw [div_le_div_iff₀ Security.HiddenDebt.spaceReal_pos (by norm_num)]
  linarith [two_le_spaceReal]

/-- `(1 − γ⋆)θ = 1 − 36ν`. -/
theorem one_sub_gammaStar_mul_theta : (1 - gammaStar) * theta = 1 - 36 * nu := by
  have hnu := nu_le_half
  have hne : (1 - nu) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  rw [one_sub_gammaStar, theta, mul_div_assoc', mul_comm, mul_div_assoc, div_self hne, mul_one]

/-- `ν = 2^-144` is small: `ν ≤ 2^-11`. The parameter facts below need only `71ν ≤ 1` and `1261ν ≤ 2`. -/
theorem nu_le_small : nu ≤ 1 / 2048 := by
  have h : nu = (1 / 2) ^ 144 := by
    unfold nu Security.HiddenDebt.spaceReal
    rw [digestBits_eq]
    norm_num
  rw [h]
  calc ((1 : ℝ) / 2) ^ 144 ≤ (1 / 2) ^ 11 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    _ = 1 / 2048 := by norm_num

/-- `1 − ν > 0`. -/
theorem one_sub_nu_pos : 0 < 1 - nu := by
  linarith [nu_le_half]

/-- `θ ≥ 1 − 35ν`, from `θ ≥ (1 − 36ν)(1 + 2ν − ν²) ≥ 1 − 34ν − 73ν²`. -/
theorem theta_ge : 1 - 35 * nu ≤ theta := by
  have h0 := nu_pos
  have h1 := nu_le_small
  rw [theta, le_div_iff₀ (pow_pos one_sub_nu_pos 2)]
  nlinarith [mul_nonneg h0.le (show (0 : ℝ) ≤ 1 - 71 * nu by linarith), pow_pos h0 3]

/-- `θ ≥ 0`. -/
theorem theta_nonneg : 0 ≤ theta := by
  have h1 := nu_le_small
  exact div_nonneg (by linarith) (sq_nonneg _)

/-- `θ ≤ 1`. -/
theorem theta_le_one : theta ≤ 1 := by
  have h0 := nu_pos
  rw [theta, div_le_one (pow_pos one_sub_nu_pos 2)]
  nlinarith

/-- `ζ ≥ 0`. -/
theorem zeta_nonneg : 0 ≤ zeta := by
  have := nu_le_half
  unfold zeta; linarith

/-- `ζ ≤ 1`. -/
theorem zeta_le_one : zeta ≤ 1 := by
  have := nu_pos
  unfold zeta; linarith

/-- `κ ≤ ½ − ν`. -/
theorem kappa_le_half_sub (c : ℝ) : kappa c ≤ 1 / 2 - nu :=
  sub_le_sub_right (min_le_right _ _) _

/-- `κ ≤ 2 − c − ν`. -/
theorem kappa_le_two_sub (c : ℝ) : kappa c ≤ 2 - c - nu :=
  sub_le_sub_right (min_le_left _ _) _

/-- `κ` is nonincreasing in `c`. -/
theorem kappa_anti {c c' : ℝ} (h : c ≤ c') : kappa c' ≤ kappa c :=
  sub_le_sub_right (min_le_min_right _ (by linarith)) _

/-- When `κ > 0`, `m` is the minimum of its three branches. -/
theorem mPar_of_kappa_pos {c : ℝ} (chat : ℝ) (hk : 0 < kappa c) :
    mPar c chat = min (1 / 1261) (min (mBranch c chat) (kappa c / 35)) := by
  simp [mPar, not_le.2 hk]

/-- When `κ ≤ 0`, `m = 0`. -/
theorem mPar_of_kappa_nonpos {c : ℝ} (chat : ℝ) (hk : kappa c ≤ 0) : mPar c chat = 0 := by
  simp [mPar, hk]

/-- When `κ ≤ 0`, `M_n = 1`. -/
theorem Mfac_of_kappa_nonpos {c : ℝ} (chat : ℝ) (hk : kappa c ≤ 0) (n : ℕ) : Mfac c chat n = 1 := by
  simp [Mfac, mPar_of_kappa_nonpos chat hk]

/-- `m ≥ κν` when `κ > 0` and `ĉν ≤ 1`, hence `ρν ≤ 1`. -/
theorem kappa_nu_le_mPar (c chat : ℝ) (hchat : chat * nu ≤ 1) (hk : 0 < kappa c) :
    kappa c * nu ≤ mPar c chat := by
  have h0 := nu_pos
  have h1 := nu_le_small
  have hκ := kappa_le_half_sub c
  have hκν : kappa c * nu ≤ 1 / 1261 := by nlinarith
  rw [mPar_of_kappa_pos chat hk]
  refine le_min hκν (le_min ?_ ?_)
  · unfold mBranch
    split_ifs with hpos
    · rw [le_div_iff₀ hpos]
      nlinarith [kappa_le_two_sub c]
    · linarith
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith

/-- `m > 0` exactly when `κ > 0`. -/
theorem mPar_pos_iff (c chat : ℝ) : 0 < mPar c chat ↔ 0 < kappa c := by
  refine ⟨fun hm => not_le.1 fun hk => by simp [mPar_of_kappa_nonpos chat hk] at hm, fun hk => ?_⟩
  rw [mPar_of_kappa_pos chat hk]
  have hb : 0 < mBranch c chat := by
    unfold mBranch
    split_ifs with hpos
    · exact div_pos (by linarith [kappa_le_two_sub c]) hpos
    · exact one_pos
  exact lt_min (by norm_num) (lt_min hb (by linarith))

/-- `m ≥ 0`. -/
theorem mPar_nonneg (c chat : ℝ) : 0 ≤ mPar c chat := by
  by_cases hk : kappa c ≤ 0
  · rw [mPar_of_kappa_nonpos chat hk]
  · exact ((mPar_pos_iff c chat).2 (not_le.1 hk)).le

/-- `m ≤ κ/35` when `κ > 0`. -/
theorem mPar_le_kappa {c : ℝ} (chat : ℝ) (hk : 0 < kappa c) : mPar c chat ≤ kappa c / 35 := by
  rw [mPar_of_kappa_pos chat hk]
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- `ρν ∈ [0, 1]` when `κ > 0` and `ĉν ≤ 1`. -/
theorem rho_nu_mem {c : ℝ} (chat : ℝ) (hchat : chat * nu ≤ 1) (hk : 0 < kappa c) :
    0 ≤ rho c chat * nu ∧ rho c chat * nu ≤ 1 := by
  have hm := (mPar_pos_iff c chat).2 hk
  unfold rho
  rw [div_mul_eq_mul_div]
  exact ⟨div_nonneg (mul_nonneg hk.le nu_pos.le) hm.le,
    (div_le_one hm).2 (kappa_nu_le_mPar c chat hchat hk)⟩

/-- `E_n ∈ [0, 1]` when `κ > 0` and `ĉν ≤ 1`. -/
theorem Efac_mem {c : ℝ} (chat : ℝ) (hchat : chat * nu ≤ 1) (hk : 0 < kappa c) (n : ℕ) :
    0 ≤ Efac c chat n ∧ Efac c chat n ≤ 1 := by
  obtain ⟨h0, h1⟩ := rho_nu_mem chat hchat hk
  exact ⟨pow_nonneg (by linarith) n, pow_le_one₀ (by linarith) (by linarith)⟩

/-- `ρ ≥ 35` when `m > 0`, as `m ≤ κ/35`. -/
theorem rho_ge (c chat : ℝ) (hm : 0 < mPar c chat) : 35 ≤ rho c chat := by
  have hk := (mPar_pos_iff c chat).1 hm
  rw [rho, le_div_iff₀ hm]
  linarith [mPar_le_kappa chat hk]

/-- `M_{n+1} = M_n + κνE_n` when `κ > 0`, from `mρ = κ`. -/
theorem Mfac_succ (c chat : ℝ) (hm : 0 < mPar c chat) (n : ℕ) :
    Mfac c chat (n + 1) = Mfac c chat n + kappa c * nu * Efac c chat n := by
  have hρ : mPar c chat * rho c chat = kappa c := mul_div_cancel₀ _ hm.ne'
  unfold Mfac Efac
  rw [pow_succ]
  linear_combination (nu * (1 - rho c chat * nu) ^ n) * hρ

/-- `1 ≤ M_n` (when `ĉν ≤ 1`). -/
theorem one_le_Mfac (c chat : ℝ) (hchat : chat * nu ≤ 1) (n : ℕ) : 1 ≤ Mfac c chat n := by
  by_cases hk : kappa c ≤ 0
  · rw [Mfac_of_kappa_nonpos chat hk]
  · have hE := (Efac_mem chat hchat (not_le.1 hk) n).2
    unfold Mfac
    nlinarith [mPar_nonneg c chat]

/-- `M_n ≤ 1 + nν/2` (Bernoulli: `1 − E_n ≤ nρν`, and `mρν = κν ≤ ν/2`). -/
theorem Mfac_le (c chat : ℝ) (hchat : chat * nu ≤ 1) (n : ℕ) : Mfac c chat n ≤ 1 + n * nu / 2 := by
  have h0 := nu_pos
  by_cases hk : kappa c ≤ 0
  · rw [Mfac_of_kappa_nonpos chat hk]
    have : (0 : ℝ) ≤ n * nu := by positivity
    linarith
  · have hk : 0 < kappa c := not_le.1 hk
    have hm := (mPar_pos_iff c chat).2 hk
    obtain ⟨-, hρ1⟩ := rho_nu_mem chat hchat hk
    have hbern : 1 + n * (-(rho c chat * nu)) ≤ (1 + -(rho c chat * nu)) ^ n :=
      one_add_mul_le_pow (by linarith) n
    have hmρ : mPar c chat * rho c chat = kappa c := mul_div_cancel₀ _ hm.ne'
    have hκ := kappa_le_half_sub c
    unfold Mfac Efac
    rw [← sub_eq_add_neg] at hbern
    have key : mPar c chat * (1 - (1 - rho c chat * nu) ^ n) ≤ n * (kappa c * nu) := by
      calc mPar c chat * (1 - (1 - rho c chat * nu) ^ n)
          ≤ mPar c chat * (n * (rho c chat * nu)) := mul_le_mul_of_nonneg_left (by linarith) hm.le
        _ = n * (kappa c * nu) := by rw [← hmρ]; ring
    have : (n : ℝ) * (kappa c * nu) ≤ n * nu / 2 := by
      have : kappa c * nu ≤ nu / 2 := by nlinarith
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith

/-- `M_{n+1} ≤ (1 + ν/2) M_n`: `M_{n+1}/M_n = 1 + κνE_n/M_n ≤ 1 + ν/2`. -/
theorem Mfac_succ_le (c chat : ℝ) (hchat : chat * nu ≤ 1) (n : ℕ) :
    Mfac c chat (n + 1) ≤ (1 + nu / 2) * Mfac c chat n := by
  have h0 := nu_pos
  by_cases hk : kappa c ≤ 0
  · rw [Mfac_of_kappa_nonpos chat hk, Mfac_of_kappa_nonpos chat hk]
    linarith
  · have hk : 0 < kappa c := not_le.1 hk
    have hm := (mPar_pos_iff c chat).2 hk
    obtain ⟨hE0, hE1⟩ := Efac_mem chat hchat hk n
    have hM := one_le_Mfac c chat hchat n
    have hκ := kappa_le_half_sub c
    rw [Mfac_succ c chat hm n]
    have : kappa c * nu * Efac c chat n ≤ nu / 2 * Mfac c chat n := by
      calc kappa c * nu * Efac c chat n ≤ (1 / 2) * nu * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) h0.le) hE1 hE0 (by positivity)
        _ ≤ nu / 2 * Mfac c chat n := by nlinarith
    linarith

/-- `m` is nonincreasing in `c` and `ĉ` while `κ > 0`: each branch is. -/
theorem mPar_anti {c c' chat chat' : ℝ} (hc : c ≤ c') (hchat : chat ≤ chat') (hk' : 0 < kappa c') :
    mPar c' chat' ≤ mPar c chat := by
  have hk : 0 < kappa c := hk'.trans_le (kappa_anti hc)
  have hm'1 : mPar c' chat' ≤ 1 / 1261 := by
    rw [mPar_of_kappa_pos chat' hk']; exact min_le_left _ _
  rw [mPar_of_kappa_pos chat hk]
  refine le_min hm'1 (le_min ?_ ((mPar_le_kappa chat' hk').trans (by linarith [kappa_anti hc])))
  unfold mBranch
  split_ifs with hpos
  · have hpos' : 0 < chat' := hpos.trans_le hchat
    have hb : mPar c' chat' ≤ (2 - c' - nu) / chat' := by
      rw [mPar_of_kappa_pos chat' hk']
      refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      simp [mBranch, hpos']
    refine hb.trans (div_le_div₀ (by linarith [kappa_le_two_sub c]) (by linarith) hpos hchat)
  · linarith

/-- `M_n = 1 + m(1 − (1 − κν/m)^n)`. -/
theorem Mfac_eq (c chat : ℝ) (n : ℕ) :
    Mfac c chat n = 1 + mPar c chat * (1 - (1 - kappa c * nu / mPar c chat) ^ n) := by
  rw [Mfac, Efac, rho, div_mul_eq_mul_div]

omit [Params] in
/-- The bonus `m(1 − (1 − a/m)^n) = a Σ_{j<n} (1 − a/m)^j` is nondecreasing in `m ≥ a ≥ 0`. -/
theorem bonus_mono_m {a m m' : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hm : m ≤ m') (n : ℕ) (hm0 : 0 < m) :
    m * (1 - (1 - a / m) ^ n) ≤ m' * (1 - (1 - a / m') ^ n) := by
  have hm0' : 0 < m' := hm0.trans_le hm
  have geom : ∀ {μ : ℝ}, 0 < μ → μ * (1 - (1 - a / μ) ^ n) = a * ∑ j ∈ Finset.range n, (1 - a / μ) ^ j :=
    fun {μ} hμ => by
      rw [← mul_neg_geom_sum, ← mul_assoc, sub_sub_cancel, mul_div_cancel₀ _ hμ.ne']
  rw [geom hm0, geom hm0']
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) ha
  have h1 : a / m' ≤ a / m := div_le_div_of_nonneg_left ha hm0 hm
  have h2 : a / m ≤ 1 := (div_le_one hm0).2 ham
  exact pow_le_pow_left₀ (by linarith) (by linarith) j

omit [Params] in
/-- The bonus `m(1 − (1 − a/m)^n)` is nondecreasing in `a ∈ [0, m]`. -/
theorem bonus_mono_a {a a' m : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (ham : a' ≤ m) (n : ℕ) :
    m * (1 - (1 - a / m) ^ n) ≤ m * (1 - (1 - a' / m) ^ n) := by
  have hm0 : 0 ≤ m := ha.trans (haa.trans ham)
  rcases hm0.eq_or_lt with h | hm0
  · simp [← h]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hm0.le
  have h1 : a / m ≤ a' / m := div_le_div_of_nonneg_right haa hm0.le
  have h2 : a' / m ≤ 1 := (div_le_one hm0).2 ham
  exact pow_le_pow_left₀ (by linarith) (by linarith) n

end leanSphincs.Rom
