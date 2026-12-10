module

public import Proof.LazyRun.Saturation

@[expose] public section

/-!
# Constants of the potential (PHASE1B-v2 §1.1, §1.3)

All in `ℝ`. `S = 2^144` (`spaceReal`, the hash-value space) and `ν = 1/S`. For `p` probes so far:
`a_p = 1/(S − p)`, `f_p = (1 − ν)(1 − a_p)`, `γ_p = 1 − f_p`; `γ⋆ = 2ν − ν²`; `r_{p,i} = (1 − ν)(1 − 1/(S − p − i))`.

The parameters of the class-U bonus `M` depend on the padded cover `c = C/ν` and cover-or-near `ĉ = Ĉ/ν`
(`Proof/V2/Core/Functionals.lean`): `κ = min(2 − c, ½) − ν`; `m = min(1/1261, (2 − c − ν)/ĉ, κ/35)` if `κ > 0`,
else `0`; `ρ = κ/m`; `E_n = (1 − ρν)^n`; `M_n = 1 + m(1 − E_n)`. The contact-class factor is
`θ = (1 − 36ν)/(1 − ν)²` and the ticket factor `ζ = 1 − ν/2` (a constant, PHASE1B-v2 §0, review item 1B#1).

The constants 1261 (`neighborBound + 1`, P1A L3.5(d)), 36 (`numChains`), 35 (`numChains − 1`) are the WOTS+C
counts of the code fixed by `Params.code`.
-/

namespace leanSphincs.V2

variable [Params]

open Security.HiddenDebt (spaceReal)

/-- `ν = 1/S = 2^-144`. -/
noncomputable def nu : ℝ := 1 / spaceReal

/-- `a_p = 1/(S − p)`: the contact hazard at a hidden cell after `p` probes (P1A L3.2(a)). -/
noncomputable def aP (p : ℕ) : ℝ := 1 / (spaceReal - p)

/-- `f_p = (1 − ν)(1 − a_p)`: the survival of a two-hazard probe. -/
noncomputable def fP (p : ℕ) : ℝ := (1 - nu) * (1 - aP p)

/-- `γ_p = 1 − f_p = a_p + ν − a_p ν`. -/
noncomputable def gammaP (p : ℕ) : ℝ := 1 - fP p

/-- `γ⋆ = 2ν − ν² = 1 − (1 − ν)²`, a lower bound for every `γ_p`. -/
noncomputable def gammaStar : ℝ := 2 * nu - nu ^ 2

/-- `r_{p,i} = (1 − ν)(1 − 1/(S − p − i))`, the step ratios of the armed budget `B`. -/
noncomputable def rP (p i : ℕ) : ℝ := (1 - nu) * (1 - 1 / (spaceReal - p - i))

/-- `θ = (1 − 36ν)/(1 − ν)²`, the per-step factor of the contact class C. -/
noncomputable def theta : ℝ := (1 - 36 * nu) / (1 - nu) ^ 2

/-- `ζ = 1 − ν/2`, the per-ticket factor (PHASE1B-v2 §1.3). -/
noncomputable def zeta : ℝ := 1 - nu / 2

/-- `κ = min(2 − c, ½) − ν`. -/
noncomputable def kappa (c : ℝ) : ℝ := min (2 - c) (1 / 2) - nu

/-- The digest branch `(2 − c − ν)/ĉ` of `m`. At `ĉ = 0` (nothing covered or near) the branch is absent
(`+∞` on paper); `1` stands for it, which the `1/1261` branch dominates. -/
noncomputable def mBranch (c chat : ℝ) : ℝ := if 0 < chat then (2 - c - nu) / chat else 1

/-- `m = min(1/1261, (2 − c − ν)/ĉ, κ/35)` if `κ > 0`, else `0` (PHASE1B-v2 §1.3). -/
noncomputable def mPar (c chat : ℝ) : ℝ :=
  if kappa c ≤ 0 then 0 else min (1 / 1261) (min (mBranch c chat) (kappa c / 35))

/-- `ρ = κ/m` (`0` when `m = 0`, where it is never used). -/
noncomputable def rho (c chat : ℝ) : ℝ := kappa c / mPar c chat

/-- `E_n = (1 − ρν)^n`. -/
noncomputable def Efac (c chat : ℝ) (n : ℕ) : ℝ := (1 - rho c chat * nu) ^ n

/-- `M_n = 1 + m(1 − E_n)`, the class-U bonus. -/
noncomputable def Mfac (c chat : ℝ) (n : ℕ) : ℝ := 1 + mPar c chat * (1 - Efac c chat n)

/-! ## Facts (PHASE1B-v2 §1.3) -/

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

/-- `(1 − γ⋆)θ = 1 − 36ν` (PHASE1B-v2 §1.3). -/
theorem one_sub_gammaStar_mul_theta : (1 - gammaStar) * theta = 1 - 36 * nu := by
  have hnu := nu_le_half
  have hne : (1 - nu) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  rw [one_sub_gammaStar, theta, mul_div_assoc', mul_comm, mul_div_assoc, div_self hne, mul_one]

/-- `θ ≥ 1 − 35ν` (PHASE1B-v2 §1.3: `θ ≥ (1 − 36ν)(1 + 2ν − ν²) ≥ 1 − 34ν − 73ν²`). -/
theorem theta_ge : 1 - 35 * nu ≤ theta := by
  sorry

/-- `θ ≤ 1`. -/
theorem theta_le_one : theta ≤ 1 := by
  sorry

/-- `m ≥ κν` when `κ > 0` and `ĉν ≤ 1`, hence `ρν ≤ 1` (PHASE1B-v2 §1.3; uses Lemma 1.2(c), `ĉν ≤ 1`). -/
theorem kappa_nu_le_mPar (c chat : ℝ) (hc : 0 ≤ c) (hcc : c ≤ chat) (hchat : chat * nu ≤ 1)
    (hk : 0 < kappa c) : kappa c * nu ≤ mPar c chat := by
  sorry

/-- `ρ ≥ 35` when `m > 0` (PHASE1B-v2 §1.3: `m ≤ κ/35`). -/
theorem rho_ge (c chat : ℝ) (hm : 0 < mPar c chat) : 35 ≤ rho c chat := by
  sorry

/-- `M_{n+1} = M_n + κνE_n` when `κ > 0` (PHASE1B-v2 §1.3, from `mρ = κ`). -/
theorem Mfac_succ (c chat : ℝ) (hm : 0 < mPar c chat) (n : ℕ) :
    Mfac c chat (n + 1) = Mfac c chat n + kappa c * nu * Efac c chat n := by
  sorry

/-- `M` is nondecreasing in `n` and `1 ≤ M_n ≤ 1 + m`. -/
theorem one_le_Mfac (c chat : ℝ) (hc : 0 ≤ c) (hcc : c ≤ chat) (hchat : chat * nu ≤ 1) (n : ℕ) :
    1 ≤ Mfac c chat n := by
  sorry

end leanSphincs.V2
