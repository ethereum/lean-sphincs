module

public import Proof.V2.Core.Risk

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

/-! ## Facts (PHASE1B-v2 §8.2; PHASE2-v2 §2.1, §3.2, §3.3) -/

/-- `Φ⁺ ∈ [0, 1]` for `u ∈ [0, 1]` (PHASE2-v2 §2.1: `h ≤ κu ≤ u/2`). -/
theorem PhiPlusAt_mem (e c chat u : ℝ) (he : 0 ≤ e) (hc : 0 ≤ c) (hchat : 0 ≤ chat) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ PhiPlusAt e c chat u ∧ PhiPlusAt e c chat u ≤ 1 := by
  sorry

/-- **(F1)**: `Φ⁺` is nondecreasing in `c` and in `ĉ`. -/
theorem PhiPlusAt_mono (e c c' chat chat' u : ℝ) (he : 0 ≤ e) (hc : 0 ≤ c) (hcc : c ≤ c') (hchat : 0 ≤ chat)
    (hh : chat ≤ chat') (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    PhiPlusAt e c chat u ≤ PhiPlusAt e c' chat' u := by
  sorry

/-- **(F2)**: for `u ≥ 6e`, `Φ⁺` is nondecreasing in `u`. -/
theorem PhiPlusAt_mono_u (e c chat u u' : ℝ) (he : 0 < e) (hc : 0 ≤ c) (hchat : 0 ≤ chat) (hu : 6 * e ≤ u)
    (huu : u ≤ u') (hu' : u' ≤ 1 / 2) :
    PhiPlusAt e c chat u ≤ PhiPlusAt e c chat u' := by
  sorry

/-- **(F3)**: for `c < 2` and `u ≥ 6e`, `S⁻ = P`. -/
theorem SminusAt_eq_P (e c u : ℝ) (he : 0 < e) (hc : 0 ≤ c) (hc2 : c < 2) (hu : 6 * e ≤ u) (hu1 : u < 1) :
    SminusAt e c u = PAt e u := by
  sorry

/-- **(F4)**: `Φ⁺` is nondecreasing in the `ν` slot (PHASE2-v2 §2.1), so the certificate may use `ε ≥ ν`. -/
theorem PhiPlusAt_mono_e (e e' c chat u : ℝ) (he : 0 ≤ e) (hee : e ≤ e') (hc : 0 ≤ c) (hchat : 0 ≤ chat)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    PhiPlusAt e c chat u ≤ PhiPlusAt e' c chat u := by
  sorry

/-- **Lemma Lip** (PHASE1B-v2 §8.2, PHASE2-v2 §3.3; exact `ν`): for `u ∈ [812ν, ½]`, `c ↦ φ_ν(c, u)` is
nondecreasing and `u`-Lipschitz on `c ≥ 0`. -/
theorem phiNu_lip (c c' u : ℝ) (hc : 0 ≤ c) (hcc : c ≤ c') (hu : 812 * nu ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ phiNu c' u - phiNu c u ∧ phiNu c' u - phiNu c u ≤ u * (c' - c) := by
  sorry

/-- **Lemma Lip**, fixed `ĉ`, on `c ≥ 2` (PHASE1B-v2 §8.2, first case). -/
theorem PhiPlus_lip_ge_two (c c' chat u : ℝ) (hc : 2 ≤ c) (hcc : c ≤ c') (hchat : 0 ≤ chat)
    (hu : 812 * nu ≤ u) (hu1 : u ≤ 1 / 2) :
    PhiPlus c' chat u - PhiPlus c chat u ≤ u * (c' - c) := by
  sorry

/-! ## The obligation (PHASE1B-v2 §8.3) -/

/-- `E_{V∼Λ^{N+64}}[Φ⁺(c(V), ĉ(V), u)]`: the initial state completed by `N + 64` uniform kept views. -/
noncomputable def oblExp (N : ℕ) (u : ℝ) : ℝ≥0∞ :=
  viewsAvg (N + 64)
    (fun W => ENNReal.ofReal (PhiPlus (HState.init.complete W).cR (HState.init.complete W).cHat u)) 0

/-- **(OBL)** (PHASE1B-v2 §8.3, SELECTION §5): `E_{Λ^{N+64}}[Φ⁺(c, ĉ, u)] ≤ 2u(1 − 2^-110)` for `u ∈ [812ν, ½)`. -/
def OBL (N : ℕ) : Prop :=
  ∀ u : ℝ, 812 * nu ≤ u → u < 1 / 2 → oblExp N u ≤ ENNReal.ofReal (2 * u * (1 - (1 / 2) ^ 110))

end leanSphincs.V2
