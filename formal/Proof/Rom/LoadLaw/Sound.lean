module

public import Proof.Rom.LoadLaw.Phi
public import Proof.Rom.Lib.PoissonTail
public import Mathlib.Analysis.Real.Pi.Bounds
public import Proof.Rom.LoadLaw.Check.Auto
public import Proof.Rom.LoadLaw.Check.Std
public import Proof.Rom.LoadLaw.LawAssemble
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

/-!
# Soundness of the checker: the numeric obligation from a passing certificate

`check_sound`: a certificate `c` with `check s c = true` proves `OBL signatureLimit` for the key whose kept
instances (`2^b`) and signature limit (`N`) are the statement's; `obl_auto` and `obl_std` apply it to the two
certificates of `Proof/Rom/LoadLaw/Check/`. With `Λ = N_sig + dP`, `p = p_up` (`pUp`) and `φ₀ = φ(0)`, it rests on four
facts:
- **(Law)** (`LawHolds`, from `law_sound`): for every bounded nondecreasing `φ` that is `u`-Lipschitz on `[0, ∞)`,
  the Poissonized expectation `E_Pois[φ(c(V))] = E_{T∼Pois(Λ)} E_{Λ^T}[φ(c(V))]` (`poisViewsAvg`) is at most
  `Σ_i q_i φ(a_i) + u T₁`;
- **(Tail)** (`pUp_sound`): `P(Pois(Λ) ≤ N_sig − 1) ≤ p_up`;
- **(DP)** (`depoisson_floor`): `E_{Λ^{N_sig}}[φ(c(V))] ≤ (E_Pois[φ(c(V))] − p φ(0))/(1 − p)` for every
  nondecreasing `φ` with values in `[0, 1]`. Its ingredients: the expectation over `n` uniform views is
  nondecreasing in `n` (`viewsAvg_mono_n`), a lower bound of the integrand bounds it at every `n`
  (`const_le_viewsAvg`), and appending views does not lower `c` (`cR_complete_le`);
- **(Check)** (`intervalsOk_sound`): `F(u) − p φ₀(u) ≤ (1 − p)·2u(1 − 2^-110)` on `[812ν, ½]`, with
  `F(u) = Σ_k Q_k φ_ε(top_k, u) + u T₁` and the floor `φ₀(u) = φ_ν(0, u)`. It rests on the fixed-point bounds
  `phiUp_ge` and `dphiUp_ge`, on the lower bound `phi0Lo_le` of the floor, on `phi0_floor_le` (the floor with the
  `ν` slot at `0` is below `φ₀`) and on `PhiPlusAt_zero_mono_u` (that lowered floor is nondecreasing in `u`).

`check_sound` chains them at a fixed `u ∈ [812ν, ½)`. At the initial state completed by `N + 64` uniform views,
`ĉ ≤ 17c` (`coverHat_le_flagFree`), so `Φ⁺(c, ĉ, u) ≤ φ_ν(c, u)` (`PhiPlusAt_mono`). Then (DP), with `p = p_up` by
(Tail), and (Law) apply to `φ = φ_ν(·, u)`, which has values in `[0, 1]` (`PhiPlusAt_mem`) and is nondecreasing and
`u`-Lipschitz (`phiNu_lip`). At each atom `ν` is raised to `ε = 2^-120` (`PhiPlusAt_mono_e`), the atoms move up to the cell tops
(`cellsDominate_sound`), and (Check) closes the bound.

`intervalsOk_sound` is the one part of the numeric argument that is a proof over all real `u`; every other check
is a finite computation that the kernel runs (`decide +kernel`) in `Proof/Rom/LoadLaw/Check/`.
-/

open ENNReal NNReal

namespace leanSphincs.Rom

variable [Params]

open LoadLaw Base.Domination

/-! ## The fixed-point bounds of `φ_ε`

`fxR`, `expUp_ge` and `expDn_le` are in `Proof/Rom/LoadLaw/Round.lean`; the pieces of `phiUp` and `dphiUp` and the
slope bound `PhiPlusAt_le_slope` are in `Proof/Rom/LoadLaw/Phi.lean`. -/

/-- `phiUp` is an upper bound for `φ_ε` on `u ∈ [0, 1]`: `S⁻` and `h` are rounded down, the product
down, and the truncated subtraction only raises the result. -/
theorem phiUp_ge (c u : ℕ) (hu : u ≤ Fx) : phiEps (fxR c) (fxR u) ≤ fxR (phiUp c u) := by
  have hS0 := SminusAt_nonneg epsCert (fxR c) (fxR_le_one hu)
  have hprod : fxR (mulDn (sminusDn c u) (Fx + hDn c u)) ≤
      SminusAt epsCert (fxR c) (fxR u) * (1 + hAt epsCert (fxR c) (17 * fxR c) (fxR u)) := by
    refine (fxR_mulDn_le _ _).trans ?_
    rw [fxR_add, fxR_Fx]
    exact mul_le_mul (fxR_sminusDn_le c u hu) (by linarith [fxR_hDn_le c u])
      (by linarith [fxR_nonneg (hDn c u)]) hS0
  have hsub := sub_le_fxR_sub Fx (mulDn (sminusDn c u) (Fx + hDn c u))
  rw [fxR_Fx] at hsub
  unfold phiEps PhiPlusAt phiUp
  linarith

/-- `dphiUp` bounds the `u`-slope of `φ_ε` on `[u₀, u₁]`: the slope bound `PhiPlusAt_le_slope`
with `−P′(u₀)`, `−D′(u₀)` and `h(u₁)` rounded up and the gain term `S⁻(u₁)h′(u₁)` rounded down. -/
theorem dphiUp_ge (c u0 u1 : ℕ) (h01 : u0 ≤ u1) (hu1 : u1 ≤ Fx) (u : ℝ) (hu0 : fxR u0 ≤ u) (hu : u ≤ fxR u1) :
    phiEps (fxR c) u ≤ phiEps (fxR c) (fxR u0) + (u - fxR u0) * fxR (dphiUp c u0 u1) := by
  have hε : 0 ≤ epsCert := by unfold epsCert; positivity
  have hslope := PhiPlusAt_le_slope (chat := 17 * fxR c) hε (fxR_nonneg c) (fxR_nonneg u0) hu0 hu
    (fxR_le_one hu1) (fxR_gainTerm_le c u1 hu1)
  refine hslope.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hu0)))
  unfold dphiUp
  dsimp only
  refine le_trans ?_ (sub_le_fxR_sub _ _)
  refine sub_le_sub_right (le_trans ?_ (le_fxR_mulUp _ _)) _
  rw [fxR_max, fxR_add, fxR_Fx]
  have hh0 := hAt_nonneg epsCert (fxR c) (17 * fxR c) (fxR_nonneg u1)
  exact mul_le_mul (max_le_max (le_fxR_negP u0 (h01.trans hu1)) (le_fxR_negD c u0))
    (by linarith [le_fxR_hUp c u1]) (by linarith) ((fxR_nonneg _).trans (le_max_right _ _))

/-! ## The floor `φ₀` -/

/-- **Lowering the `ν` slot lowers the floor**: `φ₀⁽⁰⁾(u) = Φ⁺₀(0, 0, u) ≤ φ₀(u) = φ_ν(0, u)` (`PhiPlusAt_mono_e`
from `0` to `ν`, with `ĉ = 0`). -/
theorem phi0_floor_le (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) : PhiPlusAt 0 0 0 u ≤ phiNu 0 u := by
  have h := PhiPlusAt_mono_e 0 nu 0 0 u le_rfl nu_pos.le le_rfl le_rfl hu hu1
  simpa [phiNu, PhiPlus] using h

/-- `φ₀⁽⁰⁾(u) = Φ⁺₀(0, 0, u) = 1 − (1 − u)e^{−u}(1 + (1/1261)(1 − e^{−1261u/2}))` for `u ≥ 0` (`S⁻ = P`,
`κ = ½`, `m = 1/1261`). -/
theorem PhiPlusAt_zero_eq (u : ℝ) (hu : 0 ≤ u) :
    PhiPlusAt 0 0 0 u = 1 - (1 - u) * Real.exp (-u) * (1 + 1 / 1261 * (1 - Real.exp (-(1261 / 2 * u)))) := by
  have hP : PAt 0 u ≤ DAt 0 0 u := by
    unfold PAt DAt
    simp only [add_zero, one_mul, zero_mul, neg_zero, Real.exp_zero]
    calc (1 - u) * Real.exp (-u) ≤ 1 * 1 :=
          mul_le_mul (by linarith) (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hk : kappaAt 0 0 = 1 / 2 := by unfold kappaAt; norm_num
  have hm : mAt 0 0 0 = 1 / 1261 := by unfold mAt; rw [hk]; norm_num
  unfold PhiPlusAt SminusAt hAt
  rw [min_eq_left hP, hm, hk]
  unfold PAt
  norm_num

/-- **The lowered floor is nondecreasing**: `u ↦ φ₀⁽⁰⁾(u)` is nondecreasing on `[0, 1]`. With `δ = u′ − u`:
`(1 − u′)e^{−u′} ≤ (1 − u)e^{−u}e^{−2δ}`, `h₀(u′) ≤ h₀(u) + δ/2`, and `e^{−2δ}(1 + h₀ + δ/2) ≤ 1 + h₀`.
(`PhiPlusAt_mono_u` needs `u ≥ 6e > 0`, so it does not apply with the `ν` slot at `0`.) -/
theorem PhiPlusAt_zero_mono_u (u u' : ℝ) (hu : 0 ≤ u) (huu : u ≤ u') (hu' : u' ≤ 1) :
    PhiPlusAt 0 0 0 u ≤ PhiPlusAt 0 0 0 u' := by
  rw [PhiPlusAt_zero_eq u hu, PhiPlusAt_zero_eq u' (hu.trans huu)]
  set δ := u' - u with hδ
  have hδ0 : 0 ≤ δ := by linarith
  set h := 1 / 1261 * (1 - Real.exp (-(1261 / 2 * u))) with hh
  set h' := 1 / 1261 * (1 - Real.exp (-(1261 / 2 * u'))) with hh'
  have hh0 : 0 ≤ h := by
    have : Real.exp (-(1261 / 2 * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    rw [hh]; nlinarith
  have hh'0 : 0 ≤ h' := by
    have : Real.exp (-(1261 / 2 * u')) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    rw [hh']; nlinarith
  -- `h' ≤ h + δ/2`
  have hstep : h' ≤ h + δ / 2 := by
    have e1 : Real.exp (-(1261 / 2 * u')) = Real.exp (-(1261 / 2 * u)) * Real.exp (-(1261 / 2 * δ)) := by
      rw [← Real.exp_add]; congr 1; rw [hδ]; ring
    have e2 : 1 - 1261 / 2 * δ ≤ Real.exp (-(1261 / 2 * δ)) := by
      have := Real.add_one_le_exp (-(1261 / 2 * δ)); linarith
    have e3 : Real.exp (-(1261 / 2 * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have e4 : 0 ≤ Real.exp (-(1261 / 2 * u)) := (Real.exp_pos _).le
    rw [hh, hh', e1]
    nlinarith [mul_le_mul_of_nonneg_left e2 e4]
  -- `(1 − u′) e^{−u′} ≤ (1 − u) e^{−u} e^{−2δ}`
  have hPu : (1 - u') * Real.exp (-u') ≤ (1 - u) * Real.exp (-u) * Real.exp (-(2 * δ)) := by
    have e1 : Real.exp (-u) * Real.exp (-(2 * δ)) = Real.exp (-u') * Real.exp (-δ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hδ]; ring
    have e2 : 1 - δ ≤ Real.exp (-δ) := by have := Real.add_one_le_exp (-δ); linarith
    have e3 : 0 < Real.exp (-u') := Real.exp_pos _
    rw [mul_assoc, e1]
    have : 1 - u' ≤ (1 - u) * Real.exp (-δ) := by
      have hu1 : 0 ≤ 1 - u := by linarith
      nlinarith [mul_le_mul_of_nonneg_left e2 hu1]
    nlinarith [mul_le_mul_of_nonneg_right this e3.le]
  -- `e^{−2δ}(1 + h + δ/2) ≤ 1 + h`
  have hexp : Real.exp (-(2 * δ)) * (1 + h + δ / 2) ≤ 1 + h := by
    have e1 : 1 + δ / 2 ≤ Real.exp (δ / 2) := by have := Real.add_one_le_exp (δ / 2); linarith
    have e2 : Real.exp (-(2 * δ)) * Real.exp (δ / 2) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
    have e3 : 0 < Real.exp (-(2 * δ)) := Real.exp_pos _
    have : 1 + h + δ / 2 ≤ (1 + h) * Real.exp (δ / 2) := by nlinarith
    calc Real.exp (-(2 * δ)) * (1 + h + δ / 2) ≤ Real.exp (-(2 * δ)) * ((1 + h) * Real.exp (δ / 2)) :=
          mul_le_mul_of_nonneg_left this e3.le
      _ = (1 + h) * (Real.exp (-(2 * δ)) * Real.exp (δ / 2)) := by ring
      _ ≤ (1 + h) * 1 := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = 1 + h := mul_one _
  have hP0 : 0 ≤ (1 - u') * Real.exp (-u') := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hPu0 : 0 ≤ (1 - u) * Real.exp (-u) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have key : (1 - u') * Real.exp (-u') * (1 + h') ≤ (1 - u) * Real.exp (-u) * (1 + h) :=
    calc (1 - u') * Real.exp (-u') * (1 + h') ≤ (1 - u') * Real.exp (-u') * (1 + h + δ / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hP0
      _ ≤ (1 - u) * Real.exp (-u) * Real.exp (-(2 * δ)) * (1 + h + δ / 2) :=
          mul_le_mul_of_nonneg_right hPu (by linarith)
      _ = (1 - u) * Real.exp (-u) * (Real.exp (-(2 * δ)) * (1 + h + δ / 2)) := by ring
      _ ≤ (1 - u) * Real.exp (-u) * (1 + h) := mul_le_mul_of_nonneg_left hexp hPu0
  linarith

/-- **The floor's lower bound**: `φ₀_lo(u) ≤ φ₀⁽⁰⁾(u) = Φ⁺₀(0, 0, u)` on `[0, 1]`; every rounding of `phi0Lo` goes
down. -/
theorem phi0Lo_le (u : ℕ) (hu : u ≤ Fx) : fxR (phi0Lo u) ≤ PhiPlusAt 0 0 0 (fxR u) := by
  have hu1 := fxR_le_one hu
  have hu0 := fxR_nonneg u
  have hmem := (PhiPlusAt_mem 0 0 0 (fxR u) le_rfl le_rfl le_rfl hu0 hu1).1
  rw [PhiPlusAt_zero_eq _ hu0] at hmem ⊢
  -- `S_up ≥ (1 − u)e^{−u}`
  have hS : (1 - fxR u) * Real.exp (-fxR u) ≤ fxR (mulUp (Fx - u) (expNegUp u)) := by
    refine le_trans ?_ (le_fxR_mulUp _ _)
    rw [fxR_sub hu, fxR_Fx]
    exact mul_le_mul_of_nonneg_left (le_fxR_expNegUp u) (by linarith)
  -- `g_up ≥ h₀(u) = (1/1261)(1 − e^{−1261u/2})`
  have hm : (1 : ℝ) / 1261 ≤ fxR m0Up := by
    have := le_fxR_ceilDiv Fx (k := 1261) (by norm_num)
    rw [show Fx + 1261 - 1 = Fx + 1260 by omega, fxR_Fx] at this
    unfold m0Up
    exact_mod_cast this
  have hg : 1 / 1261 * (1 - Real.exp (-(1261 / 2 * fxR u))) ≤
      fxR (mulUp m0Up (Fx - expNegDn (divUp (mulUp (Fx / 2) u) m0Up))) := by
    have := le_fxR_gainUp (u := u) (by norm_num) hm (by norm_num) fxR_Fx_div_two.ge
    unfold gain at this
    rwa [show (1 : ℝ) / 2 / (1 / 1261) = 1261 / 2 by norm_num] at this
  have hh0 : 0 ≤ 1 / 1261 * (1 - Real.exp (-(1261 / 2 * fxR u))) :=
    mul_nonneg (by norm_num) (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
  have hP0 : 0 ≤ (1 - fxR u) * Real.exp (-fxR u) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hprod := mul_le_mul hS (add_le_add (le_refl (1 : ℝ)) hg) (by linarith) (hP0.trans hS)
  have hup := le_fxR_mulUp (mulUp (Fx - u) (expNegUp u))
    (Fx + mulUp m0Up (Fx - expNegDn (divUp (mulUp (Fx / 2) u) m0Up)))
  rw [fxR_add, fxR_Fx] at hup
  unfold phi0Lo
  dsimp only
  refine fxR_sub_le ?_ hmem
  rw [fxR_Fx]
  linarith

/-! ## The floor de-Poissonization -/

/-- The Poisson weight `P(Pois(Λ) = n) = e^{−Λ} Λ^n / n!`. -/
noncomputable def poisWt (Λ : ℝ≥0) (n : ℕ) : ℝ := Real.exp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / n.factorial

theorem poisWt_nonneg (Λ : ℝ≥0) (n : ℕ) : 0 ≤ poisWt Λ n := by
  unfold poisWt
  positivity

theorem tsum_ofReal_poisWt (Λ : ℝ≥0) : ∑' n, ENNReal.ofReal (poisWt Λ n) = 1 := by
  have h := ProbabilityTheory.hasSum_one_poissonMeasure Λ
  unfold poisWt
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable, h.tsum_eq, ENNReal.ofReal_one]

/-- `E_{T∼Pois(Λ)} E_{V∼Λ^T}[F(V)]`: given `T = n`, the views are `n` independent uniform kept
views. -/
noncomputable def poisViewsAvg (Λ : ℝ≥0) (F : Multiset Addition → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (poisWt Λ n) * viewsAvg n F 0

/-- `W ↦ φ(c(init ⊕ W))` in `ℝ≥0∞`, the functional of (Law) and (DP). -/
noncomputable def cObs (φ : ℝ → ℝ) (W : Multiset Addition) : ℝ≥0∞ :=
  ENNReal.ofReal (φ (HState.init.complete W).cR)

/-- Appending to a completion moves up in `⪯`: `σ ⊕ W ⪯ σ ⊕ (W + W′)`. -/
theorem HState.complete_le_complete_add (σ : HState) (W W' : Multiset Addition) :
    (σ.complete W).Le (σ.complete (W + W')) where
  probes := rfl
  views := by
    simp only [HState.complete, Multiset.add_bind, ← add_assoc]
    exact Multiset.le_add_right _ _
  pending := by
    simp only [HState.complete, Multiset.add_bind, ← add_assoc]
    exact Multiset.le_add_right _ _
  skH := subset_rfl
  pre := subset_rfl
  labH := subset_rfl
  depth := fun _ => Or.inr rfl
  mark := fun _ => subset_rfl
  tickets := le_rfl
  bad := id

theorem cR_nonneg (σ : HState) : 0 ≤ σ.cR := div_nonneg (coverC_le_coverHat σ).1 nu_pos.le

/-- Appending views does not lower `c` (`coverC_mono`). -/
theorem cR_complete_le (W W' : Multiset Addition) :
    (HState.init.complete W).cR ≤ (HState.init.complete (W + W')).cR :=
  div_le_div_of_nonneg_right (coverC_mono (HState.complete_le_complete_add _ W W')) nu_pos.le

/-- `viewsAvg` of a function that grows with one more uniform view grows with it. -/
theorem viewsAvg_le_add {F : Multiset Addition → ℝ≥0∞} (hF : ∀ W v, F W ≤ F (W + {Addition.uniform v}))
    (n : ℕ) (d : Multiset Addition) (v : View) : viewsAvg n F d ≤ viewsAvg n F (d + {Addition.uniform v}) := by
  induction n generalizing d with
  | zero => exact hF d v
  | succ n ih =>
    refine freshAvg_mono _ fun w _ => ?_
    calc viewsAvg n F (d + {Addition.uniform w})
        ≤ viewsAvg n F (d + {Addition.uniform w} + {Addition.uniform v}) := ih _
      _ = viewsAvg n F (d + {Addition.uniform v} + {Addition.uniform w}) := by rw [add_right_comm]

/-- For `F` nondecreasing under one more uniform view, `n ↦ E_{Λ^n}[F]` is
nondecreasing (couple `V_{n+1} = (V_n, v_{n+1})`). -/
theorem viewsAvg_mono_n {F : Multiset Addition → ℝ≥0∞} (hF : ∀ W v, F W ≤ F (W + {Addition.uniform v}))
    (d : Multiset Addition) : Monotone fun n => viewsAvg n F d := by
  refine monotone_nat_of_le_succ fun n => ?_
  calc viewsAvg n F d = freshAvg (Finset.univ : Finset View) fun _ => viewsAvg n F d :=
        (freshAvg_const _ Finset.univ_nonempty _).symm
    _ ≤ freshAvg (Finset.univ : Finset View) fun v => viewsAvg n F (d + {Addition.uniform v}) :=
        freshAvg_mono _ fun v _ => viewsAvg_le_add hF n d v
    _ = viewsAvg (n + 1) F d := rfl

/-- A lower bound of `F` bounds `E_{Λ^n}[F]` for every `n ≥ 0`. -/
theorem const_le_viewsAvg {F : Multiset Addition → ℝ≥0∞} {a : ℝ≥0∞} (h : ∀ W, a ≤ F W) (n : ℕ)
    (d : Multiset Addition) : a ≤ viewsAvg n F d := by
  induction n generalizing d with
  | zero => exact h d
  | succ n ih =>
    calc a = freshAvg (Finset.univ : Finset View) fun _ => a := (freshAvg_const _ Finset.univ_nonempty _).symm
      _ ≤ _ := freshAvg_mono _ fun v _ => ih _

/-- An upper bound of `F` bounds `E_{Λ^n}[F]`. -/
theorem viewsAvg_le_const {F : Multiset Addition → ℝ≥0∞} {a : ℝ≥0∞} (h : ∀ W, F W ≤ a) (n : ℕ)
    (d : Multiset Addition) : viewsAvg n F d ≤ a := by
  induction n generalizing d with
  | zero => exact h d
  | succ n ih =>
    calc viewsAvg (n + 1) F d ≤ freshAvg (Finset.univ : Finset View) fun _ => a := freshAvg_mono _ fun v _ => ih _
      _ = a := freshAvg_const _ Finset.univ_nonempty _

/-- **The floor de-Poissonization**: for `φ` nondecreasing on `[0, ∞)` with values
in `[0, 1]`, and `P(Pois(Λ) ≤ n − 1) ≤ p < 1`,
`E_{Λ^n}[φ(c(V))] ≤ (E_Pois(Λ)[φ(c(V))] − p φ(0))/(1 − p)`. From `E_Pois ≥ P(T < n)φ(0) + P(T ≥ n)E_{Λ^n}`
(`const_le_viewsAvg` below `n`, `viewsAvg_mono_n` from `n` on), and `(p − P(T < n))(E_{Λ^n} − φ(0)) ≥ 0`. -/
theorem depoisson_floor (Λ : ℝ≥0) (n : ℕ) (φ : ℝ → ℝ) (h01 : ∀ c, 0 ≤ c → 0 ≤ φ c ∧ φ c ≤ 1)
    (hmono : ∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c') (p : ℝ) (hp : ∑ j ∈ Finset.range n, poisWt Λ j ≤ p)
    (hp1 : p < 1) :
    viewsAvg n (cObs φ) 0 ≤ ENNReal.ofReal (((poisViewsAvg Λ (cObs φ)).toReal - p * φ 0) / (1 - p)) := by
  set e : ℕ → ℝ≥0∞ := fun j => viewsAvg j (cObs φ) 0 with he
  set w : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (poisWt Λ j) with hw
  set f0 : ℝ≥0∞ := ENNReal.ofReal (φ 0) with hf0
  set q : ℝ≥0∞ := ∑ j ∈ Finset.range n, w j with hq
  have hp0 : 0 ≤ p := (Finset.sum_nonneg fun j _ => poisWt_nonneg Λ j).trans hp
  -- the floor `φ(0)`, monotonicity in the number of views, and the bound `≤ 1`
  have hF : ∀ j, f0 ≤ e j := fun j => const_le_viewsAvg (fun W => ENNReal.ofReal_le_ofReal
    (hmono 0 _ le_rfl (cR_nonneg _))) j 0
  have hM : Monotone e := viewsAvg_mono_n (fun W v => ENNReal.ofReal_le_ofReal
    (hmono _ _ (cR_nonneg _) (cR_complete_le W {Addition.uniform v}))) 0
  have he1 : ∀ j, e j ≤ 1 := fun j => viewsAvg_le_const (fun W => ENNReal.ofReal_le_one.2 (h01 _ (cR_nonneg _)).2) j 0
  -- `E_Pois ≥ q f0 + (1 − q) e_n`
  have hw1 : q + ∑' j, w (j + n) = 1 := by
    rw [hq, CompleteLattice.summable.sum_add_tsum_nat_add', hw, tsum_ofReal_poisWt]
  have hqP : q ≤ ENNReal.ofReal p := by
    rw [hq, hw, ← ENNReal.ofReal_sum_of_nonneg fun j _ => poisWt_nonneg Λ j]
    exact ENNReal.ofReal_le_ofReal hp
  have hP1 : ENNReal.ofReal p ≤ 1 := ENNReal.ofReal_le_one.2 hp1.le
  have hq1 : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hqP.trans hP1)
  have htail : ∑' j, w (j + n) = 1 - q := by
    rw [← hw1, ENNReal.add_sub_cancel_left hq1]
  have hE : q * f0 + (1 - q) * e n ≤ poisViewsAvg Λ (cObs φ) := by
    rw [poisViewsAvg, ← CompleteLattice.summable.sum_add_tsum_nat_add' (k := n), hq, Finset.sum_mul, ← htail,
      ← ENNReal.tsum_mul_right]
    exact add_le_add (Finset.sum_le_sum fun j _ => mul_le_mul_right (hF j) _)
      (tsum_le_tsum fun j => mul_le_mul_right (hM (Nat.le_add_left n j)) _)
  -- `(1 − p) e_n + p f0 ≤ q f0 + (1 − q) e_n`
  have hmix : ENNReal.ofReal (1 - p) * e n + ENNReal.ofReal p * f0 ≤ poisViewsAvg Λ (cObs φ) := by
    refine le_trans ?_ hE
    have h1 : ENNReal.ofReal (1 - p) = 1 - ENNReal.ofReal p := by
      rw [ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]
    have h2 : ENNReal.ofReal p = q + (ENNReal.ofReal p - q) := (add_tsub_cancel_of_le hqP).symm
    have h3 : 1 - q = (1 - ENNReal.ofReal p) + (ENNReal.ofReal p - q) := (tsub_add_tsub_cancel hP1 hqP).symm
    calc ENNReal.ofReal (1 - p) * e n + ENNReal.ofReal p * f0
        = (1 - ENNReal.ofReal p) * e n + (q * f0 + (ENNReal.ofReal p - q) * f0) := by
          rw [h1, ← add_mul, ← h2]
      _ ≤ (1 - ENNReal.ofReal p) * e n + (q * f0 + (ENNReal.ofReal p - q) * e n) :=
          add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right (hF n) _))
      _ = q * f0 + (1 - q) * e n := by rw [h3, add_mul]; ring
  -- to `ℝ`
  have hEt : poisViewsAvg Λ (cObs φ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc poisViewsAvg Λ (cObs φ) ≤ ∑' j, w j * 1 := tsum_le_tsum fun j => mul_le_mul_right (he1 j) _
      _ = 1 := by simp only [mul_one, hw, tsum_ofReal_poisWt]
  have hen : e n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (he1 n)
  have hφ0 := (h01 0 le_rfl).1
  have hreal := ENNReal.toReal_mono hEt hmix
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hen)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hφ0] at hreal
  show e n ≤ _
  rw [← ENNReal.ofReal_toReal hen]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-! ## The facts the checker certifies -/

/-- **(Law)**: for every `u ≥ 0` and every `φ` on `[0, ∞)` with
values in `[0, 1]`, nondecreasing and `u`-Lipschitz, the expectation of `φ(c(V))` over `T ∼ Pois(Λ)` uniform kept
views is at most `Σ_i q_i φ(a_i) + u T₁`. -/
def LawHolds (Λ : ℝ≥0) (atoms : List (ℕ × ℕ)) (T1 : ℕ) : Prop :=
  ∀ (u : ℝ) (φ : ℝ → ℝ), 0 ≤ u →
    (∀ c, 0 ≤ c → 0 ≤ φ c ∧ φ c ≤ 1) →
    (∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c' ∧ φ c' - φ c ≤ u * (c' - c)) →
    poisViewsAvg Λ (cObs φ) ≤ ENNReal.ofReal ((atoms.map fun a => fxR a.2 * φ (fxR a.1)).sum + u * fxR T1)

/-- **The load law**: a law that passes `lawOk` satisfies (Law) at `Λ = N_sig + dP`, for the key whose kept
instances are the statement's (`lawHolds_of_lawOk`, `Proof/Rom/LoadLaw/LawAssemble.lean`: the exact collision classes,
the Chernoff bound of the low loads, the Poisson tables of the exact and high blocks, and the first moment of the
heavy loads and of the truncated tails). -/
theorem law_sound (s : Statement) (d : LawData) (atoms : List (ℕ × ℕ)) (T1 : ℕ)
    (hs : statementOk s = true) (hlaw : lawOk s d atoms T1 = true)
    (hb : subtreeHeight = s.b) (hH : totalHeight = 28) (hk : forsTrees = 16)
    (ha : forsHeight = 10) :
    LawHolds ((s.Nsig + s.dP : ℕ) : ℝ≥0) atoms T1 :=
  fun u φ hu h01 hφ => lawHolds_of_lawOk s d atoms T1 hs hlaw hb hH hk ha u φ hu h01 hφ

/-- **(Tail)**: `P(Pois(Λ) ≤ N_sig − 1) ≤ p_up` at `Λ = N_sig + dP` (Robbins'
Stirling bound at `k = N_sig − 1`, `k − Λ + k ln(Λ/k) ≤ −k(z_k²/2 − z_k³/3)`, the geometric tail `Λ/(Λ − k)`, and the
roundings of `pUp`). -/
theorem pUp_sound (s : Statement) (_hs : statementOk s = true) (hp : pUpOk s = true) :
    ∑ j ∈ Finset.range s.Nsig, poisWt ((s.Nsig + s.dP : ℕ) : ℝ≥0) j ≤ fxR (pUp s) := by
  simp only [pUpOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨h23, -⟩ := hp
  rcases Nat.eq_zero_or_pos s.Nsig with hN0 | hN0
  · rw [hN0, Finset.sum_range_zero]
    exact fxR_nonneg _
  obtain ⟨k, hN⟩ : ∃ k, s.Nsig = k + 1 := ⟨s.Nsig - 1, by omega⟩
  have e1 : s.Nsig - 1 = k := by omega
  have e2 : s.Nsig + s.dP - k = s.dP + 1 := by omega
  rw [e1, e2] at h23
  have hk : 0 < k := by omega
  have hpU : pUp s = mulUp (divUp (expNegUp (robbinsExpoDn k (s.dP + 1)))
      (Nat.sqrt (628 * k * 2 ^ 256 / 100))) (((s.Nsig + s.dP) * Fx + (s.dP + 1) - 1) / (s.dP + 1)) := by
    simp only [pUp, e1, e2]
  rw [hpU]
  set d := s.dP + 1 with hd
  set S := Nat.sqrt (628 * k * 2 ^ 256 / 100) with hSdef
  have hK : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hD : (0 : ℝ) < d := by positivity
  have hΛ : ((s.Nsig + s.dP : ℕ) : ℝ) = k + d := by
    rw [hd, hN]
    push_cast
    ring
  -- the geometric tail and Stirling
  have htail : ∑ j ∈ Finset.range s.Nsig, poisWt ((s.Nsig + s.dP : ℕ) : ℝ≥0) j ≤
      Real.exp (-(k * ((d / k) ^ 2 / 2 - (d / k) ^ 3 / 3))) / √(2 * Real.pi * k) * ((k + d) / d) := by
    simp only [poisWt, NNReal.coe_natCast, hΛ]
    rw [hN]
    refine (sum_poisson_le k (by linarith)).trans ?_
    rw [show (k : ℝ) + d - k = d by ring]
    exact mul_le_mul_of_nonneg_right (poisson_pmf_le hk hD.le) (by positivity)
  -- the Robbins exponent, rounded down
  have hR : fxR (robbinsExpoDn k d) ≤ k * ((d / k) ^ 2 / 2 - (d / k) ^ 3 / 3) := by
    have h3 : 2 * d ^ 3 ≤ 3 * d ^ 2 * k := by
      calc 2 * d ^ 3 = 2 * d * d ^ 2 := by ring
        _ ≤ 3 * k * d ^ 2 := Nat.mul_le_mul_right _ h23
        _ = 3 * d ^ 2 * k := by ring
    unfold robbinsExpoDn
    refine (fxR_div_le _ _).trans (le_of_eq ?_)
    rw [fxR_natMul, fxR_Fx, Nat.cast_sub h3]
    push_cast
    field_simp
    ring
  have hE : Real.exp (-(k * ((d / k) ^ 2 / 2 - (d / k) ^ 3 / 3))) ≤ fxR (expNegUp (robbinsExpoDn k d)) :=
    (Real.exp_le_exp.2 (neg_le_neg hR)).trans (le_fxR_expNegUp _)
  -- `√(6.28 k)`, rounded down
  have hS0 : 0 < S := Nat.sqrt_pos.2 (Nat.div_pos
    ((by norm_num : 100 ≤ 628 * 1 * 2 ^ 256).trans (by gcongr; exact hk)) (by norm_num))
  have hSle : fxR S ≤ √(2 * Real.pi * k) := by
    have hsq : ((S : ℕ) : ℝ) ^ 2 ≤ 628 * k * 2 ^ 256 / 100 := by
      have h := Nat.cast_le (α := ℝ) |>.2 (Nat.sqrt_le' (628 * k * 2 ^ 256 / 100))
      push_cast at h
      exact h.trans (by exact_mod_cast Nat.cast_div_le)
    rw [Real.le_sqrt (fxR_nonneg _) (by positivity)]
    unfold fxR
    rw [div_pow, ← pow_mul, div_le_iff₀ (by positivity), show 128 * 2 = 256 by norm_num]
    have hpi : (628 : ℝ) / 100 * (k * 2 ^ 256) ≤ 2 * Real.pi * (k * 2 ^ 256) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d2]) (by positivity)
    linarith
  have hdiv : Real.exp (-(k * ((d / k) ^ 2 / 2 - (d / k) ^ 3 / 3))) / √(2 * Real.pi * k) ≤
      fxR (divUp (expNegUp (robbinsExpoDn k d)) S) :=
    (div_le_div₀ (fxR_nonneg _) hE (div_pos (Nat.cast_pos.2 hS0) (by positivity)) hSle).trans
      (le_fxR_divUp _ hS0)
  -- `Λ/d`, rounded up
  have hceil : (k + d) / d ≤ fxR (((s.Nsig + s.dP) * Fx + d - 1) / d) := by
    have h := le_fxR_ceilDiv ((s.Nsig + s.dP) * Fx) (k := d) (by omega)
    rwa [fxR_natMul, fxR_Fx, mul_one, hΛ] at h
  refine htail.trans ((mul_le_mul hdiv hceil (by positivity) (fxR_nonneg _)).trans (le_fxR_mulUp _ _))

/-- The domination walk is sound: if `dominate` accepts with the head cell `(t, Q)` already holding mass `acc ≤ Q`,
then the atoms' `Σ q φ(a)` is at most `(Q − acc)φ(t) + Σ_{rest} Q′φ(t′)`. -/
theorem dominate_sound {G : ℕ} (hG : G ≤ 128) {φ : ℝ → ℝ} (hφ : ∀ c, 0 ≤ c → 0 ≤ φ c)
    (hmono : ∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c') :
    ∀ (f : ℕ) (atoms : List (ℕ × ℕ)) (t Q : ℕ) (cs : List (ℕ × ℕ)) (acc : ℕ),
      dominate G f atoms ((t, Q) :: cs) acc = true → acc ≤ Q →
      (atoms.map fun a => fxR a.2 * φ (fxR a.1)).sum ≤
        (fxR Q - fxR acc) * φ (t / 2 ^ G) + (cs.map fun c => fxR c.2 * φ (c.1 / 2 ^ G)).sum
  | 0, _, _, _, _, _, h, _ => by simp [dominate] at h
  | f + 1, [], t, Q, cs, acc, _, hacc => by
    have hcs : 0 ≤ (cs.map fun c => fxR c.2 * φ (c.1 / 2 ^ G)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (fxR_nonneg _) (hφ _ (by positivity))
    simp only [List.map_nil, List.sum_nil]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 (fxR_le_fxR hacc)) (hφ _ (by positivity))) hcs
  | f + 1, (a, q) :: as, t, Q, cs, acc, h, hacc => by
    simp only [dominate] at h
    split_ifs at h with hat
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := dominate_sound hG hφ hmono f as t Q cs (acc + q) h.2 h.1
      rw [fxR_add] at ih
      have hφa : φ (fxR a) ≤ φ (t / 2 ^ G) :=
        hmono _ _ (fxR_nonneg a) ((fxR_le_fxR hat).trans (fxR_mul_pow hG t).le)
      simp only [List.map_cons, List.sum_cons]
      nlinarith [mul_le_mul_of_nonneg_left hφa (fxR_nonneg q)]
    · cases cs with
      | nil => cases f <;> simp [dominate] at h
      | cons c cs' =>
        obtain ⟨t', Q'⟩ := c
        have ih := dominate_sound hG hφ hmono f ((a, q) :: as) t' Q' cs' 0 h (Nat.zero_le _)
        rw [fxR_zero, sub_zero] at ih
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        nlinarith [mul_nonneg (sub_nonneg.2 (fxR_le_fxR hacc)) (hφ ((t : ℝ) / 2 ^ G) (by positivity))]

/-- **Cells**: if the atoms are dominated by the cells, then for every nonnegative nondecreasing
`φ`, `Σ_i q_i φ(a_i) ≤ Σ_k Q_k φ(top_k)`. -/
theorem cellsDominate_sound (G : ℕ) (atoms cells : List (ℕ × ℕ)) (h : cellsDominate G atoms cells = true)
    (hG : G ≤ 128) (φ : ℝ → ℝ) (hφ : ∀ c, 0 ≤ c → 0 ≤ φ c) (hmono : ∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c') :
    (atoms.map fun a => fxR a.2 * φ (fxR a.1)).sum ≤ (cells.map fun c => fxR c.2 * φ (c.1 / 2 ^ G)).sum := by
  cases cells with
  | nil => simp [cellsDominate] at h
  | cons c cs =>
    obtain ⟨t, Q⟩ := c
    simp only [cellsDominate, Bool.and_eq_true] at h
    have := dominate_sound hG hφ hmono _ atoms t Q cs 0 h.2 (Nat.zero_le _)
    rw [fxR_zero, sub_zero] at this
    simpa only [List.map_cons, List.sum_cons] using this

/-- `T(v) = (1 − τ)(2v − 2^-109 v)` is rounded down by `targetDn`. -/
theorem fxR_targetDn_le {tau : ℕ} (htau : tau < Fx) (v : ℕ) :
    fxR (targetDn tau v) ≤ (1 - fxR tau) * (2 * fxR v * (1 - (1 / 2) ^ 110)) := by
  have h1 : fxR (Fx - tau) = 1 - fxR tau := by rw [fxR_sub htau.le, fxR_Fx]
  have h2 : fxR (2 * Fx - 2 ^ (128 - 109)) = 2 * (1 - (1 / 2) ^ 110) := by
    rw [fxR_sub (by unfold Fx; norm_num), fxR_natMul, fxR_Fx]
    unfold fxR
    norm_num
  unfold targetDn
  refine (fxR_mulDn_le _ _).trans ?_
  rw [h1]
  refine mul_le_mul_of_nonneg_left ((fxR_mulDn_le _ _).trans (le_of_eq ?_)) (by linarith [fxR_le_one htau.le])
  rw [h2]
  ring

/-- Each cell on `[u₀, u₁]`: `Σ_k Q_k φ_ε(top_k, u) ≤ Σ_k Q_k phiUp(top_k, u₀) + (u − u₀) Σ_k Q_k dphiUp(top_k)`, with
the products rounded up. -/
theorem cells_bound {G : ℕ} (hG : G ≤ 128) {u0 u1 : ℕ} (h01 : u0 ≤ u1) (hu1 : u1 ≤ Fx) {u : ℝ}
    (hu0 : fxR u0 ≤ u) (hu : u ≤ fxR u1) :
    ∀ cells : List (ℕ × ℕ), (cells.map fun c => fxR c.2 * phiEps (c.1 / 2 ^ G) u).sum ≤
      fxR (cells.map fun c => mulUp c.2 (phiUp (c.1 * 2 ^ (128 - G)) u0)).sum +
        (u - fxR u0) * fxR (cells.map fun c => mulUp c.2 (dphiUp (c.1 * 2 ^ (128 - G)) u0 u1)).sum
  | [] => by simp [fxR_zero]
  | (t, Q) :: cs => by
    have ih := cells_bound hG h01 hu1 hu0 hu cs
    simp only [List.map_cons, List.sum_cons, fxR_add]
    rw [← fxR_mul_pow hG t]
    have h1 := dphiUp_ge (t * 2 ^ (128 - G)) u0 u1 h01 hu1 u hu0 hu
    have h2 := phiUp_ge (t * 2 ^ (128 - G)) u0 (h01.trans hu1)
    have h3 := le_fxR_mulUp Q (phiUp (t * 2 ^ (128 - G)) u0)
    have h4 := le_fxR_mulUp Q (dphiUp (t * 2 ^ (128 - G)) u0 u1)
    have hdu : 0 ≤ u - fxR u0 := sub_nonneg.2 hu0
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 le_rfl)) (fxR_nonneg Q),
      mul_le_mul_of_nonneg_left h4 hdu]

/-- **One interval**: if `intervalOk` accepts `[u₀, u₁]` (`u₀ < u₁ ≤ 1`), then
`F(u) − τφ₀(u) ≤ (1 − τ)·2u(1 − 2^-110)` on `[u₀, u₁]`. With `A₀ ≥ F(u₀) − τφ₀_lo(u₀)`, `F(u) ≤ F(u₀) + (u − u₀)D̄`
and `φ₀(u) ≥ φ₀_lo(u₀)`, the left side is at most the affine `A₀ + (u − u₀)D̄`, which the two checks place below
the affine target at both ends. -/
theorem intervalOk_sound {G : ℕ} {cells : List (ℕ × ℕ)} {tau T1 u0 u1 : ℕ} (hG : G ≤ 128) (htau : tau < Fx)
    (h : intervalOk G cells tau T1 u0 u1 = true) (h01 : u0 < u1) (hu1 : u1 ≤ Fx) (u : ℝ)
    (hu0 : fxR u0 ≤ u) (hu : u ≤ fxR u1) :
    (cells.map fun c => fxR c.2 * phiEps (c.1 / 2 ^ G) u).sum + u * fxR T1 - fxR tau * phiNu 0 u ≤
      (1 - fxR tau) * (2 * u * (1 - (1 / 2) ^ 110)) := by
  simp only [intervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hA0, hA1⟩, -⟩ := h
  have hU0 := fxR_nonneg u0
  have hU1 := fxR_le_one hu1
  have hτ0 := fxR_nonneg tau
  -- `F(u) ≤ F̄(u₀) + (u − u₀)D̄`
  have hF : (cells.map fun c => fxR c.2 * phiEps (c.1 / 2 ^ G) u).sum + u * fxR T1 ≤
      fxR (FUp G cells T1 u0) + (u - fxR u0) * fxR (DUp G cells T1 u0 u1) := by
    have hc := cells_bound hG h01.le hu1 hu0 hu cells
    have hm := le_fxR_mulUp u0 T1
    unfold FUp DUp
    rw [fxR_add, fxR_add]
    nlinarith
  -- the floor: `φ₀(u) ≥ φ₀⁽⁰⁾(u) ≥ φ₀⁽⁰⁾(u₀) ≥ φ₀_lo(u₀)`
  have hfloor : fxR (mulDn tau (phi0Lo u0)) ≤ fxR tau * phiNu 0 u :=
    (fxR_mulDn_le _ _).trans (mul_le_mul_of_nonneg_left ((phi0Lo_le u0 (h01.le.trans hu1)).trans
      ((PhiPlusAt_zero_mono_u _ _ hU0 hu0 (hu.trans hU1)).trans
        (phi0_floor_le u (hU0.trans hu0) (hu.trans hU1)))) hτ0)
  have hA := sub_le_fxR_sub (FUp G cells T1 u0) (mulDn tau (phi0Lo u0))
  -- the two checks, in `ℝ`
  have hT0 := (fxR_le_fxR hA0).trans (fxR_targetDn_le htau u0)
  have hT1 := (fxR_le_fxR hA1).trans (fxR_targetDn_le htau u1)
  rw [fxR_add] at hT1
  have hmu := le_fxR_mulUp (u1 - u0) (DUp G cells T1 u0 u1)
  rw [fxR_sub h01.le] at hmu
  have hD0 := fxR_nonneg (DUp G cells T1 u0 u1)
  -- interpolate between the ends
  have hpos : 0 < fxR u1 - fxR u0 := sub_pos.2 (fxR_lt_fxR.2 h01)
  have key : fxR (FUp G cells T1 u0 - mulDn tau (phi0Lo u0)) + (u - fxR u0) * fxR (DUp G cells T1 u0 u1) ≤
      (1 - fxR tau) * (2 * u * (1 - (1 / 2) ^ 110)) := by
    have hT1' : fxR (FUp G cells T1 u0 - mulDn tau (phi0Lo u0)) + (fxR u1 - fxR u0) * fxR (DUp G cells T1 u0 u1) ≤
        (1 - fxR tau) * (2 * fxR u1 * (1 - (1 / 2) ^ 110)) := by linarith
    refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_left hT0 (sub_nonneg.2 hu), mul_le_mul_of_nonneg_left hT1' (sub_nonneg.2 hu0)]
  linarith

/-- The walk over consecutive endpoints covers `[e₀, e_last]` (at scale `2^40`). -/
theorem walk_sound {G : ℕ} {cells : List (ℕ × ℕ)} {tau T1 : ℕ} (hG : G ≤ 128) (htau : tau < Fx) :
    ∀ (l : List ℕ) (e0 e1 el : ℕ), intervalsWalk G cells tau T1 (e0 :: e1 :: l) = true →
      (∀ e ∈ e0 :: e1 :: l, e ≤ 2 ^ 40) → (e0 :: e1 :: l).getLast? = some el →
      ∀ u : ℝ, fxR (e0 * 2 ^ 88) ≤ u → u ≤ fxR (el * 2 ^ 88) →
        (cells.map fun c => fxR c.2 * phiEps (c.1 / 2 ^ G) u).sum + u * fxR T1 - fxR tau * phiNu 0 u ≤
          (1 - fxR tau) * (2 * u * (1 - (1 / 2) ^ 110))
  | l, e0, e1, el, hw, hb, hl, u, h0, h1 => by
    simp only [intervalsWalk, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨he01, hiv⟩, hw⟩ := hw
    have hFx : e1 * 2 ^ 88 ≤ Fx :=
      calc e1 * 2 ^ 88 ≤ 2 ^ 40 * 2 ^ 88 := Nat.mul_le_mul_right _ (hb e1 (by simp))
        _ = Fx := by unfold Fx; norm_num
    rcases le_total u (fxR (e1 * 2 ^ 88)) with hu | hu
    · exact intervalOk_sound hG htau hiv (Nat.mul_lt_mul_of_pos_right he01 (by positivity)) hFx u h0 hu
    · cases l with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        have hu' : u = fxR (e1 * 2 ^ 88) := le_antisymm h1 hu
        subst hu'
        exact intervalOk_sound hG htau hiv (Nat.mul_lt_mul_of_pos_right he01 (by positivity)) hFx _ h0 le_rfl
      | cons e2 l =>
        exact walk_sound hG htau l e1 e2 el hw (fun e he => hb e (List.mem_cons_of_mem _ he))
          (by simpa only [List.getLast?_cons_cons] using hl) u hu h1

/-- **(Check)**: passing intervals give `F(u) − τ φ₀(u) ≤ T(u)` on `[812ν, ½]`, with
`F(u) = Σ_k Q_k φ_ε(top_k, u) + u T₁`, the floor `φ₀(u) = φ_ν(0, u)` and `T(u) = (1 − τ)·2u(1 − 2^-110)`. On each
`[u₀, u₁]`: `F(u) ≤ F(u₀) + (u − u₀)D̄` (`phiUp_ge`, `dphiUp_ge`), `φ₀(u) ≥ φ₀⁽⁰⁾(u₀) ≥ φ₀_lo(u₀)`
(`phi0_floor_le`, `PhiPlusAt_zero_mono_u`, `phi0Lo_le`), and both sides are affine in `u`. The first interval
starts at some `u₀ ≤ 812ν`, so nothing is claimed below `812ν`. -/
theorem intervalsOk_sound (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) (ivs : List ℕ) (hG : G ≤ 128)
    (htau : tau < Fx) (h : intervalsOk G cells tau T1 ivs = true) (u : ℝ) (hu : 812 * nu ≤ u) (hu1 : u ≤ 1 / 2) :
    (cells.map fun c => fxR c.2 * phiEps (c.1 / 2 ^ G) u).sum + u * fxR T1 - fxR tau * phiNu 0 u ≤
      (1 - fxR tau) * (2 * u * (1 - (1 / 2) ^ 110)) := by
  rcases ivs with _ | ⟨e0, _ | ⟨e1, l⟩⟩
  · simp [intervalsOk] at h
  · -- one endpoint: `e₀·2^144 ≤ 812·2^40` and `2^39 ≤ e₀` are incompatible
    simp only [intervalsOk, List.head?_cons, List.getLast?_singleton, Bool.and_eq_true, decide_eq_true_eq] at h
    have : 812 * 2 ^ 40 < e0 * 2 ^ 144 :=
      calc 812 * 2 ^ 40 < 2 ^ 39 * 2 ^ 144 := by norm_num
        _ ≤ e0 * 2 ^ 144 := Nat.mul_le_mul_right _ h.1.1.1.2
    exact absurd h.1.1.1.1 (not_le.2 this)
  cases hel : (e0 :: e1 :: l).getLast? with
  | none => simp at hel
  | some el =>
    simp only [intervalsOk, List.head?_cons, hel, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, hb⟩, -⟩, hw⟩ := h
    refine walk_sound hG htau l e0 e1 el hw hb hel u ?_ ?_
    · -- `e₀/2^40 ≤ 812/2^144 = 812ν ≤ u`
      refine le_trans ?_ hu
      have : ((e0 * 2 ^ 144 : ℕ) : ℝ) ≤ ((812 * 2 ^ 40 : ℕ) : ℝ) := Nat.cast_le.2 h0
      rw [nu_eq]
      unfold fxR
      push_cast at this ⊢
      rw [div_le_iff₀ (by positivity)]
      linarith
    · -- `u ≤ ½ ≤ e_last/2^40`
      refine hu1.trans ?_
      have : ((2 ^ 39 : ℕ) : ℝ) ≤ (el : ℝ) := Nat.cast_le.2 h1
      unfold fxR
      push_cast at this ⊢
      rw [le_div_iff₀ (by positivity)]
      linarith

/-! ## The obligation from the checker -/

theorem statementOk_nsig (s : Statement) (hs : statementOk s = true) : s.Nsig = s.N + 64 := by
  by_contra h
  have h' : (s.Nsig == s.N + 64) = false := beq_eq_false_iff_ne.2 h
  simp only [statementOk, h', Bool.and_false, Bool.false_and, Bool.false_eq_true] at hs

/-- **The obligation from a passing certificate**: a certificate that passes the checker proves `OBL` for the key
whose kept instances and signature limit are the statement's. -/
theorem check_sound (s : Statement) (c : Certificate) (h : check s c = true)
    (hb : subtreeHeight = s.b) (hN : signatureLimit = s.N) (hH : totalHeight = 28) (hk : forsTrees = 16)
    (ha : forsHeight = 10) :
    OBL signatureLimit := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hs, hpOk⟩, -⟩, hlaw⟩, hG⟩, hcells⟩, hivs⟩ := h
  have hL := law_sound s c.law c.atoms c.T1 hs hlaw hb hH hk ha
  have hP := pUp_sound s hs hpOk
  have hNsig : signatureLimit + 64 = s.Nsig := by rw [statementOk_nsig s hs, hN]
  have hp1 : pUp s < Fx := by
    simp only [pUpOk, Bool.and_eq_true, decide_eq_true_eq] at hpOk
    exact hpOk.2
  have hτ1 : fxR (pUp s) < 1 := by
    unfold fxR
    rw [div_lt_one (by positivity)]
    exact_mod_cast hp1
  intro u hu hu1
  have hnu : 0 < nu := nu_pos
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  have hu1' : u ≤ 1 := by linarith
  -- Step 1: `Φ⁺(c, ĉ, u) ≤ φ_ν(c, u)` pointwise (`ĉ ≤ 17c` at flag-free states, and `PhiPlusAt_mono`).
  have hstep1 : oblExp signatureLimit u ≤ viewsAvg (signatureLimit + 64) (cObs fun x => phiNu x u) 0 := by
    unfold oblExp
    refine viewsAvg_mono _ (fun W => ENNReal.ofReal_le_ofReal ?_) 0
    have hff : (HState.init.complete W).FlagFree := ⟨rfl, rfl, rfl⟩
    obtain ⟨hC0, hCC, -⟩ := coverC_le_coverHat (HState.init.complete W)
    have h17 := coverHat_le_flagFree (HState.init.complete W) hff
    rw [hk] at h17
    norm_num at h17
    have hcR : 0 ≤ (HState.init.complete W).cR := div_nonneg hC0 hnu.le
    have hcHat0 : 0 ≤ (HState.init.complete W).cHat := div_nonneg (hC0.trans hCC) hnu.le
    have hcHat : (HState.init.complete W).cHat ≤ 17 * (HState.init.complete W).cR := by
      unfold HState.cHat HState.cR
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right h17 hnu.le
    exact PhiPlusAt_mono nu _ _ _ _ u hnu.le hcR le_rfl hcHat0 hcHat hu0 hu1'
  -- Step 2: (DP) at `φ = φ_ν(·, u)` and `p = p_up`.
  have hb01 : ∀ x, 0 ≤ x → 0 ≤ phiNu x u ∧ phiNu x u ≤ 1 := fun x hx =>
    PhiPlusAt_mem nu x (17 * x) u hnu.le hx (by positivity) hu0 hu1'
  have hlip : ∀ x x', 0 ≤ x → x ≤ x' → phiNu x u ≤ phiNu x' u ∧ phiNu x' u - phiNu x u ≤ u * (x' - x) :=
    fun x x' hx hxx => by
      obtain ⟨h1, h2⟩ := phiNu_lip x x' u hx hxx hu hu1.le
      exact ⟨by linarith, h2⟩
  rw [hNsig] at hstep1
  have hstep2 := depoisson_floor _ _ (fun x => phiNu x u) hb01 (fun x x' hx hxx => (hlip x x' hx hxx).1)
    (fxR (pUp s)) hP hτ1
  refine hstep1.trans (hstep2.trans (ENNReal.ofReal_le_ofReal ?_))
  -- Step 3: (Law) at `φ = φ_ν(·, u)`.
  have hS0 : 0 ≤ (c.atoms.map fun a => fxR a.2 * phiNu (fxR a.1) u).sum + u * fxR c.T1 :=
    add_nonneg (List.sum_nonneg fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (fxR_nonneg _) (hb01 _ (fxR_nonneg _)).1) (mul_nonneg hu0 (fxR_nonneg _))
  have hstep3 := ENNReal.toReal_le_of_le_ofReal hS0 (hL u (fun x => phiNu x u) hu0 hb01 hlip)
  -- Steps 4–6: `ν` raised to `ε` at each atom, the cells, (Check).
  have hτ : 0 < 1 - fxR (pUp s) := by linarith
  rw [div_le_iff₀ hτ]
  have hF4 : ∀ a ∈ c.atoms, fxR a.2 * phiNu (fxR a.1) u ≤ fxR a.2 * phiEps (fxR a.1) u := fun a _ =>
    mul_le_mul_of_nonneg_left
      (PhiPlusAt_mono_e nu epsCert _ _ u hnu.le nu_le_epsCert (fxR_nonneg _)
        (by have := fxR_nonneg a.1; positivity) hu0 hu1')
      (fxR_nonneg _)
  have hcell := cellsDominate_sound s.G c.atoms c.cells hcells hG (fun x => phiEps x u)
    (fun x hx => (PhiPlusAt_mem epsCert x (17 * x) u (by unfold epsCert; positivity) hx (by positivity) hu0
      hu1').1)
    (fun x x' hx hxx => PhiPlusAt_mono epsCert x x' (17 * x) (17 * x') u (by unfold epsCert; positivity) hx hxx
      (by positivity) (by linarith) hu0 hu1')
  have hiv := intervalsOk_sound s.G c.cells (pUp s) c.T1 c.ivs hG hp1 hivs u hu hu1.le
  have hatoms : (c.atoms.map fun a => fxR a.2 * phiNu (fxR a.1) u).sum ≤
      (c.cells.map fun x => fxR x.2 * phiEps (x.1 / 2 ^ s.G) u).sum :=
    (List.sum_le_sum hF4).trans hcell
  linarith [hstep3, hatoms, hiv]

/-- **The obligation, automated** (`b = 28`, `N = 32,610,000`). -/
theorem obl_auto (hb : subtreeHeight = 28) (hN : signatureLimit = 32610000) (hH : totalHeight = 28)
    (hk : forsTrees = 16) (ha : forsHeight = 10) : OBL signatureLimit :=
  check_sound autoStatement autoCert autoCert_ok hb hN hH hk ha

/-- **The obligation, standard** (`b = 20`, `N = 340,000`). -/
theorem obl_std (hb : subtreeHeight = 20) (hN : signatureLimit = 340000) (hH : totalHeight = 28)
    (hk : forsTrees = 16) (ha : forsHeight = 10) : OBL signatureLimit :=
  check_sound stdStatement stdCert stdCert_ok hb hN hH hk ha

end leanSphincs.Rom
