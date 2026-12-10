module

public import Proof.V2.Core.Obl
public import Proof.V2.Cert.Check.Auto
public import Proof.V2.Cert.Check.Std
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

/-!
# Soundness of the checker: (OBL) from a passing certificate (PHASE1B-v2 §8.3; PHASE2-v2 §2.1, §3, §7.1; PHASE2-v3 §2)

PHASE1B-v2 §8.3, "What the certificate discharges", with the floor de-Poissonization of PHASE2-v3 §2. With
`Λ = N_sig + dP`, `p = p_up` (`pUp`) and `φ₀ = φ(0)`:
- **(Law)** (`LawHolds`, from `law_sound`): for every bounded nondecreasing `φ` that is `u`-Lipschitz on `[0, ∞)`,
  the Poissonized expectation `E_Pois[φ(c(V))] = E_{T∼Pois(Λ)} E_{Λ^T}[φ(c(V))]` (`poisViewsAvg`) is at most
  `Σ_i q_i φ(a_i) + u T₁`;
- **(Tail)** (`pUp_sound`): `P(Pois(Λ) ≤ N_sig − 1) ≤ p_up`;
- **(DP)** (`depoisson_floor`, Proposition DP): `E_{Λ^{N_sig}}[φ(c(V))] ≤ (E_Pois[φ(c(V))] − p φ(0))/(1 − p)` for
  every nondecreasing `φ` with values in `[0, 1]`, from (M) `viewsAvg_mono_n`, (F) `const_le_viewsAvg` and Lemma C
  `cR_complete_le`;
- **(Check)** (`intervalsOk_sound`): `F(u) − p φ₀(u) ≤ (1 − p)·2u(1 − 2^-110)` on `[812ν, ½]`, with
  `F(u) = Σ_k Q_k φ_ε(top_k, u) + u T₁` and the floor `φ₀(u) = φ_ν(0, u)`; it rests on the fixed-point leaves,
  Lemma R (`phi0Lo_le`), Lemma F0ν (`phi0_floor_le`) and Lemma F0u (`PhiPlusAt_zero_mono_u`);
- **(Lemma)** (`check_sound`, proved here): apply (DP) and (Law) to `φ_ν(·, u)` (bounded and nondecreasing by (F1),
  `u`-Lipschitz by Lemma Lip), replace `ν` by `ε` at each atom (F4), move atoms to cell tops (`cellsDominate_sound`),
  and close with (Check). The first step uses `ĉ ≤ 17c` at flag-free states (Lemma 1.2(c)) and (F1).

The fixed-point lemmas (`expUp_ge`, `expDn_le`, `phiUp_ge`, `dphiUp_ge`, `phi0Lo_le`) are the ingredients of
`intervalsOk_sound` (PHASE2-v2 §7.1 item 1: "the only non-decide proof in the numeric layer").
-/

open ENNReal NNReal

namespace leanSphincs.V2

variable [Params]

open Cert Base.Domination

/-- A value at scale `2^128` as a real number. -/
noncomputable def fxR (a : ℕ) : ℝ := a / 2 ^ 128

theorem fxR_nonneg (a : ℕ) : 0 ≤ fxR a := by unfold fxR; positivity

/-! ## Fixed-point leaves (PHASE2-v2 §2.8, §3.1) -/

/-- `expUp` is an upper bound for `exp` (PHASE2-v2 §2.8). -/
theorem expUp_ge (x : ℕ) : Real.exp (fxR x) ≤ fxR (expUp x) := by
  sorry

/-- `expDn` is a lower bound for `exp` (PHASE2-v2 §2.8). -/
theorem expDn_le (x : ℕ) : fxR (expDn x) ≤ Real.exp (fxR x) := by
  sorry

/-- `phiUp` is an upper bound for `φ_ε` on `u ∈ [0, 1]` (PHASE2-v2 §3.1). -/
theorem phiUp_ge (c u : ℕ) (hu : u ≤ Fx) : phiEps (fxR c) (fxR u) ≤ fxR (phiUp c u) := by
  sorry

/-- `dphiUp` bounds the `u`-slope of `φ_ε` on `[u₀, u₁]` (PHASE2-v2 §3.1). -/
theorem dphiUp_ge (c u0 u1 : ℕ) (h01 : u0 ≤ u1) (hu1 : u1 ≤ Fx) (u : ℝ) (hu0 : fxR u0 ≤ u) (hu : u ≤ fxR u1) :
    phiEps (fxR c) u ≤ phiEps (fxR c) (fxR u0) + (u - fxR u0) * fxR (dphiUp c u0 u1) := by
  sorry

/-- **Lemma R** (PHASE2-v3 §2.7): `φ₀_lo(u) ≤ φ₀⁽⁰⁾(u) = Φ⁺₀(0, 0, u)` on `[0, 1]`; every rounding of `phi0Lo` goes
down. -/
theorem phi0Lo_le (u : ℕ) (hu : u ≤ Fx) : fxR (phi0Lo u) ≤ PhiPlusAt 0 0 0 (fxR u) := by
  sorry

/-! ## The floor `φ₀` (PHASE2-v3 §2.7) -/

/-- **Lemma F0ν** (PHASE2-v3 §2.7): `φ₀⁽⁰⁾(u) = Φ⁺₀(0, 0, u) ≤ φ₀(u) = φ_ν(0, u)`, the `ν` slot lowered to `0` ((F4)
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

/-- **Lemma F0u** (PHASE2-v3 §2.7): `u ↦ φ₀⁽⁰⁾(u)` is nondecreasing on `[0, 1]`. With `δ = u′ − u`:
`(1 − u′)e^{−u′} ≤ (1 − u)e^{−u}e^{−2δ}`, `h₀(u′) ≤ h₀(u) + δ/2`, and `e^{−2δ}(1 + h₀ + δ/2) ≤ 1 + h₀`. ((F2),
`PhiPlusAt_mono_u`, needs `u ≥ 6e > 0` and does not apply at slot `0`.) -/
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

/-! ## The floor de-Poissonization (PHASE2-v3 §2.1–§2.5) -/

/-- The Poisson weight `P(Pois(Λ) = n) = e^{−Λ} Λ^n / n!`. -/
noncomputable def poisWt (Λ : ℝ≥0) (n : ℕ) : ℝ := Real.exp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / n.factorial

theorem poisWt_nonneg (Λ : ℝ≥0) (n : ℕ) : 0 ≤ poisWt Λ n := by
  unfold poisWt
  positivity

theorem tsum_ofReal_poisWt (Λ : ℝ≥0) : ∑' n, ENNReal.ofReal (poisWt Λ n) = 1 := by
  have h := ProbabilityTheory.hasSum_one_poissonMeasure Λ
  unfold poisWt
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable, h.tsum_eq, ENNReal.ofReal_one]

/-- `E_{T∼Pois(Λ)} E_{V∼Λ^T}[F(V)]`: given `T = n`, the views are `n` independent uniform kept views
(PHASE2-v3 §2.1). -/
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

/-- **Lemma C** (PHASE2-v3 §2.2): appending views does not lower `c` (Lemma 1.2(b)). -/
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

/-- **(M)** (PHASE2-v3 §2.4): for `F` nondecreasing under one more uniform view, `n ↦ E_{Λ^n}[F]` is
nondecreasing (couple `V_{n+1} = (V_n, v_{n+1})`). -/
theorem viewsAvg_mono_n {F : Multiset Addition → ℝ≥0∞} (hF : ∀ W v, F W ≤ F (W + {Addition.uniform v}))
    (d : Multiset Addition) : Monotone fun n => viewsAvg n F d := by
  refine monotone_nat_of_le_succ fun n => ?_
  calc viewsAvg n F d = freshAvg (Finset.univ : Finset View) fun _ => viewsAvg n F d :=
        (freshAvg_const _ Finset.univ_nonempty _).symm
    _ ≤ freshAvg (Finset.univ : Finset View) fun v => viewsAvg n F (d + {Addition.uniform v}) :=
        freshAvg_mono _ fun v _ => viewsAvg_le_add hF n d v
    _ = viewsAvg (n + 1) F d := rfl

/-- **(F)** (PHASE2-v3 §2.4): a lower bound of `F` bounds `E_{Λ^n}[F]` for every `n ≥ 0`. -/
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

/-- **Proposition DP** (PHASE2-v3 §2.5), the floor de-Poissonization: for `φ` nondecreasing on `[0, ∞)` with values
in `[0, 1]`, and `P(Pois(Λ) ≤ n − 1) ≤ p < 1`,
`E_{Λ^n}[φ(c(V))] ≤ (E_Pois(Λ)[φ(c(V))] − p φ(0))/(1 − p)`. From `E_Pois ≥ P(T < n)φ(0) + P(T ≥ n)E_{Λ^n}` by (F)
and (M), and `(p − P(T < n))(E_{Λ^n} − φ(0)) ≥ 0`. -/
theorem depoisson_floor (Λ : ℝ≥0) (n : ℕ) (φ : ℝ → ℝ) (h01 : ∀ c, 0 ≤ c → 0 ≤ φ c ∧ φ c ≤ 1)
    (hmono : ∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c') (p : ℝ) (hp : ∑ j ∈ Finset.range n, poisWt Λ j ≤ p)
    (hp1 : p < 1) :
    viewsAvg n (cObs φ) 0 ≤ ENNReal.ofReal (((poisViewsAvg Λ (cObs φ)).toReal - p * φ 0) / (1 - p)) := by
  set e : ℕ → ℝ≥0∞ := fun j => viewsAvg j (cObs φ) 0 with he
  set w : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (poisWt Λ j) with hw
  set f0 : ℝ≥0∞ := ENNReal.ofReal (φ 0) with hf0
  set q : ℝ≥0∞ := ∑ j ∈ Finset.range n, w j with hq
  have hp0 : 0 ≤ p := (Finset.sum_nonneg fun j _ => poisWt_nonneg Λ j).trans hp
  -- (F), (M) and the bound `≤ 1`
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

/-! ## The three facts the checker certifies (PHASE1B-v2 §8.3; PHASE2-v3 §2) -/

/-- **(Law)** (PHASE1B-v2 §8.3; PHASE2-v2 §2.3–§2.7, Poissonized): for every `u ≥ 0` and every `φ` on `[0, ∞)` with
values in `[0, 1]`, nondecreasing and `u`-Lipschitz, the expectation of `φ(c(V))` over `T ∼ Pois(Λ)` uniform kept
views is at most `Σ_i q_i φ(a_i) + u T₁`. -/
def LawHolds (Λ : ℝ≥0) (atoms : List (ℕ × ℕ)) (T1 : ℕ) : Prop :=
  ∀ (u : ℝ) (φ : ℝ → ℝ), 0 ≤ u →
    (∀ c, 0 ≤ c → 0 ≤ φ c ∧ φ c ≤ 1) →
    (∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c' ∧ φ c' - φ c ≤ u * (c' - c)) →
    poisViewsAvg Λ (cObs φ) ≤ ENNReal.ofReal ((atoms.map fun a => fxR a.2 * φ (fxR a.1)).sum + u * fxR T1)

/-- **The load law** (PHASE2-v2 §2.3 exact classes, §2.4 Chernoff low part, §2.5 compound-Poisson high part, §2.6
`kmax`, §2.7 heavy part and grid super-law, with Lemma Lip at exact `ν`): a law that passes `lawOk` satisfies (Law)
at `Λ = N_sig + dP`, for the key whose kept instances and signature limit are the statement's. -/
theorem law_sound (s : Statement) (d : LawData) (atoms : List (ℕ × ℕ)) (T1 : ℕ)
    (hs : statementOk s = true) (hlaw : lawOk s d atoms T1 = true)
    (hb : subtreeHeight = s.b) (hN : signatureLimit = s.N) (hH : totalHeight = 28) (hk : forsTrees = 16)
    (ha : forsHeight = 10) :
    LawHolds ((s.Nsig + s.dP : ℕ) : ℝ≥0) atoms T1 := by
  sorry

/-- **(Tail)** (PHASE2-v2 §2.2, PHASE2-v3 §2.5): `P(Pois(Λ) ≤ N_sig − 1) ≤ p_up` at `Λ = N_sig + dP` (Robbins'
Stirling bound at `k = N_sig − 1`, `k − Λ + k ln(Λ/k) ≤ −k(z_k²/2 − z_k³/3)`, the geometric tail `Λ/(Λ − k)`, and the
roundings of `pUp`). -/
theorem pUp_sound (s : Statement) (hs : statementOk s = true) (hp : pUpOk s = true) :
    ∑ j ∈ Finset.range s.Nsig, poisWt ((s.Nsig + s.dP : ℕ) : ℝ≥0) j ≤ fxR (pUp s) := by
  sorry

/-- **Cells** (PHASE2-v2 §3.4): if the atoms are dominated by the cells, then for every nonnegative nondecreasing
`φ`, `Σ_i q_i φ(a_i) ≤ Σ_k Q_k φ(top_k)`. -/
theorem cellsDominate_sound (G : ℕ) (atoms cells : List (ℕ × ℕ)) (h : cellsDominate G atoms cells = true)
    (hG : G ≤ 128) (φ : ℝ → ℝ) (hφ : ∀ c, 0 ≤ c → 0 ≤ φ c) (hmono : ∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c') :
    (atoms.map fun a => fxR a.2 * φ (fxR a.1)).sum ≤ (cells.map fun c => fxR c.2 * φ (c.1 / 2 ^ G)).sum := by
  sorry

/-- **(Check)** (PHASE2-v2 §3.5, PHASE2-v3 §2.8): passing intervals give `F(u) − τ φ₀(u) ≤ T(u)` on `[812ν, ½]`, with
`F(u) = Σ_k Q_k φ_ε(top_k, u) + u T₁`, the floor `φ₀(u) = φ_ν(0, u)` and `T(u) = (1 − τ)·2u(1 − 2^-110)`. On each
`[u₀, u₁]`: `F(u) ≤ F(u₀) + (u − u₀)D̄` (`phiUp_ge`, `dphiUp_ge`), `φ₀(u) ≥ φ₀⁽⁰⁾(u₀) ≥ φ₀_lo(u₀)`
(`phi0_floor_le`, `PhiPlusAt_zero_mono_u`, `phi0Lo_le`), and both sides are affine in `u`. The first interval starts at some `u₀ ≤ 812ν`, so nothing is claimed below `812ν`. -/
theorem intervalsOk_sound (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) (ivs : List ℕ) (hG : G ≤ 128)
    (htau : tau < Fx) (h : intervalsOk G cells tau T1 ivs = true) (u : ℝ) (hu : 812 * nu ≤ u) (hu1 : u ≤ 1 / 2) :
    (cells.map fun c => fxR c.2 * phiEps (c.1 / 2 ^ G) u).sum + u * fxR T1 - fxR tau * phiNu 0 u ≤
      (1 - fxR tau) * (2 * u * (1 - (1 / 2) ^ 110)) := by
  sorry

/-! ## (OBL) from the checker (PHASE1B-v2 §8.3, "(Lemma)") -/

theorem statementOk_nsig (s : Statement) (hs : statementOk s = true) : s.Nsig = s.N + 64 := by
  by_contra h
  have h' : (s.Nsig == s.N + 64) = false := beq_eq_false_iff_ne.2 h
  simp only [statementOk, h', Bool.and_false, Bool.false_and, Bool.false_eq_true] at hs

/-- **(Lemma)** of PHASE1B-v2 §8.3 with the floor de-Poissonization (PHASE2-v3 §2.6): a certificate that passes the
checker proves (OBL) for the key whose kept instances and signature limit are the statement's. -/
theorem check_sound (s : Statement) (c : Certificate) (h : check s c = true)
    (hb : subtreeHeight = s.b) (hN : signatureLimit = s.N) (hH : totalHeight = 28) (hk : forsTrees = 16)
    (ha : forsHeight = 10) :
    OBL signatureLimit := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hs, hpOk⟩, -⟩, hlaw⟩, hG⟩, hcells⟩, hivs⟩ := h
  have hL := law_sound s c.law c.atoms c.T1 hs hlaw hb hN hH hk ha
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
  -- Step 1: `Φ⁺(c, ĉ, u) ≤ φ_ν(c, u)` pointwise (Lemma 1.2(c), `ĉ ≤ 17c` at flag-free states, and (F1)).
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
  -- Steps 4–6: (F4) at each atom, cells, (Check).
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

/-- **(OBL), automated** (`b = 28`, `N = 32,610,000`). -/
theorem obl_auto (hb : subtreeHeight = 28) (hN : signatureLimit = 32610000) (hH : totalHeight = 28)
    (hk : forsTrees = 16) (ha : forsHeight = 10) : OBL signatureLimit :=
  check_sound autoStatement autoCert autoCert_ok hb hN hH hk ha

/-- **(OBL), standard** (`b = 20`, `N = 340,000`). -/
theorem obl_std (hb : subtreeHeight = 20) (hN : signatureLimit = 340000) (hH : totalHeight = 28)
    (hk : forsTrees = 16) (ha : forsHeight = 10) : OBL signatureLimit :=
  check_sound stdStatement stdCert stdCert_ok hb hN hH hk ha

end leanSphincs.V2
