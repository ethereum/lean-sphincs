module

public import Proof.Rom.Potential.Armed
public import Proof.Rom.Potential.Functionals

@[expose] public section

/-!
# The base survival `Ψ₀` of a completed state

`Ψ₀(τ, n) = 0` if `τ` is bad, else `A_C(p, n) · θ_τ^n · M_τ(n) · ζ^T`, with `θ_τ = θ` in class C (else 1),
`M_τ(n) = M_n(c, ĉ)` in class U (else 1), `T` the total tickets, and `C = C(τ)`. `g = 1 − Ψ₀`.

`Ψ₀` is nonincreasing in the state order `⪯` (`psi0_anti`): bad is upward closed, a state can only leave class U
going up, class C is upward closed, and each factor decreases (`M_n(c, ĉ)` is nonincreasing in `c` and `ĉ`,
`Mfac_anti`). So completions, which add disclosures, phantoms and pending elements, lower `Ψ₀`
(`gfun_complete_mono`), and one more step left lowers it too (`psi0_succ_le`). Finally `Ψ₀` sees disclosures and
pending elements only through their views and shields (`LabelEquiv.psi0_eq`). The monotonicity of the risk-to-go
is in `Proof/Rom/Potential/Risk.lean`.
-/

open ENNReal

namespace leanSphincs.Rom

variable [Params]

open Security.HiddenDebt (spaceReal)

open Classical in
/-- The class factor `θ_τ^n M_τ(n)`: `θ^n` in class C, `M_n(c, ĉ)` in class U, `1` otherwise. -/
noncomputable def classFactor (τ : HState) (n : ℕ) : ℝ :=
  (if τ.InC then theta ^ n else 1) * (if τ.InU then Mfac τ.cR τ.cHat n else 1)

open Classical in
/-- `Ψ₀(τ, n)`: `0` at a bad state, else `A_C(p, n)` times the class factor times `ζ^T`. -/
noncomputable def psi0 (τ : HState) (n : ℕ) : ℝ≥0∞ :=
  if τ.IsBad then 0
  else armedA (ENNReal.ofReal τ.coverC) τ.probes n * ENNReal.ofReal (classFactor τ n * zeta ^ τ.ticketCount)

/-- `g(τ, n) = 1 − Ψ₀(τ, n)`. -/
noncomputable def gfun (τ : HState) (n : ℕ) : ℝ≥0∞ := 1 - psi0 τ n

theorem psi0_of_bad {τ : HState} (h : τ.IsBad) (n : ℕ) : psi0 τ n = 0 := by
  simp [psi0, h]

theorem gfun_of_bad {τ : HState} (h : τ.IsBad) (n : ℕ) : gfun τ n = 1 := by
  simp [gfun, psi0_of_bad h]

theorem gfun_le_one (τ : HState) (n : ℕ) : gfun τ n ≤ 1 := tsub_le_self

/-! ## Bounds on the factors -/

/-- `ĉν = Ĉ ≤ λ ≤ 1`. -/
theorem HState.cHat_mul_nu_le_one (τ : HState) : τ.cHat * nu ≤ 1 := by
  rw [HState.cHat, div_mul_cancel₀ _ nu_pos.ne']
  exact (coverC_le_coverHat τ).2.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

/-- `A_C(p, n) ≤ (1 − ν)^n` while `p + n ≤ S`: the factor `(S − p − n)/(S − p)` of `B` is at most `1`. -/
theorem armedA_le_pow (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n : ℝ) < spaceReal) :
    armedA C p n ≤ ENNReal.ofReal ((1 - nu) ^ n) := by
  refine (Security.Unified.bellmanA_le_budget p n (1 - C)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  change (spaceReal - p - n) / (spaceReal - p) * (1 - nu) ^ n ≤ (1 - nu) ^ n
  exact mul_le_of_le_one_left (pow_nonneg one_sub_nu_pos.le n) (div_le_one_of_le₀ (by linarith) (by linarith))

/-- `(1 − ν)^n (1 + nν/2) ≤ 1`: `1 + nν/2 ≤ (1 + ν)^n` and `(1 − ν)(1 + ν) ≤ 1`. -/
theorem pow_one_sub_nu_mul_le_one (n : ℕ) : (1 - nu) ^ n * (1 + n * nu / 2) ≤ 1 := by
  have h0 := nu_pos
  have h1 := nu_le_half
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (1 - nu) ^ n * (1 + n * nu / 2) ≤ (1 - nu) ^ n * (1 + nu) ^ n := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) n)
        exact le_trans (by nlinarith) (one_add_mul_le_pow (by linarith) n)
    _ = (1 - nu ^ 2) ^ n := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- `(1 − ν)²(1 + ν/2) ≤ 1`. -/
theorem one_sub_nu_sq_mul_le_one : (1 - nu) ^ 2 * (1 + nu / 2) ≤ 1 := by
  have h0 := nu_pos
  have h1 := nu_le_half
  nlinarith [mul_nonneg h0.le (show 0 ≤ 3 - nu ^ 2 by nlinarith)]

/-! ## The class factor -/

open Classical in
theorem classFactor_of_InU {τ : HState} (h : τ.InU) (n : ℕ) : classFactor τ n = Mfac τ.cR τ.cHat n := by
  simp [classFactor, h, h.2.2]

open Classical in
theorem classFactor_of_not_InU {τ : HState} (h : ¬ τ.InU) (n : ℕ) :
    classFactor τ n = if τ.InC then theta ^ n else 1 := by
  simp [classFactor, h]

/-- Outside class C the class factor is at least `1` (`M_n ≥ 1` in class U). -/
theorem one_le_classFactor_of_not_InC {τ : HState} (h : ¬ τ.InC) (n : ℕ) : 1 ≤ classFactor τ n := by
  by_cases hU : τ.InU
  · rw [classFactor_of_InU hU]
    exact one_le_Mfac _ _ τ.cHat_mul_nu_le_one n
  · simp [classFactor_of_not_InU hU, h]

theorem classFactor_nonneg (τ : HState) (n : ℕ) : 0 ≤ classFactor τ n := by
  by_cases hC : τ.InC
  · have hU : ¬ τ.InU := fun hU => hU.2.2 hC
    simpa [classFactor_of_not_InU hU, hC] using pow_nonneg theta_nonneg n
  · exact zero_le_one.trans (one_le_classFactor_of_not_InC hC n)

/-- The class factor is at most `1 + nν/2`. -/
theorem classFactor_le (τ : HState) (n : ℕ) : classFactor τ n ≤ 1 + n * nu / 2 := by
  have h1 : (1 : ℝ) ≤ 1 + n * nu / 2 := le_add_of_nonneg_right (by have := nu_pos; positivity)
  by_cases hU : τ.InU
  · rw [classFactor_of_InU hU]
    exact Mfac_le _ _ τ.cHat_mul_nu_le_one n
  · rw [classFactor_of_not_InU hU]
    split_ifs
    · exact (pow_le_one₀ theta_nonneg theta_le_one).trans h1
    · exact h1

/-- One more step raises the class factor by at most `1 + ν/2`. -/
theorem classFactor_succ_le (τ : HState) (n : ℕ) : classFactor τ (n + 1) ≤ (1 + nu / 2) * classFactor τ n := by
  have hν := nu_pos
  by_cases hU : τ.InU
  · simp only [classFactor_of_InU hU]
    exact Mfac_succ_le _ _ τ.cHat_mul_nu_le_one n
  · simp only [classFactor_of_not_InU hU]
    split_ifs
    · have hθ := pow_nonneg theta_nonneg n
      rw [pow_succ]
      nlinarith [theta_le_one]
    · linarith

/-- `Ψ₀ ≤ 1` while `p + n < S` (so `g ∈ [0, 1]`); in class U this uses `(1 − ν)^n (1 + nν/2) ≤ 1`. -/
theorem psi0_le_one (τ : HState) (n : ℕ) (hb : (τ.probes + n : ℝ) < spaceReal) : psi0 τ n ≤ 1 := by
  unfold psi0
  split_ifs
  · exact zero_le_one
  have hz : zeta ^ τ.ticketCount ≤ 1 := pow_le_one₀ zeta_nonneg zeta_le_one
  have hF : classFactor τ n * zeta ^ τ.ticketCount ≤ 1 + n * nu / 2 :=
    (mul_le_of_le_one_right (classFactor_nonneg τ n) hz).trans (classFactor_le τ n)
  calc armedA (ENNReal.ofReal τ.coverC) τ.probes n * ENNReal.ofReal (classFactor τ n * zeta ^ τ.ticketCount)
      ≤ ENNReal.ofReal ((1 - nu) ^ n) * ENNReal.ofReal (1 + n * nu / 2) :=
        mul_le_mul' (armedA_le_pow _ _ _ hb) (ENNReal.ofReal_le_ofReal hF)
    _ = ENNReal.ofReal ((1 - nu) ^ n * (1 + n * nu / 2)) :=
        (ENNReal.ofReal_mul (pow_nonneg one_sub_nu_pos.le n)).symm
    _ ≤ 1 := ENNReal.ofReal_le_one.2 (pow_one_sub_nu_mul_le_one n)

/-! ## Monotonicity in the state order -/

/-- `M_n(c, ĉ)` is nonincreasing in `c` and in `ĉ`. -/
theorem Mfac_anti {c c' chat chat' : ℝ} (hc : c ≤ c') (hchat : chat ≤ chat') (hnu : chat' * nu ≤ 1) (n : ℕ) :
    Mfac c' chat' n ≤ Mfac c chat n := by
  have hν := nu_pos
  have hnu' : chat * nu ≤ 1 := (mul_le_mul_of_nonneg_right hchat hν.le).trans hnu
  by_cases hk' : kappa c' ≤ 0
  · rw [Mfac_of_kappa_nonpos chat' hk']
    exact one_le_Mfac c chat hnu' n
  have hk' : 0 < kappa c' := not_le.1 hk'
  have hk : kappa c' ≤ kappa c := kappa_anti hc
  rw [Mfac_eq, Mfac_eq]
  refine add_le_add_right ((bonus_mono_m (by positivity) (kappa_nu_le_mPar c' chat' hnu hk')
    (mPar_anti hc hchat hk') n ((mPar_pos_iff c' chat').2 hk')).trans
    (bonus_mono_a (by positivity) (mul_le_mul_of_nonneg_right hk hν.le)
      (kappa_nu_le_mPar c chat hnu' (hk'.trans_le hk)) n)) 1

/-! ### Availability along the order -/

namespace HState

/-- A near-armed pending element stays near-armed up the order, unless it becomes Covered. -/
theorem Le.near {τ τ' : HState} (h : τ.Le τ') {e : PendingElt} (he : τ.Near e) (hc : ¬ τ'.Covered e) :
    τ'.Near e := by
  obtain ⟨c, ⟨hnot, hcond⟩, hothers⟩ := he
  have hav := availIn_mono h.skH h.pre h.labH (viewsFor_mono h e) e.view.1
  have hc' : e.view.2 c ∉ τ'.availIn (τ'.viewsFor e) e.view.1 c := fun hin =>
    hc fun c' => if hcc : c' = c then hcc ▸ hin else hav c' (hothers c' hcc)
  refine ⟨c, ⟨hc', ?_⟩, fun c' hcc => hav c' (hothers c' hcc)⟩
  rcases hcond with hlab | hsk | hpre
  · exact Or.inl (labIn_mono h.labH (viewsFor_mono h e) hlab)
  · exact Or.inr (Or.inl (h.skH hsk))
  · exact Or.inr (Or.inr (h.pre hpre))

/-- Class C is upward closed among non-bad states: a depth `e_i` persists. -/
theorem Le.inC {τ τ' : HState} (h : τ.Le τ') (hb : ¬ τ'.IsBad) (hC : τ.InC) : τ'.InC := by
  obtain ⟨-, ℓ, i, hi⟩ := hC
  refine ⟨hb, ℓ, i, ?_⟩
  rcases h.depth ℓ with h0 | h0
  · rw [h0] at hi; cases hi
  · rw [← h0, hi]

/-- Leaving class U is upward closed among non-bad states. -/
theorem Le.not_inU {τ τ' : HState} (h : τ.Le τ') (hb : ¬ τ'.IsBad) (hU : ¬ τ.InU) : ¬ τ'.InU := by
  have hbτ : ¬ τ.IsBad := fun hbτ => hb (isBad_mono h hbτ)
  rintro ⟨-, hA', hC'⟩
  by_cases hC : τ.InC
  · exact hC' (h.inC hb hC)
  have hA : τ.InA := by_contra fun hA => hU ⟨hbτ, hA, hC⟩
  obtain ⟨-, ⟨e, he, hnear⟩ | ⟨ℓ, hℓ, hmark⟩⟩ := hA
  · exact hA' ⟨hb, Or.inl ⟨e, Multiset.mem_of_le h.pending he,
      h.near hnear fun hcov => hb (Or.inr (Or.inl ⟨e, Multiset.mem_of_le h.pending he, hcov⟩))⟩⟩
  · rcases hdepth : τ'.depth ℓ with _ | i
    · exact hA' ⟨hb, Or.inr ⟨ℓ, hdepth, hmark.mono (h.mark ℓ)⟩⟩
    · exact hC' ⟨hb, ℓ, i, hdepth⟩

end HState

theorem HState.Le.cR_le {τ τ' : HState} (h : τ.Le τ') : τ.cR ≤ τ'.cR :=
  div_le_div_of_nonneg_right (coverC_mono h) nu_pos.le

theorem HState.Le.cHat_le {τ τ' : HState} (h : τ.Le τ') : τ.cHat ≤ τ'.cHat :=
  div_le_div_of_nonneg_right (coverHat_mono h) nu_pos.le

open Classical in
/-- The class factor is nonincreasing in `⪯` at a non-bad upper state. -/
theorem classFactor_anti {τ τ' : HState} (h : τ.Le τ') (hb : ¬ τ'.IsBad) (n : ℕ) :
    classFactor τ' n ≤ classFactor τ n := by
  by_cases hU' : τ'.InU
  · have hU : τ.InU := by_contra fun hU => h.not_inU hb hU hU'
    rw [classFactor_of_InU hU', classFactor_of_InU hU]
    exact Mfac_anti h.cR_le h.cHat_le τ'.cHat_mul_nu_le_one n
  rw [classFactor_of_not_InU hU']
  by_cases hC : τ.InC
  · simp [classFactor_of_not_InU (fun hU => hU.2.2 hC), hC, h.inC hb hC]
  calc (if τ'.InC then theta ^ n else 1) ≤ 1 := by
        split_ifs
        · exact pow_le_one₀ theta_nonneg theta_le_one
        · exact le_rfl
    _ ≤ classFactor τ n := one_le_classFactor_of_not_InC hC n

/-- **Monotonicity**: `τ ⪯ τ'` implies `Ψ₀(τ', n) ≤ Ψ₀(τ, n)`. -/
theorem psi0_anti {τ τ' : HState} (h : τ.Le τ') (n : ℕ) : psi0 τ' n ≤ psi0 τ n := by
  by_cases hb' : τ'.IsBad
  · simp [psi0_of_bad hb']
  have hb : ¬ τ.IsBad := fun hb => hb' (HState.isBad_mono h hb)
  simp only [psi0, hb', hb, ↓reduceIte, h.probes]
  refine mul_le_mul' (armedA_anti_C (ENNReal.ofReal_le_ofReal (coverC_mono h)) _ _)
    (ENNReal.ofReal_le_ofReal (mul_le_mul (classFactor_anti h hb' n)
      (pow_le_pow_of_le_one zeta_nonneg zeta_le_one h.tickets) (pow_nonneg zeta_nonneg _)
      (classFactor_nonneg τ n)))

/-- `g` is nondecreasing in `⪯`. -/
theorem gfun_mono {τ τ' : HState} (h : τ.Le τ') (n : ℕ) : gfun τ n ≤ gfun τ' n :=
  tsub_le_tsub_left (psi0_anti h n) 1

/-- Completing in two rounds is completing with the sum. -/
theorem HState.complete_add (σ : HState) (W W' : Multiset Addition) :
    σ.complete (W + W') = (σ.complete W).complete W' := by
  simp [HState.complete, Multiset.add_bind, add_assoc]

/-- A larger completion is higher in `⪯`. -/
theorem HState.complete_le_complete (σ : HState) {W W' : Multiset Addition} (h : W ≤ W') :
    (σ.complete W).Le (σ.complete W') := by
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [σ.complete_add]
  exact (σ.complete W).le_complete U

/-- Completions (disclosures, tagged selections, phantoms, pending elements) raise `g`: a larger completion
gives a larger `g`. -/
theorem gfun_complete_mono (τ : HState) (W W' : Multiset Addition) (h : W ≤ W') (n : ℕ) :
    gfun (τ.complete W) n ≤ gfun (τ.complete W') n :=
  gfun_mono (τ.complete_le_complete h) n

/-- **One more step**: `Ψ₀(τ, n+1) ≤ Ψ₀(τ, n)`, from `armedA_step`, `M_{n+1}/M_n ≤ 1 + ν/2`, `θ ≤ 1` and
`(1 − ν)²(1 + ν/2) ≤ 1`. -/
theorem psi0_succ_le (τ : HState) (n : ℕ) (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ psi0 τ n := by
  unfold psi0
  split_ifs
  · exact le_rfl
  set A := armedA (ENNReal.ofReal τ.coverC) τ.probes
  set z := zeta ^ τ.ticketCount
  have hz : 0 ≤ z := pow_nonneg zeta_nonneg _
  have hFz : 0 ≤ classFactor τ n * z := mul_nonneg (classFactor_nonneg τ n) hz
  have hA : A (n + 1) ≤ ENNReal.ofReal ((1 - nu) ^ 2) * A n := by
    rw [← one_sub_gammaStar]; exact armedA_step _ _ _ hb
  calc A (n + 1) * ENNReal.ofReal (classFactor τ (n + 1) * z)
      ≤ ENNReal.ofReal ((1 - nu) ^ 2) * A n * ENNReal.ofReal ((1 + nu / 2) * (classFactor τ n * z)) := by
        rw [← mul_assoc]
        exact mul_le_mul' hA (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (classFactor_succ_le τ n) hz))
    _ = A n * ENNReal.ofReal ((1 - nu) ^ 2 * (1 + nu / 2) * (classFactor τ n * z)) := by
        rw [mul_assoc ((1 - nu) ^ 2), ENNReal.ofReal_mul (sq_nonneg _)]
        ring
    _ ≤ A n * ENNReal.ofReal (classFactor τ n * z) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_left hFz one_sub_nu_sq_mul_le_one)) _

/-- One more step raises `g`. -/
theorem gfun_le_succ (τ : HState) (n : ℕ) (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    gfun τ n ≤ gfun τ (n + 1) :=
  tsub_le_tsub_left (psi0_succ_le τ n hb) 1

/-! ## Label invariance

`Ψ₀` reads a disclosure only through its view and a pending element only through its view and its shielded views:
the ids of pending elements and the tags of disclosures matter only through the shield. `HState.LabelEquiv` records
this, and `LabelEquiv.psi0_eq` is the invariance. -/

namespace HState

/-- `opened` depends on the disclosures only through their views. -/
theorem openedIn_eq_map (vs : Multiset Disclosure) (I : Inst) (c : FTree) :
    openedIn vs I c = {t | ∃ w ∈ vs.map Disclosure.view, w.1 = I ∧ w.2 c = t} := by
  ext t
  simp [openedIn]

theorem openedIn_congr {vs vs' : Multiset Disclosure} (h : vs'.map Disclosure.view = vs.map Disclosure.view) :
    openedIn vs' = openedIn vs := by
  funext I c
  rw [openedIn_eq_map, openedIn_eq_map, h]

/-- Two states agree up to labels: the same probes, flags, depths, markers, ticket count and bad flag, the same
disclosed views (tags aside), and pending elements that correspond with equal views and equal shielded views (ids and
tags aside). -/
structure LabelEquiv (σ σ' : HState) : Prop where
  probes : σ'.probes = σ.probes
  skH : σ'.skH = σ.skH
  pre : σ'.pre = σ.pre
  labH : σ'.labH = σ.labH
  depth : σ'.depth = σ.depth
  mark : σ'.mark = σ.mark
  tickets : σ'.ticketCount = σ.ticketCount
  bad : σ'.bad = σ.bad
  views : σ'.views.map Disclosure.view = σ.views.map Disclosure.view
  pending : ∀ e ∈ σ.pending, ∃ e' ∈ σ'.pending, e'.view = e.view ∧
    (σ'.viewsFor e').map Disclosure.view = (σ.viewsFor e).map Disclosure.view
  pending' : ∀ e' ∈ σ'.pending, ∃ e ∈ σ.pending, e'.view = e.view ∧
    (σ'.viewsFor e').map Disclosure.view = (σ.viewsFor e).map Disclosure.view

namespace LabelEquiv

variable {σ σ' : HState}

theorem symm (h : LabelEquiv σ σ') : LabelEquiv σ' σ where
  probes := h.probes.symm
  skH := h.skH.symm
  pre := h.pre.symm
  labH := h.labH.symm
  depth := h.depth.symm
  mark := h.mark.symm
  tickets := h.tickets.symm
  bad := h.bad.symm
  views := h.views.symm
  pending e' he' := (h.pending' e' he').imp fun _ ⟨he, hv, hw⟩ => ⟨he, hv.symm, hw.symm⟩
  pending' e he := (h.pending e he).imp fun _ ⟨he', hv, hw⟩ => ⟨he', hv.symm, hw.symm⟩

theorem availIn_eq (h : LabelEquiv σ σ') {vs vs' : Multiset Disclosure}
    (hv : vs'.map Disclosure.view = vs.map Disclosure.view) : σ'.availIn vs' = σ.availIn vs := by
  funext I c
  simp only [availIn, labIn, openedIn_congr hv, h.skH, h.pre, h.labH]

theorem opcIn_eq (h : LabelEquiv σ σ') {vs vs' : Multiset Disclosure}
    (hv : vs'.map Disclosure.view = vs.map Disclosure.view) : σ'.opcIn vs' = σ.opcIn vs := by
  funext I c
  simp only [opcIn, labIn, h.availIn_eq hv, openedIn_congr hv, h.skH, h.pre, h.labH]

theorem covered_iff (h : LabelEquiv σ σ') {e e' : PendingElt} (hv : e'.view = e.view)
    (hw : (σ'.viewsFor e').map Disclosure.view = (σ.viewsFor e).map Disclosure.view) :
    σ'.Covered e' ↔ σ.Covered e := by
  simp only [Covered, h.availIn_eq hw, hv]

theorem near_iff (h : LabelEquiv σ σ') {e e' : PendingElt} (hv : e'.view = e.view)
    (hw : (σ'.viewsFor e').map Disclosure.view = (σ.viewsFor e).map Disclosure.view) :
    σ'.Near e' ↔ σ.Near e := by
  simp only [Near, h.availIn_eq hw, h.opcIn_eq hw, hv]

theorem isBad (h : LabelEquiv σ σ') (hb : σ.IsBad) : σ'.IsBad := by
  rcases hb with hb | ⟨e, he, hc⟩ | ⟨t, ht, ho⟩ | ⟨ℓ, i, hd, hm⟩
  · exact Or.inl (h.bad ▸ hb)
  · obtain ⟨e', he', hv, hw⟩ := h.pending e he
    exact Or.inr (Or.inl ⟨e', he', (h.covered_iff hv hw).2 hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, h.pre ▸ ht, by rwa [openedIn_congr h.views]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ℓ, i, h.depth ▸ hd, h.mark ▸ hm⟩))

theorem isBad_iff (h : LabelEquiv σ σ') : σ'.IsBad ↔ σ.IsBad := ⟨h.symm.isBad, h.isBad⟩

theorem inA (h : LabelEquiv σ σ') (hA : σ.InA) : σ'.InA := by
  obtain ⟨hb, ⟨e, he, hn⟩ | ⟨ℓ, hd, hm⟩⟩ := hA
  · obtain ⟨e', he', hv, hw⟩ := h.pending e he
    exact ⟨h.isBad_iff.not.2 hb, Or.inl ⟨e', he', (h.near_iff hv hw).2 hn⟩⟩
  · exact ⟨h.isBad_iff.not.2 hb, Or.inr ⟨ℓ, h.depth ▸ hd, h.mark ▸ hm⟩⟩

theorem inA_iff (h : LabelEquiv σ σ') : σ'.InA ↔ σ.InA := ⟨h.symm.inA, h.inA⟩

theorem inC_iff (h : LabelEquiv σ σ') : σ'.InC ↔ σ.InC := by
  simp only [InC, h.isBad_iff, h.depth]

theorem inU_iff (h : LabelEquiv σ σ') : σ'.InU ↔ σ.InU := by
  simp only [InU, h.isBad_iff, h.inA_iff, h.inC_iff]

theorem touched_eq (h : LabelEquiv σ σ') : σ'.touched = σ.touched := by
  have hI : σ'.views.map (fun d => d.view.1) = σ.views.map (fun d => d.view.1) := by
    simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map Prod.fst) h.views
  simp only [touched, hI, h.skH, h.pre, h.labH]

theorem padA_eq (h : LabelEquiv σ σ') : σ'.padA = σ.padA := by
  funext I c
  simp only [padA, h.availIn_eq h.views]

theorem padG_eq (h : LabelEquiv σ σ') : σ'.padG = σ.padG := by
  funext I c
  simp only [padG, h.padA_eq, h.availIn_eq h.views, h.opcIn_eq h.views]

theorem coverC_eq (h : LabelEquiv σ σ') : σ'.coverC = σ.coverC := by
  simp only [coverC, h.touched_eq, h.padA_eq]

theorem coverHat_eq (h : LabelEquiv σ σ') : σ'.coverHat = σ.coverHat := by
  simp only [coverHat, coverNearCount, h.touched_eq, h.padA_eq, h.padG_eq]

end LabelEquiv

end HState

open Classical in
/-- **Label invariance**: `Ψ₀` is the same at states equal up to labels. -/
theorem HState.LabelEquiv.psi0_eq {σ σ' : HState} (h : σ.LabelEquiv σ') (n : ℕ) : psi0 σ' n = psi0 σ n := by
  simp only [psi0, classFactor, HState.cR, HState.cHat, h.isBad_iff, h.inC_iff, h.inU_iff, h.coverC_eq,
    h.coverHat_eq, h.probes, h.tickets]

/-- Erasing a disclosure other than the one appended commutes with appending, up to views. -/
theorem map_view_erase_add_singleton (s : Multiset Disclosure) {a d : Disclosure} (hd : d ≠ a) :
    ((s + {a}).erase d).map Disclosure.view = (s.erase d).map Disclosure.view + {a.view} := by
  rw [Multiset.add_comm, Multiset.singleton_add, Multiset.erase_cons_tail s hd.symm, Multiset.map_cons,
    ← Multiset.singleton_add, Multiset.add_comm]

/-- Appending a disclosure and erasing it gives back the disclosures. -/
theorem erase_add_singleton_self (s : Multiset Disclosure) (a : Disclosure) : (s + {a}).erase a = s := by
  rw [Multiset.add_comm, Multiset.singleton_add, Multiset.erase_cons_head]

/-- Erasing a present disclosure and appending its view gives back the views. -/
theorem map_view_erase_add_of_mem {s : Multiset Disclosure} {d : Disclosure} (hd : d ∈ s) :
    (s.erase d).map Disclosure.view + {d.view} = s.map Disclosure.view := by
  conv_rhs => rw [← Multiset.cons_erase hd]
  rw [Multiset.map_cons, ← Multiset.singleton_add, Multiset.add_comm]

/-- The phantom completion and the tagged completion of the landed digest are equal up to labels. -/
theorem labelEquiv_phantom_tagged (τ : HState) (m : Message) (R : Randomness) (v : View)
    (hτ : τ.PhantomsDisclosed) (hmR : ∀ e ∈ τ.pending, e.id ≠ .real m R) :
    (τ.complete {Addition.phantom v}).LabelEquiv
      ((τ.landDigest m R v).complete {Addition.tagged ⟨.real m R, v⟩}) := by
  set X := τ.complete {Addition.phantom v}
  set Y := (τ.landDigest m R v).complete {Addition.tagged ⟨.real m R, v⟩}
  have hXv : X.views = τ.views + {⟨v, .sel ⟨.phantom, v⟩⟩} := by simp [X, HState.complete, Addition.discs]
  have hXp : X.pending = τ.pending + {⟨.phantom, v⟩} := by simp [X, HState.complete, Addition.pends]
  have hYv : Y.views = τ.views + {⟨v, .sel ⟨.real m R, v⟩⟩} := by
    simp [Y, HState.complete, HState.landDigest, Addition.discs]
  have hYp : Y.pending = ⟨.real m R, v⟩ ::ₘ τ.pending := by
    simp [Y, HState.complete, HState.landDigest, Addition.pends]
  -- the two added pending elements are shielded from exactly their own disclosure
  have hnew : (Y.viewsFor ⟨.real m R, v⟩).map Disclosure.view =
      (X.viewsFor ⟨.phantom, v⟩).map Disclosure.view := by
    simp only [HState.viewsFor, hXv, hYv, erase_add_singleton_self]
  -- the pending elements of `τ` see the same views
  have hold : ∀ e ∈ τ.pending, (Y.viewsFor e).map Disclosure.view = (X.viewsFor e).map Disclosure.view := by
    intro e he
    have hR : (⟨e.view, .sel e⟩ : Disclosure) ≠ ⟨v, .sel ⟨.real m R, v⟩⟩ := fun heq =>
      hmR e he (by simp only [Disclosure.mk.injEq, Tag.sel.injEq] at heq; rw [heq.2])
    simp only [HState.viewsFor, hXv, hYv, map_view_erase_add_singleton _ hR]
    by_cases hph : e = ⟨.phantom, v⟩
    · subst hph
      have hmem : (⟨v, .sel ⟨.phantom, v⟩⟩ : Disclosure) ∈ τ.views :=
        Multiset.count_pos.1 ((Multiset.count_pos.2 he).trans_le (hτ v))
      rw [erase_add_singleton_self, ← map_view_erase_add_of_mem hmem]
    · have hP : (⟨e.view, .sel e⟩ : Disclosure) ≠ ⟨v, .sel ⟨.phantom, v⟩⟩ := fun heq =>
        hph (by simp only [Disclosure.mk.injEq, Tag.sel.injEq] at heq; exact heq.2)
      rw [map_view_erase_add_singleton _ hP]
  refine
    { probes := rfl, skH := rfl, pre := rfl, labH := rfl, depth := rfl, mark := rfl, tickets := rfl, bad := rfl
      views := by simp [hXv, hYv]
      pending := fun e he => ?_
      pending' := fun e he => ?_ }
  · rw [hXp, Multiset.mem_add, Multiset.mem_singleton] at he
    rcases he with he | rfl
    · exact ⟨e, hYp ▸ Multiset.mem_cons_of_mem he, rfl, hold e he⟩
    · exact ⟨⟨.real m R, v⟩, hYp ▸ Multiset.mem_cons_self _ _, rfl, hnew⟩
  · rw [hYp, Multiset.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨⟨.phantom, v⟩, hXp ▸ Multiset.mem_add.2 (Or.inr (Multiset.mem_singleton_self _)), rfl, hnew⟩
    · exact ⟨e, hXp ▸ Multiset.mem_add.2 (Or.inl he), rfl, hold e he⟩

/-- **Label invariance**: `Ψ₀` sees a pending
element only through its view and shield, so a landed pending element disclosed with its own tag is a phantom
(stated as the inequality the consumers use). Restricted to completed states whose pending phantoms have their
own disclosures and with no pending copy of `(m, R)`. -/
theorem psi0_phantom_le_tagged (τ : HState) (m : Message) (R : Randomness) (v : View) (n : ℕ)
    (hτ : τ.PhantomsDisclosed) (hmR : ∀ e ∈ τ.pending, e.id ≠ .real m R) :
    psi0 (τ.complete {Addition.phantom v}) n ≤
      psi0 ((τ.landDigest m R v).complete {Addition.tagged ⟨.real m R, v⟩}) n :=
  ((labelEquiv_phantom_tagged τ m R v hτ hmR).psi0_eq n).ge

end leanSphincs.Rom
