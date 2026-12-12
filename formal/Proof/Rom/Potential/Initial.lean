module

public import Proof.Rom.Potential.Obl

@[expose] public section

/-!
# The initial completion

The risk-to-go at the initial state, bounded by the numeric obligation plus small terms.

At `HState.init` there is no cache, so `T = ∅`, and the completion is `N` uniform views and `Y ∼ Bin(x, p_Y)`
phantoms. Its states are flag-free, with no depth, marker or ticket, so a completion is of class U unless some
phantom copy is Covered or near (`initComplete_inU`). In class U, `g(τ, x) ≤ Φ⁺(c, ĉ, xν)` (the envelope
`gfun_init_le_PhiPlus`: `B(0, x) ≥ P(u)`, `(1 − C)^x ≥ D(c, u)` and `M_x ≥ 1 + h`).

For the phantom term a phantom copy is Covered or near only if its view is cover-or-near (`CoverNearV`)
at the views of the other disclosures, which `card_coverNearV_le` counts by `(k + 1) Σ_I r_I^k` (`r_I` the views at
instance `I`). The phantoms are exchangeable (`phantomsAvg_coverNear`), so the expected number of such copies among
`y + 1` phantoms is `y + 1` times the probability for one phantom against `N + y` uniform views, and that is a
binomial moment of the load of one instance (`viewsAvg_instCount`).

`risk_init_le` assembles these for any payment coin `p_Y`. With `Y` truncated at `64` (the views of `Y ≤ 64`
phantoms are dominated by `64` more uniform views), the risk at the initial state is at most
`P(Y ≥ 65) + E_{Λ^{N+64}}[Φ⁺] + K·E[Y]`, with `K` a bound on the per-phantom term.
-/

open ENNReal

namespace leanSphincs.Rom

variable [Params]

open Base.Domination LoopWalk

/-! ## The views of a completion -/

/-- The view an addition discloses. -/
def Addition.viewOf : Addition → View
  | .uniform v => v
  | .tagged e => e.view
  | .phantom u => u

theorem Addition.discs_map_view (a : Addition) : a.discs.map Disclosure.view = {a.viewOf} := by
  cases a <;> rfl

/-- The disclosed views of a completion. -/
def viewKey (W : Multiset Addition) : Multiset View := W.map Addition.viewOf

@[simp] theorem viewKey_zero : viewKey 0 = 0 := rfl

@[simp] theorem viewKey_add (W W' : Multiset Addition) : viewKey (W + W') = viewKey W + viewKey W' :=
  Multiset.map_add _ _ _

@[simp] theorem viewKey_singleton (a : Addition) : viewKey {a} = {a.viewOf} := rfl

theorem init_complete_views_map (W : Multiset Addition) :
    (HState.init.complete W).views.map Disclosure.view = viewKey W := by
  simp only [HState.complete, HState.init, zero_add, Multiset.map_bind, Addition.discs_map_view, viewKey]
  exact Multiset.bind_singleton _ _

/-! ## `c` and `ĉ` see only the views and the flags -/

namespace HState

variable {σ σ' : HState}

theorem availIn_congr (hs : σ'.skH = σ.skH) (hp : σ'.pre = σ.pre) (hl : σ'.labH = σ.labH)
    {vs vs' : Multiset Disclosure} (hv : vs'.map Disclosure.view = vs.map Disclosure.view) :
    σ'.availIn vs' = σ.availIn vs := by
  funext I c
  simp only [availIn, labIn, openedIn_congr hv, hs, hp, hl]

theorem opcIn_congr (hs : σ'.skH = σ.skH) (hp : σ'.pre = σ.pre) (hl : σ'.labH = σ.labH)
    {vs vs' : Multiset Disclosure} (hv : vs'.map Disclosure.view = vs.map Disclosure.view) :
    σ'.opcIn vs' = σ.opcIn vs := by
  funext I c
  simp only [opcIn, labIn, availIn_congr hs hp hl hv, openedIn_congr hv, hs, hp, hl]

/-- `C` and `Ĉ` depend on a state only through its disclosed views and its flags. -/
theorem cover_congr (hv : σ'.views.map Disclosure.view = σ.views.map Disclosure.view) (hs : σ'.skH = σ.skH)
    (hp : σ'.pre = σ.pre) (hl : σ'.labH = σ.labH) : σ'.coverC = σ.coverC ∧ σ'.coverHat = σ.coverHat := by
  have hI : σ'.views.map (fun d => d.view.1) = σ.views.map (fun d => d.view.1) := by
    simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map Prod.fst) hv
  have ht : σ'.touched = σ.touched := by simp only [touched, hI, hs, hp, hl]
  have ha : σ'.padA = σ.padA := by
    funext I c
    simp only [padA, availIn_congr hs hp hl hv]
  have hg : σ'.padG = σ.padG := by
    funext I c
    simp only [padG, ha, availIn_congr hs hp hl hv, opcIn_congr hs hp hl hv]
  exact ⟨by simp only [coverC, ht, ha], by simp only [coverHat, coverNearCount, ht, ha, hg]⟩

end HState

/-- At the initial completion, `c` and `ĉ` depend only on the disclosed views. -/
theorem init_cover_congr {W W' : Multiset Addition} (h : viewKey W' = viewKey W) :
    (HState.init.complete W').cR = (HState.init.complete W).cR ∧
      (HState.init.complete W').cHat = (HState.init.complete W).cHat := by
  obtain ⟨h1, h2⟩ := HState.cover_congr (σ := HState.init.complete W) (σ' := HState.init.complete W')
    (by rw [init_complete_views_map, init_complete_views_map, h]) rfl rfl rfl
  exact ⟨by rw [HState.cR, h1, HState.cR], by rw [HState.cHat, h2, HState.cHat]⟩

/-! ## Averages over views and phantoms -/

theorem viewsAvg_add (k : ℕ) (F G : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    viewsAvg k (fun W => F W + G W) d = viewsAvg k F d + viewsAvg k G d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => simp only [viewsAvg, ih, freshAvg_add]

theorem phantomsAvg_add (y : ℕ) (F G : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    phantomsAvg y (fun W => F W + G W) d = phantomsAvg y F d + phantomsAvg y G d := by
  induction y generalizing d with
  | zero => rfl
  | succ y ih => simp only [phantomsAvg, ih, freshAvg_add]

theorem viewsAvg_const_mul (k : ℕ) (c : ℝ≥0∞) (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    viewsAvg k (fun W => c * F W) d = c * viewsAvg k F d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => simp only [viewsAvg, ih, freshAvg_mul]

theorem viewsAvg_finset_sum {ι : Type} (s : Finset ι) (k : ℕ) (F : ι → Multiset Addition → ℝ≥0∞)
    (d : Multiset Addition) : viewsAvg k (fun W => ∑ i ∈ s, F i W) d = ∑ i ∈ s, viewsAvg k (F i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using congrFun (viewsAvg_const k 0) d
  | insert i s hi ih => simp only [Finset.sum_insert hi, viewsAvg_add, ih]

/-- `N` uniform views, then `y` more: `N + y` uniform views. -/
theorem viewsAvg_viewsAvg (N y : ℕ) (G : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    viewsAvg N (viewsAvg y G) d = viewsAvg (y + N) G d := by
  induction N generalizing d with
  | zero => rfl
  | succ N ih =>
    rw [show y + (N + 1) = y + N + 1 from rfl]
    simp only [viewsAvg, ih]

theorem phantomsAvg_le_const {F : Multiset Addition → ℝ≥0∞} {a : ℝ≥0∞} (h : ∀ W, F W ≤ a) (y : ℕ)
    (d : Multiset Addition) : phantomsAvg y F d ≤ a := by
  induction y generalizing d with
  | zero => exact h d
  | succ y ih =>
    calc phantomsAvg (y + 1) F d ≤ freshAvg (Finset.univ : Finset View) fun _ => a :=
          freshAvg_mono _ fun v _ => ih _
      _ = a := freshAvg_const _ Finset.univ_nonempty _

theorem viewsAvg_le_const' {F : Multiset Addition → ℝ≥0∞} {a : ℝ≥0∞} (h : ∀ W, F W ≤ a) (k : ℕ)
    (d : Multiset Addition) : viewsAvg k F d ≤ a := by
  induction k generalizing d with
  | zero => exact h d
  | succ k ih =>
    calc viewsAvg (k + 1) F d ≤ freshAvg (Finset.univ : Finset View) fun _ => a :=
          freshAvg_mono _ fun v _ => ih _
      _ = a := freshAvg_const _ Finset.univ_nonempty _

/-- Monotonicity of `viewsAvg` along an invariant `P k W` of the states with `k` views still to add. -/
theorem viewsAvg_le_of_inv (P : ℕ → Multiset Addition → Prop)
    (hP : ∀ k W v, P (k + 1) W → P k (W + {Addition.uniform v})) {F G : Multiset Addition → ℝ≥0∞}
    (h : ∀ W, P 0 W → F W ≤ G W) (k : ℕ) {d : Multiset Addition} (hd : P k d) :
    viewsAvg k F d ≤ viewsAvg k G d := by
  induction k generalizing d with
  | zero => exact h d hd
  | succ k ih => exact freshAvg_mono _ fun v _ => ih (hP k d v hd)

/-- `viewsAvg` respects pointwise equality along an invariant. -/
theorem viewsAvg_congr_of_inv (P : ℕ → Multiset Addition → Prop)
    (hP : ∀ k W v, P (k + 1) W → P k (W + {Addition.uniform v})) {F G : Multiset Addition → ℝ≥0∞}
    (h : ∀ W, P 0 W → F W = G W) (k : ℕ) {d : Multiset Addition} (hd : P k d) :
    viewsAvg k F d = viewsAvg k G d :=
  le_antisymm (viewsAvg_le_of_inv P hP (fun W hW => (h W hW).le) k hd)
    (viewsAvg_le_of_inv P hP (fun W hW => (h W hW).ge) k hd)

/-- Monotonicity of `phantomsAvg` along an invariant. -/
theorem phantomsAvg_le_of_inv (P : ℕ → Multiset Addition → Prop)
    (hP : ∀ k W v, P (k + 1) W → P k (W + {Addition.phantom v})) {F G : Multiset Addition → ℝ≥0∞}
    (h : ∀ W, P 0 W → F W ≤ G W) (k : ℕ) {d : Multiset Addition} (hd : P k d) :
    phantomsAvg k F d ≤ phantomsAvg k G d := by
  induction k generalizing d with
  | zero => exact h d hd
  | succ k ih => exact freshAvg_mono _ fun v _ => ih (hP k d v hd)

/-! ### Functions of the disclosed views -/

/-- A function of the disclosed views. -/
def KeyInvariant (F : Multiset Addition → ℝ≥0∞) : Prop := ∀ W W', viewKey W = viewKey W' → F W = F W'

theorem viewsAvg_congr_key {F : Multiset Addition → ℝ≥0∞} (hF : KeyInvariant F) (k : ℕ)
    {d d' : Multiset Addition} (h : viewKey d = viewKey d') : viewsAvg k F d = viewsAvg k F d' := by
  induction k generalizing d d' with
  | zero => exact hF d d' h
  | succ k ih =>
    simp only [viewsAvg]
    congr 1
    funext v
    exact ih (by simp [h])

/-- For a function of the disclosed views, phantoms are uniform views. -/
theorem phantomsAvg_eq_viewsAvg {F : Multiset Addition → ℝ≥0∞} (hF : KeyInvariant F) (y : ℕ)
    (d : Multiset Addition) : phantomsAvg y F d = viewsAvg y F d := by
  induction y generalizing d with
  | zero => rfl
  | succ y ih =>
    simp only [phantomsAvg, viewsAvg]
    congr 1
    funext v
    rw [ih]
    exact viewsAvg_congr_key hF y (by simp [Addition.viewOf])

theorem phantomsAvg_eq_viewsAvg' {F : Multiset Addition → ℝ≥0∞} (hF : KeyInvariant F) (y : ℕ) :
    phantomsAvg y F = viewsAvg y F :=
  funext (phantomsAvg_eq_viewsAvg hF y)

/-! ## Cover-or-near against a multiset of views (flag-free states) -/

/-- The leaves of tree `c` opened at instance `I` by the views `O`. -/
def openF (O : Multiset View) (I : Inst) (c : FTree) : Finset FLeaf :=
  ((O.filter fun w => w.1 = I).map fun w => w.2 c).toFinset

/-- `r_I`: the number of views at instance `I`. -/
def instCount (I : Inst) (O : Multiset View) : ℕ := (O.filter fun w => w.1 = I).card

/-- The admissible leaves of tree `c` at instance `I`: the opened ones, or on the tree `c₀` (if any) their
siblings. -/
def slotF (O : Multiset View) (c₀ : Option FTree) (I : Inst) (c : FTree) : Finset FLeaf :=
  if c₀ = some c then (openF O I c).image sib else openF O I c

/-- A view is cover-or-near at the views `O` of a flag-free state: each tree's leaf is opened, except possibly on
one tree `c₀`, where it is the sibling of an opened leaf. -/
def CoverNearV (O : Multiset View) (v : View) : Prop := ∃ c₀ : Option FTree, ∀ c, v.2 c ∈ slotF O c₀ v.1 c

instance (O : Multiset View) : DecidablePred (CoverNearV O) := fun v => by
  unfold CoverNearV
  infer_instance

theorem card_openF_le (O : Multiset View) (I : Inst) (c : FTree) : (openF O I c).card ≤ instCount I O :=
  (Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le

theorem card_slotF_le (O : Multiset View) (c₀ : Option FTree) (I : Inst) (c : FTree) :
    (slotF O c₀ I c).card ≤ instCount I O := by
  unfold slotF
  split_ifs
  · exact Finset.card_image_le.trans (card_openF_le O I c)
  · exact card_openF_le O I c

/-- **The cover-or-near count**: at most `(k + 1) Σ_I r_I^k` views are cover-or-near at `O` (`k + 1` choices of
`c₀`, and for each instance at most `r_I` admissible leaves per tree). -/
theorem card_coverNearV_le (O : Multiset View) :
    (Finset.univ.filter (CoverNearV O)).card ≤ (forsTrees + 1) * ∑ I, instCount I O ^ forsTrees := by
  have hsub : Finset.univ.filter (CoverNearV O) ⊆ Finset.univ.biUnion fun c₀ : Option FTree =>
      Finset.univ.filter fun v : View => ∀ c, v.2 c ∈ slotF O c₀ v.1 c := by
    intro v hv
    obtain ⟨c₀, h⟩ := (Finset.mem_filter.1 hv).2
    exact Finset.mem_biUnion.2 ⟨c₀, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  have hc₀ : ∀ c₀ : Option FTree, (Finset.univ.filter fun v : View => ∀ c, v.2 c ∈ slotF O c₀ v.1 c).card ≤
      ∑ I, instCount I O ^ forsTrees := by
    intro c₀
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun I _ => ?_
    have hpi : (∑ f : FTree → FLeaf, if ∀ c, f c ∈ slotF O c₀ I c then 1 else 0) =
        (Fintype.piFinset (slotF O c₀ I)).card := by
      rw [← Finset.card_filter]
      congr 1
      ext f
      simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    calc ∏ c, (slotF O c₀ I c).card ≤ ∏ _c : FTree, instCount I O := by
          gcongr with c
          exact card_slotF_le O c₀ I c
      _ = instCount I O ^ forsTrees := by simp
  calc (Finset.univ.filter (CoverNearV O)).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ c₀ : Option FTree, (Finset.univ.filter fun v : View => ∀ c, v.2 c ∈ slotF O c₀ v.1 c).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c₀ : Option FTree, ∑ I, instCount I O ^ forsTrees := Finset.sum_le_sum fun c₀ _ => hc₀ c₀
    _ = (forsTrees + 1) * ∑ I, instCount I O ^ forsTrees := by simp

/-- The probability that a uniform kept view is cover-or-near at `O`: at most `(k + 1) Σ_I r_I^k / |views|`. -/
theorem freshAvg_coverNearV_le (O : Multiset View) :
    freshAvg (Finset.univ : Finset View) (fun v => if CoverNearV O v then 1 else 0) ≤
      ((forsTrees : ℝ≥0∞) + 1) * (Fintype.card View : ℝ≥0∞)⁻¹ * ∑ I, (instCount I O : ℝ≥0∞) ^ forsTrees := by
  unfold freshAvg
  rw [Finset.sum_boole, Finset.card_univ, mul_comm ((forsTrees : ℝ≥0∞) + 1), mul_assoc]
  gcongr
  have h := card_coverNearV_le O
  calc ((Finset.univ.filter (CoverNearV O)).card : ℝ≥0∞) ≤
        (((forsTrees + 1) * ∑ I, instCount I O ^ forsTrees : ℕ) : ℝ≥0∞) := by exact_mod_cast h
    _ = _ := by push_cast; ring

/-! ### A Covered or near phantom copy is cover-or-near -/

theorem init_complete_pending (W : Multiset Addition) :
    (HState.init.complete W).pending = W.bind Addition.pends := by
  simp [HState.complete, HState.init]

theorem mem_bind_pends {W : Multiset Addition} {e : PendingElt} (he : e ∈ W.bind Addition.pends) :
    ∃ u, e = ⟨.phantom, u⟩ ∧ Addition.phantom u ∈ W := by
  obtain ⟨a, ha, hea⟩ := Multiset.mem_bind.1 he
  cases a with
  | uniform v => simp [Addition.pends] at hea
  | tagged e' => simp [Addition.pends] at hea
  | phantom u => exact ⟨u, by simpa [Addition.pends] using hea, ha⟩

theorem openedIn_eq_openF (vs : Multiset Disclosure) (I : Inst) (c : FTree) :
    HState.openedIn vs I c = ↑(openF (vs.map Disclosure.view) I c) := by
  ext t
  simp [HState.openedIn, openF]
  constructor
  · rintro ⟨d, hd, h1, h2⟩
    exact ⟨d.view.2, ⟨d, hd, Prod.ext h1 rfl⟩, h2⟩
  · rintro ⟨b, ⟨a, ha, hab⟩, hbt⟩
    exact ⟨a, ha, by rw [hab], by rw [hab]; exact hbt⟩

/-- The shield of a phantom copy: its views are the disclosed views with one copy of its own removed. -/
theorem init_viewsFor_map {W : Multiset Addition} {u : View} (hu : Addition.phantom u ∈ W) :
    ((HState.init.complete W).viewsFor ⟨.phantom, u⟩).map Disclosure.view = (viewKey W).erase u := by
  have hmem : (⟨u, .sel ⟨.phantom, u⟩⟩ : Disclosure) ∈ (HState.init.complete W).views := by
    simp only [HState.complete, HState.init, zero_add]
    exact Multiset.mem_bind.2 ⟨_, hu, by simp [Addition.discs]⟩
  unfold HState.viewsFor
  rw [Multiset.map_erase_of_mem _ _ hmem, init_complete_views_map]

/-- At a flag-free initial completion, `avail` is `opened`. -/
theorem init_availIn (W : Multiset Addition) (vs : Multiset Disclosure) (I : Inst) (c : FTree) :
    (HState.init.complete W).availIn vs I c = HState.openedIn vs I c := by
  ext t
  simp [HState.availIn, HState.complete, HState.init]

/-- At a flag-free initial completion, a one-probe completable leaf is the sibling of an opened leaf. -/
theorem init_mem_opcIn {W : Multiset Addition} {vs : Multiset Disclosure} {I : Inst} {c : FTree} {t : FLeaf}
    (ht : t ∈ (HState.init.complete W).opcIn vs I c) : sib t ∈ HState.openedIn vs I c := by
  obtain ⟨hna, hcond⟩ := ht
  rw [init_availIn] at hna
  rcases hcond with (h | h | h) | h | h
  · exact h
  · rw [sib_sib] at h
    exact absurd h hna
  all_goals simp [HState.complete, HState.init] at h

/-- A Covered or near phantom copy of the initial completion has a cover-or-near view at the other views. -/
theorem coverNearV_of_init {W : Multiset Addition} {u : View} (hu : Addition.phantom u ∈ W)
    (h : (HState.init.complete W).Covered ⟨.phantom, u⟩ ∨ (HState.init.complete W).Near ⟨.phantom, u⟩) :
    CoverNearV ((viewKey W).erase u) u := by
  have hO : ∀ c t, t ∈ HState.openedIn ((HState.init.complete W).viewsFor ⟨.phantom, u⟩) u.1 c ↔
      t ∈ openF ((viewKey W).erase u) u.1 c := fun c t => by
    rw [openedIn_eq_openF, init_viewsFor_map hu, Finset.mem_coe]
  rcases h with hc | ⟨c₀, hc₀, hrest⟩
  · refine ⟨none, fun c => ?_⟩
    have := hc c
    rw [init_availIn] at this
    simpa [slotF] using (hO c _).1 this
  · refine ⟨some c₀, fun c => ?_⟩
    by_cases hcc : c = c₀
    · subst hcc
      have hs := (hO c _).1 (init_mem_opcIn hc₀)
      rw [slotF, ite_eq_left rfl, Finset.mem_image]
      exact ⟨_, hs, sib_sib _⟩
    · have := hrest c hcc
      rw [init_availIn] at this
      simpa [slotF, Ne.symm hcc] using (hO c _).1 this

/-! ## The phantom term -/

/-- The term of an addition at the disclosed views `O`: `1` for a phantom whose view is cover-or-near at the other
views `O − u`. -/
def phTerm (O : Multiset View) : Addition → ℝ≥0∞
  | .phantom u => if CoverNearV (O.erase u) u then 1 else 0
  | _ => 0

/-- The number of phantoms whose view is cover-or-near at the other disclosed views. -/
noncomputable def phantomBad (W : Multiset Addition) : ℝ≥0∞ := (W.map (phTerm (viewKey W))).sum

/-- A completion with a Covered or near pending element has a cover-or-near phantom. -/
theorem one_le_phantomBad {W : Multiset Addition}
    (h : ∃ e ∈ (HState.init.complete W).pending,
      (HState.init.complete W).Covered e ∨ (HState.init.complete W).Near e) :
    1 ≤ phantomBad W := by
  obtain ⟨e, he, hcn⟩ := h
  rw [init_complete_pending] at he
  obtain ⟨u, rfl, hu⟩ := mem_bind_pends he
  have h1 : phTerm (viewKey W) (Addition.phantom u) = 1 := ite_eq_left (coverNearV_of_init hu hcn)
  exact h1 ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hu)

/-- No phantom among the additions. -/
def NoPhantom (d : Multiset Addition) : Prop := ∀ a ∈ d, ∀ u, a ≠ Addition.phantom u

theorem NoPhantom.add_uniform {d : Multiset Addition} (hd : NoPhantom d) (v : View) :
    NoPhantom (d + {Addition.uniform v}) := by
  intro a ha u
  rcases Multiset.mem_add.1 ha with ha | ha
  · exact hd a ha u
  · rw [Multiset.mem_singleton.1 ha]
    nofun

theorem noPhantom_zero : NoPhantom 0 := fun _ h => absurd h (Multiset.notMem_zero _)

/-! ### The phantoms as a uniform function `Fin y → View` -/

/-- The phantoms with views `g`. -/
def phSum {k : ℕ} (g : Fin k → View) : Multiset Addition :=
  (Finset.univ : Finset (Fin k)).val.map fun j => Addition.phantom (g j)

theorem univ_val_map_insertNth {α β : Type} {k : ℕ} (j : Fin (k + 1)) (u : α) (g : Fin k → α) (f : α → β) :
    (Finset.univ : Finset (Fin (k + 1))).val.map (fun i => f (Fin.insertNth (α := fun _ => α) j u g i)) =
      f u ::ₘ (Finset.univ : Finset (Fin k)).val.map fun i => f (g i) := by
  rw [Fin.univ_succAbove _ j, Finset.cons_val, Multiset.map_cons, Fin.insertNth_apply_same, Finset.map_val,
    Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [Fin.insertNth_apply_succAbove]

theorem phSum_insertNth {k : ℕ} (j : Fin (k + 1)) (u : View) (g : Fin k → View) :
    phSum (j.insertNth u g) = Addition.phantom u ::ₘ phSum g :=
  univ_val_map_insertNth j u g Addition.phantom

theorem viewKey_phSum {k : ℕ} (g : Fin k → View) :
    viewKey (phSum g) = (Finset.univ : Finset (Fin k)).val.map g := by
  simp only [viewKey, phSum, Multiset.map_map, Function.comp_def, Addition.viewOf]

/-- The uniform average over `Fin (k + 1) → V` splits at any coordinate `j`. -/
theorem freshAvg_pi_insertNth {V : Type} [Fintype V] {k : ℕ} (j : Fin (k + 1))
    (H : (Fin (k + 1) → V) → ℝ≥0∞) :
    freshAvg (Finset.univ : Finset (Fin (k + 1) → V)) H =
      freshAvg (Finset.univ : Finset V) fun v =>
        freshAvg (Finset.univ : Finset (Fin k → V)) fun g => H (j.insertNth v g) := by
  have hsum : ∑ g : Fin (k + 1) → V, H g = ∑ v : V, ∑ g : Fin k → V, H (j.insertNth v g) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => V) j) _ _ fun _ => rfl).symm
  have hcard : ((Finset.univ : Finset (Fin (k + 1) → V)).card : ℝ≥0∞)⁻¹ =
      ((Finset.univ : Finset V).card : ℝ≥0∞)⁻¹ * ((Finset.univ : Finset (Fin k → V)).card : ℝ≥0∞)⁻¹ := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_succ', Nat.cast_mul]
    exact ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))
  unfold freshAvg
  rw [hsum, hcard, mul_assoc, Finset.mul_sum]

theorem freshAvg_pi_zero {V : Type} [Fintype V] (H : (Fin 0 → V) → ℝ≥0∞) :
    freshAvg (Finset.univ : Finset (Fin 0 → V)) H = H Fin.elim0 := by
  unfold freshAvg
  rw [Fintype.sum_unique, Finset.card_univ, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
  exact congrArg H (Subsingleton.elim _ _)

/-- `phantomsAvg` as the average over the views `g : Fin y → View` of the `y` phantoms. -/
theorem phantomsAvg_eq_pi (y : ℕ) (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    phantomsAvg y F d = freshAvg (Finset.univ : Finset (Fin y → View)) fun g => F (d + phSum g) := by
  induction y generalizing d with
  | zero =>
    rw [freshAvg_pi_zero]
    simp [phantomsAvg, phSum]
  | succ y ih =>
    rw [freshAvg_pi_insertNth 0]
    simp only [phantomsAvg]
    congr 1
    funext u
    rw [ih]
    congr 1
    funext g
    rw [phSum_insertNth, ← Multiset.singleton_add, add_assoc]

theorem freshAvg_finset_sum {V ι : Type} (U : Finset V) (s : Finset ι) (f : ι → V → ℝ≥0∞) :
    freshAvg U (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, freshAvg U (f i) := by
  unfold freshAvg
  rw [Finset.sum_comm, Finset.mul_sum]

/-- The probability that a uniform kept view is cover-or-near at the disclosed views of `W`. -/
noncomputable def coverNearProb (W : Multiset Addition) : ℝ≥0∞ :=
  freshAvg (Finset.univ : Finset View) fun v => if CoverNearV (viewKey W) v then 1 else 0

/-- **Exchangeability of the phantoms**: the expected number of cover-or-near phantoms among `y + 1` is `y + 1`
times the probability that one uniform view is cover-or-near at the other views. -/
theorem phantomsAvg_phantomBad (y : ℕ) {d : Multiset Addition} (hd : NoPhantom d) :
    phantomsAvg (y + 1) phantomBad d = (y + 1) * phantomsAvg y coverNearProb d := by
  have hQ : ∀ g : Fin (y + 1) → View, phantomBad (d + phSum g) = ∑ j, if CoverNearV
      ((viewKey d + (Finset.univ : Finset (Fin (y + 1))).val.map g).erase (g j)) (g j) then 1 else 0 := by
    intro g
    have hd0 : ∀ O, (d.map (phTerm O)).sum = 0 := fun O => by
      refine Multiset.sum_eq_zero fun t ht => ?_
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 ht
      cases a with
      | uniform v => rfl
      | tagged e => rfl
      | phantom u => exact absurd rfl (hd _ ha u)
    rw [phantomBad, viewKey_add, viewKey_phSum, Multiset.map_add, Multiset.sum_add, hd0, zero_add, phSum,
      Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    rfl
  rw [phantomsAvg_eq_pi, phantomsAvg_eq_pi]
  simp only [hQ]
  rw [freshAvg_finset_sum]
  have hj : ∀ j : Fin (y + 1),
      freshAvg (Finset.univ : Finset (Fin (y + 1) → View)) (fun g => if CoverNearV
        ((viewKey d + (Finset.univ : Finset (Fin (y + 1))).val.map g).erase (g j)) (g j) then 1 else 0) =
      freshAvg (Finset.univ : Finset (Fin y → View)) fun g => coverNearProb (d + phSum g) := by
    intro j
    rw [freshAvg_pi_insertNth j, freshAvg_comm]
    congr 1
    funext g
    unfold coverNearProb
    congr 1
    funext v
    rw [show (Finset.univ : Finset (Fin (y + 1))).val.map (j.insertNth v g) =
        v ::ₘ (Finset.univ : Finset (Fin y)).val.map g from univ_val_map_insertNth j v g id,
      Fin.insertNth_apply_same,
      Multiset.erase_add_right_pos _ (Multiset.mem_cons_self _ _), Multiset.erase_cons_head, viewKey_add,
      viewKey_phSum]
  simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-! ## The load of one instance is binomial -/

@[simp] theorem instCount_zero (I : Inst) : instCount I 0 = 0 := rfl

theorem instCount_add_singleton (I : Inst) (O : Multiset View) (w : View) :
    instCount I (O + {w}) = instCount I O + if w.1 = I then 1 else 0 := by
  unfold instCount
  rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton]
  split_ifs <;> simp

/-- `2^-b`, the probability that a uniform kept view is at a given instance. -/
noncomputable def qInst : ℝ≥0∞ := (Fintype.card Inst : ℝ≥0∞)⁻¹

theorem freshAvg_ite_inst (I : Inst) (A B : ℝ≥0∞) :
    freshAvg (Finset.univ : Finset View) (fun v => if v.1 = I then A else B) = qInst * A + (1 - qInst) * B := by
  set L := Fintype.card Inst
  set X := Fintype.card (FTree → FLeaf)
  have hL : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hX : (X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hL1 : 1 ≤ L := Fintype.card_pos
  have hI : ∑ I' : Inst, (if I' = I then A else B) = A + ((L - 1 : ℕ) : ℝ≥0∞) * B := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I), ite_eq_left rfl,
      Finset.sum_congr rfl fun I' hI' => ite_eq_right (Finset.ne_of_mem_erase hI'), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ I), nsmul_eq_mul, Finset.card_univ]
  have hsum : ∑ v : View, (if v.1 = I then A else B) = X * (A + ((L - 1 : ℕ) : ℝ≥0∞) * B) := by
    rw [Fintype.sum_prod_type]
    calc ∑ I' : Inst, ∑ f : FTree → FLeaf, (if (I', f).1 = I then A else B)
        = ∑ I' : Inst, (X : ℝ≥0∞) * (if I' = I then A else B) :=
          Finset.sum_congr rfl fun I' _ =>
            (Finset.sum_const (if I' = I then A else B)).trans (by rw [Finset.card_univ, nsmul_eq_mul])
      _ = X * (A + ((L - 1 : ℕ) : ℝ≥0∞) * B) := by rw [← Finset.mul_sum, hI]
  have hq : ((L - 1 : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ = 1 - (L : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.natCast_sub, Nat.cast_one, ENNReal.sub_mul fun _ _ => ENNReal.inv_ne_top.2 hL,
      ENNReal.mul_inv_cancel hL (ENNReal.natCast_ne_top _), one_mul]
  unfold freshAvg qInst
  rw [hsum, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hL) (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc, ← mul_assoc _ (X : ℝ≥0∞),
    ENNReal.inv_mul_cancel hX (ENNReal.natCast_ne_top _), one_mul, mul_add, ← hq]
  ring

/-- **The load of an instance** is `Bin(k, 2^-b)` after `k` uniform views. -/
theorem viewsAvg_instCount (I : Inst) (G : ℕ → ℝ≥0∞) (k : ℕ) (d : Multiset Addition) :
    viewsAvg k (fun W => G (instCount I (viewKey W))) d =
      binomAvg k qInst (fun r => G (r + instCount I (viewKey d))) := by
  induction k generalizing d with
  | zero => simp [viewsAvg, binomAvg]
  | succ k ih =>
    rw [binomAvg_succ]
    simp only [viewsAvg, ih, viewKey_add, viewKey_singleton, Addition.viewOf, instCount_add_singleton]
    have h : ∀ v : View, binomAvg k qInst (fun r => G (r + (instCount I (viewKey d) + if v.1 = I then 1 else 0))) =
        if v.1 = I then binomAvg k qInst (fun y => G (y + 1 + instCount I (viewKey d)))
        else binomAvg k qInst (fun r => G (r + instCount I (viewKey d))) := by
      intro v
      split_ifs
      · congr 1
        funext r
        congr 1
        omega
      · simp
    simp only [h, freshAvg_ite_inst]

/-! ## Binomial facts -/

section Binomial

omit [Params]

theorem binomAvg_add (n : ℕ) (p : ℝ≥0∞) (F G : ℕ → ℝ≥0∞) :
    binomAvg n p (fun y => F y + G y) = binomAvg n p F + binomAvg n p G := by
  simp only [binomAvg, mul_add, Finset.sum_add_distrib]

theorem binomAvg_mul_const (n : ℕ) (p : ℝ≥0∞) (F : ℕ → ℝ≥0∞) (c : ℝ≥0∞) :
    binomAvg n p (fun y => F y * c) = binomAvg n p F * c := by
  simp only [binomAvg, Finset.sum_mul, mul_assoc]

/-- `E[Y] = np` for `Y ∼ Bin(n, p)`. -/
theorem binomAvg_id (n : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) : binomAvg n p (fun y => (y : ℝ≥0∞)) = n * p := by
  induction n with
  | zero => simp [binomAvg]
  | succ n ih =>
    rw [binomAvg_succ]
    have h1 : binomAvg n p (fun y => ((y + 1 : ℕ) : ℝ≥0∞)) = n * p + 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
      rw [binomAvg_add, ih, binomAvg_const n hp]
    rw [h1, ih]
    calc p * (n * p + 1) + (1 - p) * (n * p) = (p + (1 - p)) * (n * p) + p := by ring
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * p := by
          rw [add_tsub_cancel_of_le hp, one_mul]
          push_cast
          ring

/-- **The binomial tail**: `P(Y ≥ k) ≤ C(n, k) p^k` (a union bound over the `k`-sets of trials). -/
theorem binomAvg_tail_le (n k : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) :
    binomAvg n p (fun y => if k ≤ y then 1 else 0) ≤ n.choose k * p ^ k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binomAvg]
  | succ n ih =>
    cases k with
    | zero => simp [binomAvg_const _ hp]
    | succ k =>
      rw [binomAvg_succ]
      have h1 : (fun y => if k + 1 ≤ y + 1 then (1 : ℝ≥0∞) else 0) = fun y => if k ≤ y then 1 else 0 := by
        funext y
        simp
      rw [h1]
      calc p * binomAvg n p (fun y => if k ≤ y then 1 else 0) +
            (1 - p) * binomAvg n p (fun y => if k + 1 ≤ y then 1 else 0)
          ≤ p * (n.choose k * p ^ k) + 1 * (n.choose (k + 1) * p ^ (k + 1)) := by
            gcongr
            · exact ih k
            · exact tsub_le_self
            · exact ih (k + 1)
        _ = ((n + 1).choose (k + 1) : ℝ≥0∞) * p ^ (k + 1) := by
            rw [Nat.choose_succ_succ', Nat.cast_add]
            ring

/-- A binomial moment against the Poisson-type weights: `C(M, r) q^r (1 − q)^{M−r} ≤ μ^r / r!` for `Mq ≤ μ`. -/
theorem binomAvg_pow_le_sum (M k : ℕ) {q μ : ℝ} (hq0 : 0 ≤ q) (hμ : M * q ≤ μ) :
    binomAvg M (ENNReal.ofReal q) (fun r => (r : ℝ≥0∞) ^ k) ≤
      ENNReal.ofReal (∑ r ∈ Finset.range (M + 1), μ ^ r * r ^ k / r.factorial) := by
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
  rw [binomAvg, ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
  refine Finset.sum_le_sum fun r _ => ?_
  have hc : (M.choose r : ℝ) * q ^ r ≤ μ ^ r / r.factorial := by
    calc (M.choose r : ℝ) * q ^ r ≤ (M : ℝ) ^ r / r.factorial * q ^ r :=
          mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r M) (by positivity)
      _ = (M * q) ^ r / r.factorial := by rw [mul_pow]; ring
      _ ≤ μ ^ r / r.factorial := by gcongr
  calc (M.choose r : ℝ≥0∞) * ENNReal.ofReal q ^ r * (1 - ENNReal.ofReal q) ^ (M - r) * (r : ℝ≥0∞) ^ k
      ≤ (M.choose r : ℝ≥0∞) * ENNReal.ofReal q ^ r * 1 * (r : ℝ≥0∞) ^ k := by
        gcongr
        exact pow_le_one₀ bot_le tsub_le_self
    _ = ENNReal.ofReal ((M.choose r : ℝ) * q ^ r * r ^ k) := by
        rw [mul_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow hq0, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (μ ^ r * r ^ k / r.factorial) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (M.choose r : ℝ) * q ^ r * r ^ k ≤ μ ^ r / r.factorial * r ^ k := by gcongr
          _ = μ ^ r * r ^ k / r.factorial := by ring

/-- The tail of `Σ_r μ^r r^k / r!` beyond `R` is at most twice its term at `R`, when the term ratio
`μ (r + 1)^{k−1} / r^k` is at most `½` from `R` on (`2μ(R + 1)^k ≤ (R + 1) R^k`). -/
theorem sum_pow_div_factorial_le (M k R : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (hR : 1 ≤ R)
    (hRk : 2 * μ * ((R : ℝ) + 1) ^ k ≤ ((R : ℝ) + 1) * (R : ℝ) ^ k) :
    ∑ r ∈ Finset.range (M + 1), μ ^ r * r ^ k / r.factorial ≤
      ∑ r ∈ Finset.range R, μ ^ r * r ^ k / r.factorial + 2 * (μ ^ R * R ^ k / R.factorial) := by
  set T : ℕ → ℝ := fun r => μ ^ r * r ^ k / r.factorial with hT
  have hT0 : ∀ r, 0 ≤ T r := fun r => by positivity
  have hstep : ∀ r, R ≤ r → T (r + 1) ≤ T r / 2 := by
    intro r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le hR hr)
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have hrR : (R : ℝ) ≤ r := by exact_mod_cast hr
    have hpow : ((R : ℝ) * (r + 1)) ^ k ≤ (((R : ℝ) + 1) * r) ^ k :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) k
    have hkey : 2 * μ * ((r : ℝ) + 1) ^ k ≤ ((r : ℝ) + 1) * (r : ℝ) ^ k := by
      have hRk' : 0 < (R : ℝ) ^ k := by positivity
      rw [mul_pow, mul_pow] at hpow
      have h1 : 2 * μ * ((r : ℝ) + 1) ^ k * (R : ℝ) ^ k ≤ ((R : ℝ) + 1) * (R : ℝ) ^ k * (r : ℝ) ^ k := by
        calc 2 * μ * ((r : ℝ) + 1) ^ k * (R : ℝ) ^ k = 2 * μ * ((R : ℝ) ^ k * ((r : ℝ) + 1) ^ k) := by ring
          _ ≤ 2 * μ * (((R : ℝ) + 1) ^ k * (r : ℝ) ^ k) := by gcongr
          _ = 2 * μ * ((R : ℝ) + 1) ^ k * (r : ℝ) ^ k := by ring
          _ ≤ ((R : ℝ) + 1) * (R : ℝ) ^ k * (r : ℝ) ^ k := by gcongr
      have h2 : ((R : ℝ) + 1) * (R : ℝ) ^ k * (r : ℝ) ^ k ≤ ((r : ℝ) + 1) * (r : ℝ) ^ k * (R : ℝ) ^ k := by
        have : ((R : ℝ) + 1) ≤ (r : ℝ) + 1 := by linarith
        nlinarith [pow_nonneg hr0.le k, pow_nonneg hR0.le k, mul_nonneg (pow_nonneg hr0.le k) (pow_nonneg hR0.le k)]
      exact le_of_mul_le_mul_right (h1.trans h2) hRk'
    have hfac : ((r + 1).factorial : ℝ) = (r + 1) * r.factorial := by push_cast [Nat.factorial_succ]; ring
    simp only [hT, hfac, pow_succ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hf : (0 : ℝ) < r.factorial := by positivity
    have hμr : 0 ≤ μ ^ r := pow_nonneg hμ r
    push_cast
    have e : μ ^ r * (r : ℝ) ^ k / r.factorial * (((r : ℝ) + 1) * r.factorial) =
        μ ^ r * (((r : ℝ) + 1) * (r : ℝ) ^ k) := by
      field_simp
    rw [e]
    calc μ ^ r * μ * ((r : ℝ) + 1) ^ k * 2 = μ ^ r * (2 * μ * ((r : ℝ) + 1) ^ k) := by ring
      _ ≤ μ ^ r * (((r : ℝ) + 1) * (r : ℝ) ^ k) := mul_le_mul_of_nonneg_left hkey hμr
  have hgeom : ∀ i, T (R + i) ≤ (1 / 2) ^ i * T R := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc T (R + (i + 1)) = T (R + i + 1) := rfl
        _ ≤ T (R + i) / 2 := hstep _ (Nat.le_add_right _ _)
        _ ≤ (1 / 2) ^ i * T R / 2 := by gcongr
        _ = (1 / 2) ^ (i + 1) * T R := by ring
  calc ∑ r ∈ Finset.range (M + 1), T r ≤ ∑ r ∈ Finset.range (R + (M + 1)), T r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun r _ _ => hT0 r
    _ = ∑ r ∈ Finset.range R, T r + ∑ i ∈ Finset.range (M + 1), T (R + i) := Finset.sum_range_add _ _ _
    _ ≤ ∑ r ∈ Finset.range R, T r + ∑ i ∈ Finset.range (M + 1), (1 / 2) ^ i * T R := by
        gcongr with i
        exact hgeom i
    _ = ∑ r ∈ Finset.range R, T r + (∑ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i) * T R := by
        rw [Finset.sum_mul]
    _ ≤ ∑ r ∈ Finset.range R, T r + 2 * T R :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (hT0 R))

end Binomial

/-! ## Class U and the envelope -/

/-- Without a Covered or near phantom copy, the initial completion is of class U (it has no flag, depth, marker or
ticket). -/
theorem initComplete_inU {W : Multiset Addition}
    (h : ¬ ∃ e ∈ (HState.init.complete W).pending,
      (HState.init.complete W).Covered e ∨ (HState.init.complete W).Near e) :
    (HState.init.complete W).InU := by
  have hb : ¬ (HState.init.complete W).IsBad := by
    rintro (hb | ⟨e, he, hc⟩ | ⟨t, ht, -⟩ | ⟨ℓ, i, hd, -⟩)
    · simp [HState.complete, HState.init] at hb
    · exact h ⟨e, he, Or.inl hc⟩
    · simp [HState.complete, HState.init] at ht
    · simp [HState.complete, HState.init] at hd
  refine ⟨hb, ?_, ?_⟩
  · rintro ⟨-, ⟨e, he, hn⟩ | ⟨ℓ, -, hm⟩⟩
    · exact h ⟨e, he, Or.inr hn⟩
    · simp [HState.complete, HState.init] at hm
  · rintro ⟨-, ℓ, i, hd⟩
    simp [HState.complete, HState.init] at hd

/-- `C ≤ |W| 2^-H` at the initial completion: each touched instance contributes at most `2^-H`, and each addition
touches one instance. -/
theorem init_coverC_le (W : Multiset Addition) :
    (HState.init.complete W).coverC ≤ (Multiset.card W : ℝ) / 2 ^ totalHeight := by
  set τ := HState.init.complete W
  have hprod : ∀ I, ∏ c, (τ.padA I c : ℝ) / 2 ^ forsHeight ≤ 1 := fun I =>
    Finset.prod_le_one₀ (fun c _ => by positivity) fun c _ =>
      (div_le_one (by positivity)).2 (by exact_mod_cast max_le Nat.one_le_two_pow (ncard_leaves_le _))
  have htouch : τ.touched.card ≤ Multiset.card W := by
    have h1 : τ.touched = (τ.views.map fun d => d.view.1).toFinset := by
      simp [HState.touched, τ, HState.complete, HState.init]
    have h2 : Multiset.card τ.views = Multiset.card W := by
      simp only [τ, HState.complete, HState.init, zero_add, Multiset.card_bind]
      rw [show (Multiset.card ∘ Addition.discs) = fun _ => 1 from funext fun a => by cases a <;> rfl]
      simp
    rw [h1]
    exact (Multiset.toFinset_card_le _).trans ((Multiset.card_map _ _).trans h2).le
  unfold HState.coverC
  calc ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ I ∈ τ.touched, ∏ c, (τ.padA I c : ℝ) / 2 ^ forsHeight
      ≤ ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ _I ∈ τ.touched, (1 : ℝ) := by gcongr with I; exact hprod I
    _ ≤ ((2 : ℝ) ^ totalHeight)⁻¹ * Multiset.card W := by
        gcongr
        simpa using (show (τ.touched.card : ℝ) ≤ Multiset.card W by exact_mod_cast htouch)
    _ = (Multiset.card W : ℝ) / 2 ^ totalHeight := by ring

/-- `e^{−(t + t²)} ≤ 1 − t` for `t ∈ [0, ½]` (from `e^s ≥ 1 + s + s²/2`). -/
theorem exp_neg_add_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : Real.exp (-(t + t ^ 2)) ≤ 1 - t := by
  have hs : 0 ≤ t + t ^ 2 := by positivity
  have h := Real.quadratic_le_exp_of_nonneg hs
  have hpoly : 0 ≤ t ^ 2 * (1 - t - t ^ 2 - t ^ 3) := by
    refine mul_nonneg (sq_nonneg t) ?_
    nlinarith [pow_le_pow_left₀ ht0 ht 2, pow_le_pow_left₀ ht0 ht 3]
  have key : 1 ≤ (1 - t) * Real.exp (t + t ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 - t)]
  calc Real.exp (-(t + t ^ 2)) = Real.exp (-(t + t ^ 2)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-(t + t ^ 2)) * ((1 - t) * Real.exp (t + t ^ 2)) := by gcongr
    _ = 1 - t := by
        rw [mul_comm (1 - t), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **The envelope**: in class U, with `u = xν ≤ ½` and `C ≤ ½`, `g(τ, x) ≤ Φ⁺(c, ĉ, u)`: `B(0, x) ≥ P(u)`,
`(1 − C)^x ≥ D(c, u)` and `M_x ≥ 1 + h`. -/
theorem gfun_init_le_PhiPlus {W : Multiset Addition} (hU : (HState.init.complete W).InU) {x : ℕ}
    (hu : (x : ℝ) * nu ≤ 1 / 2) (hC : (HState.init.complete W).coverC ≤ 1 / 2) :
    gfun (HState.init.complete W) x ≤
      ENNReal.ofReal (PhiPlus (HState.init.complete W).cR (HState.init.complete W).cHat (x * nu)) := by
  set τ := HState.init.complete W
  set C := τ.coverC
  set c := τ.cR
  set ch := τ.cHat
  set u : ℝ := x * nu with huD
  have hν := nu_pos
  have hν2 := nu_le_half
  have hC0 : 0 ≤ C := (coverC_le_coverHat τ).1
  have hcC : c * nu = C := div_mul_cancel₀ _ hν.ne'
  have hu0 : 0 ≤ u := by positivity
  -- the factors of `Ψ₀`
  have hpsi : psi0 τ x = armedA (ENNReal.ofReal C) 0 x * ENNReal.ofReal (Mfac c ch x) := by
    have hp : τ.probes = 0 := rfl
    have ht : τ.ticketCount = 0 := rfl
    simp only [psi0, ite_eq_right hU.1, classFactor_of_InU hU, hp, ht, pow_zero, mul_one]
    rfl
  -- `B(0, x) ≥ P(u)`
  have hB : ENNReal.ofReal (PAt nu u) ≤ armedB 0 x := by
    have h1 : Real.exp (-((1 + nu) * u)) ≤ (1 - nu) ^ x := by
      calc Real.exp (-((1 + nu) * u)) = Real.exp (-(nu + nu ^ 2)) ^ x := by
            rw [← Real.exp_nat_mul, huD]
            ring_nf
        _ ≤ (1 - nu) ^ x := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_add_sq_le hν.le hν2) x
    rw [armedB_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hS : (Security.HiddenDebt.spaceReal - (0 : ℕ) - x) / (Security.HiddenDebt.spaceReal - (0 : ℕ)) =
        1 - u := by
      have hSp := Security.HiddenDebt.spaceReal_pos
      simp only [u, nu, Nat.cast_zero, sub_zero]
      field_simp
    rw [hS, PAt, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  -- `(1 − C)^x ≥ D(c, u)`
  have hD : ENNReal.ofReal (DAt nu c u) ≤ (1 - ENNReal.ofReal C) ^ x := by
    have h1 : c * (1 + c * nu) * u = (C + C ^ 2) * x := by
      simp only [u]
      rw [← hcC]
      ring
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hC0, ← ENNReal.ofReal_pow (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [DAt, h1, show -((C + C ^ 2) * x) = x * (-(C + C ^ 2)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_add_sq_le hC0 hC) x
  have hA : ENNReal.ofReal (SminusAt nu c u) ≤ armedA (ENNReal.ofReal C) 0 x := by
    refine le_min ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hB)
      ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hD)
  -- `M_x ≥ 1 + h`
  have hM : 1 + hAt nu c ch u ≤ Mfac c ch x := by
    by_cases hk : kappa c ≤ 0
    · rw [hAt_of_kappa_nonpos ch u hk, Mfac_of_kappa_nonpos ch hk]
      simp
    · have hk' : 0 < kappa c := not_le.1 hk
      obtain ⟨hρ0, hρ1⟩ := rho_nu_mem ch τ.cHat_mul_nu_le_one hk'
      have hE : Efac c ch x ≤ Real.exp (-(kappaAt nu c / mAt nu c ch * u)) := by
        calc Efac c ch x = (1 - rho c ch * nu) ^ x := rfl
          _ ≤ Real.exp (-(rho c ch * nu)) ^ x :=
              pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) x
          _ = Real.exp (-(kappaAt nu c / mAt nu c ch * u)) := by
              rw [← Real.exp_nat_mul, huD, show kappaAt nu c = kappa c from rfl, mAt_nu, rho]
              ring_nf
      unfold hAt Mfac
      rw [mAt_nu] at hE ⊢
      have := mul_le_mul_of_nonneg_left hE (mPar_nonneg c ch)
      linarith
  have hS0 : 0 ≤ SminusAt nu c u := SminusAt_nonneg nu c (by linarith)
  have hh0 : 0 ≤ hAt nu c ch u := hAt_nonneg nu c ch hu0
  have hpsi_ge : ENNReal.ofReal (SminusAt nu c u * (1 + hAt nu c ch u)) ≤ psi0 τ x := by
    rw [hpsi, ENNReal.ofReal_mul hS0]
    exact mul_le_mul' hA (ENNReal.ofReal_le_ofReal hM)
  unfold gfun PhiPlus PhiPlusAt
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  exact tsub_le_tsub_left hpsi_ge 1

/-! ## The initial risk assembled -/

/-- `Φ⁺(c, ĉ, u)` at the initial completion: the integrand of `oblExp`. -/
noncomputable def phiObs (u : ℝ) (W : Multiset Addition) : ℝ≥0∞ :=
  ENNReal.ofReal (PhiPlus (HState.init.complete W).cR (HState.init.complete W).cHat u)

theorem oblExp_eq (N : ℕ) (u : ℝ) : oblExp N u = viewsAvg (N + 64) (phiObs u) 0 := rfl

theorem phiObs_keyInvariant (u : ℝ) : KeyInvariant (phiObs u) := fun W W' h => by
  obtain ⟨h1, h2⟩ := init_cover_congr h
  simp only [phiObs, h1, h2]

/-- `Φ⁺` at the initial completion is nondecreasing in the completion: `Φ⁺` is nondecreasing in `c` and `ĉ`
(`PhiPlusAt_mono`), which are nondecreasing in the state (`coverC_mono`, `coverHat_mono`). -/
theorem phiObs_monotone {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : Monotone' (phiObs u) := fun W W' h => by
  have hle := HState.init.complete_le_complete h
  have hc := coverC_le_coverHat (HState.init.complete W)
  refine ENNReal.ofReal_le_ofReal (PhiPlusAt_mono nu _ _ _ _ u nu_pos.le (div_nonneg hc.1 nu_pos.le)
    (div_le_div_of_nonneg_right (coverC_mono hle) nu_pos.le) (div_nonneg (hc.1.trans hc.2.1) nu_pos.le)
    (div_le_div_of_nonneg_right (coverHat_mono hle) nu_pos.le) hu0 hu1)

/-- `n ↦ E_{Λ^n}[F]` is nondecreasing for `F` nondecreasing in the completion. -/
theorem viewsAvg_mono_n_of_monotone {F : Multiset Addition → ℝ≥0∞} (hF : Monotone' F) (d : Multiset Addition) :
    Monotone fun n => viewsAvg n F d :=
  monotone_nat_of_le_succ fun n => viewsAvg_le_succ n hF d

theorem coverNearProb_keyInvariant : KeyInvariant coverNearProb := fun W W' h => by
  simp only [coverNearProb, h]

theorem phantomBad_of_noPhantom {d : Multiset Addition} (hd : NoPhantom d) : phantomBad d = 0 := by
  refine Multiset.sum_eq_zero fun t ht => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 ht
  cases a with
  | uniform v => rfl
  | tagged e => rfl
  | phantom u => exact absurd rfl (hd _ ha u)

/-- The per-phantom term: the probability that one uniform kept view is cover-or-near at `M` uniform views. -/
noncomputable def phantomCoef (M : ℕ) : ℝ≥0∞ := viewsAvg M coverNearProb 0

/-- The per-phantom term is a binomial moment of the load of one instance: at most
`(k + 1) |views|^-1 Σ_I E[Bin(M, 2^-b)^k]`. -/
theorem phantomCoef_le (M : ℕ) :
    phantomCoef M ≤ ((forsTrees : ℝ≥0∞) + 1) * (Fintype.card View : ℝ≥0∞)⁻¹ *
      ∑ _I : Inst, binomAvg M qInst (fun r => (r : ℝ≥0∞) ^ forsTrees) := by
  calc phantomCoef M ≤ viewsAvg M (fun W => ((forsTrees : ℝ≥0∞) + 1) * (Fintype.card View : ℝ≥0∞)⁻¹ *
        ∑ I, (instCount I (viewKey W) : ℝ≥0∞) ^ forsTrees) 0 :=
        viewsAvg_mono M (fun W => freshAvg_coverNearV_le _) 0
    _ = _ := by
        rw [viewsAvg_const_mul, viewsAvg_finset_sum]
        congr 1
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [viewsAvg_instCount I (fun r => (r : ℝ≥0∞) ^ forsTrees)]
        simp

/-- **The initial risk for one value of `Y`** (`y ≤ 64`): `E[g] ≤ E_{Λ^{N+64}}[Φ⁺] + y K`, where `K` bounds the
per-phantom term at `N + y − 1 ≤ N + 63` views. -/
theorem viewsAvg_phantomsAvg_init_le (x N y : ℕ) (hy : y ≤ 64) (hu : (x : ℝ) * nu ≤ 1 / 2)
    (hN : ((N + 64 : ℕ) : ℝ) / 2 ^ totalHeight ≤ 1 / 2) (K : ℝ≥0∞)
    (hK : ∀ M, M ≤ N + 63 → phantomCoef M ≤ K) :
    viewsAvg N (phantomsAvg y fun W => gfun (HState.init.complete W) x) 0 ≤ oblExp N (x * nu) + y * K := by
  have hu0 : (0 : ℝ) ≤ x * nu := by have := nu_pos; positivity
  -- the pointwise bound `g ≤ Φ⁺ + #(cover-or-near phantoms)`
  have hpt : ∀ W : Multiset Addition, Multiset.card W = N + y →
      gfun (HState.init.complete W) x ≤ phiObs (x * nu) W + phantomBad W := by
    intro W hW
    by_cases h : ∃ e ∈ (HState.init.complete W).pending,
        (HState.init.complete W).Covered e ∨ (HState.init.complete W).Near e
    · exact (gfun_le_one _ _).trans ((one_le_phantomBad h).trans le_add_self)
    · have hC : (HState.init.complete W).coverC ≤ 1 / 2 := by
        refine (init_coverC_le W).trans (le_trans ?_ hN)
        rw [hW]
        gcongr
      exact (gfun_init_le_PhiPlus (initComplete_inU h) hu hC).trans le_self_add
  have h1 : viewsAvg N (phantomsAvg y fun W => gfun (HState.init.complete W) x) 0 ≤
      viewsAvg N (phantomsAvg y fun W => phiObs (x * nu) W + phantomBad W) 0 := by
    refine viewsAvg_le_of_inv (fun k d => Multiset.card d + k = N) (fun k W v hW => ?_) (fun d hd => ?_) N
      (by simp)
    · simp only [Multiset.card_add, Multiset.card_singleton]
      omega
    · refine phantomsAvg_le_of_inv (fun k W => Multiset.card W + k = N + y) (fun k W v hW => ?_)
        (fun W hW => hpt W (by simpa using hW)) y (by simp at hd ⊢; omega)
      simp only [Multiset.card_add, Multiset.card_singleton]
      omega
  have hsplit : (phantomsAvg y fun W => phiObs (x * nu) W + phantomBad W) =
      fun d => phantomsAvg y (phiObs (x * nu)) d + phantomsAvg y phantomBad d :=
    funext fun d => phantomsAvg_add y _ _ d
  rw [hsplit, viewsAvg_add] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · -- the envelope term
    rw [phantomsAvg_eq_viewsAvg' (phiObs_keyInvariant _), viewsAvg_viewsAvg, oblExp_eq]
    exact (viewsAvg_mono_n_of_monotone (phiObs_monotone hu0 (by linarith)) 0) (by omega)
  · -- the phantom term
    cases y with
    | zero =>
      rw [viewsAvg_congr_of_inv (fun _ d => NoPhantom d) (fun _ W v hW => hW.add_uniform v)
        (F := phantomsAvg 0 phantomBad) (G := fun _ => 0) (fun W hW => phantomBad_of_noPhantom hW) N noPhantom_zero,
        congrFun (viewsAvg_const N 0) 0]
      exact zero_le
    | succ y' =>
      rw [viewsAvg_congr_of_inv (fun _ d => NoPhantom d) (fun _ W v hW => hW.add_uniform v)
        (G := fun d => ((y' : ℝ≥0∞) + 1) * phantomsAvg y' coverNearProb d)
        (fun W hW => phantomsAvg_phantomBad y' hW) N noPhantom_zero, viewsAvg_const_mul,
        phantomsAvg_eq_viewsAvg' coverNearProb_keyInvariant, viewsAvg_viewsAvg]
      push_cast
      gcongr
      exact hK _ (by omega)

/-- At the initial state there is no live message: `T = ∅`. -/
theorem tExp_init (F : Multiset Addition → ℝ≥0∞) : tExp HState.init F = F := by
  simp [tExp, liveMsgs, HState.init]

/-- **The initial risk** (any payment coin `p_Y`): at the initial state,
`R(init, x, N) ≤ P(Y ≥ 65) + E_{Λ^{N+64}}[Φ⁺(c, ĉ, xν)] + K·E[Y]`, `Y ∼ Bin(x, p_Y)`, for `xν ≤ ½`,
`(N + 64) 2^-H ≤ ½`, and `K` a bound on the per-phantom term at up to `N + 63` views. -/
theorem risk_init_le (pY : ℝ≥0∞) (hp : pY ≤ 1) (x N : ℕ) (hu : (x : ℝ) * nu ≤ 1 / 2)
    (hN : ((N + 64 : ℕ) : ℝ) / 2 ^ totalHeight ≤ 1 / 2) (K : ℝ≥0∞)
    (hK : ∀ M, M ≤ N + 63 → phantomCoef M ≤ K) :
    risk pY HState.init x N ≤
      binomAvg x pY (fun y => if 65 ≤ y then 1 else 0) + oblExp N (x * nu) + K * (x * pY) := by
  have hE : ∀ y, viewsAvg N (phantomsAvg y (tExp HState.init fun W => gfun (HState.init.complete W) x)) 0 ≤
      ((if 65 ≤ y then 1 else 0) + oblExp N (x * nu)) + (y : ℝ≥0∞) * K := by
    intro y
    rw [tExp_init]
    by_cases hy : 65 ≤ y
    · rw [ite_eq_left hy, add_assoc]
      exact (viewsAvg_le_const' (phantomsAvg_le_const (fun W => gfun_le_one _ _) y) N 0).trans le_self_add
    · rw [ite_eq_right hy, zero_add]
      exact viewsAvg_phantomsAvg_init_le x N y (by omega) hu hN K hK
  unfold risk compOp
  refine (binomAvg_mono x pY hE).trans (le_of_eq ?_)
  rw [binomAvg_add, binomAvg_add, binomAvg_const x hp, binomAvg_mul_const, binomAvg_id x hp, mul_comm K]

/-! ## The numeric terms -/

/-- The per-phantom term on a key with `k = 16`, `a = 10`, from a bound `B` on `Σ_{r<R} μ^r r^16/r! + 2μ^R R^16/R!`
(`μ ≥ M 2^-b` the mean load, `R` past the mode): it is at most `17 · 2^-160 · B`. -/
theorem phantomCoef_le_ofReal (hk : forsTrees = 16) (ha : forsHeight = 10) (M R : ℕ) {μ B : ℝ}
    (hμ : (M : ℝ) / 2 ^ subtreeHeight ≤ μ) (hR : 1 ≤ R)
    (hRk : 2 * μ * ((R : ℝ) + 1) ^ 16 ≤ ((R : ℝ) + 1) * (R : ℝ) ^ 16)
    (hB : ∑ r ∈ Finset.range R, μ ^ r * (r : ℝ) ^ 16 / r.factorial + 2 * (μ ^ R * (R : ℝ) ^ 16 / R.factorial) ≤ B) :
    phantomCoef M ≤ ENNReal.ofReal (17 * (1 / 2) ^ 160 * B) := by
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
  have hL : (Fintype.card Inst : ℝ≥0∞) = 2 ^ subtreeHeight := by simp [Inst]
  have hV : (Fintype.card View : ℝ≥0∞) = 2 ^ subtreeHeight * 2 ^ 160 := by
    simp only [View, Inst, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, FTree, FLeaf, hk, ha]
    push_cast
    ring
  have hq : qInst = ENNReal.ofReal (1 / 2 ^ subtreeHeight) := by
    rw [qInst, hL, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hbin : binomAvg M qInst (fun r => (r : ℝ≥0∞) ^ 16) ≤ ENNReal.ofReal B := by
    rw [hq]
    refine (binomAvg_pow_le_sum M 16 (μ := μ) (by positivity) (by rwa [mul_one_div])).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (sum_pow_div_factorial_le M 16 R hμ0 hR hRk).trans hB
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  refine (phantomCoef_le M).trans ?_
  rw [hV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hL, hk]
  have h2 : (2 : ℝ≥0∞) ^ subtreeHeight ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ subtreeHeight ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc ((16 : ℕ) + 1 : ℝ≥0∞) * (2 ^ subtreeHeight * 2 ^ 160)⁻¹ *
        (2 ^ subtreeHeight * binomAvg M qInst fun r => (r : ℝ≥0∞) ^ 16)
      = 17 * ((2 ^ subtreeHeight)⁻¹ * 2 ^ subtreeHeight) * (2 ^ 160)⁻¹ *
          binomAvg M qInst (fun r => (r : ℝ≥0∞) ^ 16) := by
        rw [ENNReal.mul_inv (Or.inl h2) (Or.inl h2')]
        push_cast
        ring
    _ ≤ 17 * 1 * (2 ^ 160)⁻¹ * ENNReal.ofReal B := by
        rw [ENNReal.inv_mul_cancel h2 h2']
        gcongr
    _ = ENNReal.ofReal (17 * (1 / 2) ^ 160 * B) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div, ENNReal.inv_pow]
        norm_num

/-- `P(Y ≥ 65) ≤ (np)^65 / 65!` for `Y ∼ Bin(n, p_Y)`, `p_Y ≤ p`. -/
theorem binomAvg_tail65_le (n : ℕ) {pY : ℝ≥0∞} {p : ℝ} (hp0 : 0 ≤ p) (hpY : pY ≤ ENNReal.ofReal p)
    (hp1 : pY ≤ 1) :
    binomAvg n pY (fun y => if 65 ≤ y then 1 else 0) ≤ ENNReal.ofReal ((n * p) ^ 65 / (65 : ℕ).factorial) := by
  refine (binomAvg_tail_le n 65 hp1).trans ?_
  calc (n.choose 65 : ℝ≥0∞) * pY ^ 65 ≤ (n.choose 65 : ℝ≥0∞) * ENNReal.ofReal p ^ 65 := by gcongr
    _ = ENNReal.ofReal (n.choose 65 * p ^ 65) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hp0, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((n * p) ^ 65 / (65 : ℕ).factorial) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (n.choose 65 : ℝ) * p ^ 65 ≤ (n : ℝ) ^ 65 / (65 : ℕ).factorial * p ^ 65 :=
              mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div 65 n) (by positivity)
          _ = (n * p) ^ 65 / (65 : ℕ).factorial := by rw [mul_pow]; ring

/-- `a^65/65! ≤ a·B` for `0 ≤ a ≤ c` and `c^64/65! ≤ B`. -/
theorem pow65_div_le {a c B : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hB : c ^ 64 / (65 : ℕ).factorial ≤ B) :
    a ^ 65 / (65 : ℕ).factorial ≤ a * B := by
  calc a ^ 65 / (65 : ℕ).factorial = a * (a ^ 64 / (65 : ℕ).factorial) := by ring
    _ ≤ a * (c ^ 64 / (65 : ℕ).factorial) := by gcongr
    _ ≤ a * B := by gcongr

/-- `n p_Y ≤ ofReal (n p)` for `p_Y ≤ p`. -/
theorem natCast_mul_le_ofReal (n : ℕ) {pY : ℝ≥0∞} {p : ℝ} (hpY : pY ≤ ENNReal.ofReal p) :
    (n : ℝ≥0∞) * pY ≤ ENNReal.ofReal (n * p) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr

/-- `p_std(x) ≤ 11ν` on the standard key: `(2 − λ)/((1 − λ) · 0.18277) ≤ 11`, from `N0min_ge`. -/
theorem pStd_le_eleven (hH : totalHeight = 28) (hb : subtreeHeight = 20) (x : ℕ) (hx : 812 ≤ x)
    (hx' : x < 2 ^ 143) : pStd x ≤ ENNReal.ofReal (11 * nu) := by
  have hl : (landNN : ℝ) = 1 / 256 := by
    unfold landNN
    rw [hH, hb]
    norm_num
  have hN := N0min_ge hH hb x hx hx'
  have hν := nu_pos
  rw [pStd, hl]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

end leanSphincs.Rom
