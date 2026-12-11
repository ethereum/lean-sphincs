module

public import Proof.V2.Core.Risk
public import Proof.V2.Core.Push

@[expose] public section

/-!
# The completion operator around one message (PHASE1B-v2 §6.1, §6.3; SELECTION §4.1, §4.4)

The rows for a signature or a fresh digest of a message `m` isolate `m`'s group in the completion:
`E_T = E_{T_{−m}} ∘ G_m` (`tExp_eq_tRest`), where `T_{−m}` (`tRest`) draws the groups of the other live messages,
whose laws the step does not change. `outerOp` is the rest of the completion, `E_Y E_V E_ph E_{T_{−m}}`; it
commutes with expectations and with one more averaged item (a uniform view or a phantom, `addAvg`), so that
`R(σ, n, k + 1)` and `R(σ, n + 1, k)` are `outerOp` of one more item (`risk_succ_k_eq`, `risk_succ_n_eq`).

The laws: the expectation of a fresh digest (`expect_digestLaw`), the signer's scan as a walk (`expect_scanLaw`),
and the completed states of the successors.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open LoopWalk Base.Domination

/-! ## Folds of groups -/

/-- `E_T[F(d + T)]` over the groups of the messages of a list. -/
noncomputable def tFold (σ : HState) (l : List Message) (F : Multiset Addition → ℝ≥0∞) :
    Multiset Addition → ℝ≥0∞ :=
  l.foldr (fun m G => tGroup σ m G) F

/-- `T_{−m}`: the groups of the live messages other than `m` (PHASE1B-v2 §6.1). -/
noncomputable def tRest (σ : HState) (m : Message) (F : Multiset Addition → ℝ≥0∞) : Multiset Addition → ℝ≥0∞ :=
  tFold σ ((liveMsgs σ).erase m).toList F

theorem tExp_eq_tFold (σ : HState) (F : Multiset Addition → ℝ≥0∞) : tExp σ F = tFold σ (liveMsgs σ).toList F :=
  rfl

/-- Two groups commute (independent draws, `LoopWalk.grp_comm`). -/
theorem tGroup_comm (σ σ' : HState) (m m' : Message) (F : Multiset Addition → ℝ≥0∞) :
    tGroup σ m (tGroup σ' m' F) = tGroup σ' m' (tGroup σ m F) := by
  funext d
  exact grp_comm succRand digestAttemptLimit (stOf σ m) (extOf σ m) (stOf σ' m') (extOf σ' m') F d

/-- A group passes through a fold of groups. -/
theorem tFold_tGroup (σ σ' : HState) (l : List Message) (m : Message) (F : Multiset Addition → ℝ≥0∞) :
    tFold σ l (tGroup σ' m F) = tGroup σ' m (tFold σ l F) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change tGroup σ a (tFold σ l (tGroup σ' m F)) = tGroup σ' m (tGroup σ a (tFold σ l F))
    rw [ih, tGroup_comm]

/-- The order of the groups does not matter. -/
theorem tFold_perm (σ : HState) {l l' : List Message} (h : l.Perm l') (F : Multiset Addition → ℝ≥0∞) :
    tFold σ l F = tFold σ l' F :=
  h.foldr_eq' (fun x _ y _ z => tGroup_comm σ σ y x z) F

/-- Folds over lists whose groups agree are equal. -/
theorem tFold_congr {σ σ' : HState} {l : List Message} (h : ∀ m ∈ l, tGroup σ' m = tGroup σ m)
    (F : Multiset Addition → ℝ≥0∞) : tFold σ' l F = tFold σ l F := by
  induction l with
  | nil => exact (rfl : F = F)
  | cons a l ih =>
    change tGroup σ' a (tFold σ' l F) = tGroup σ a (tFold σ l F)
    rw [h a (List.mem_cons_self ..), ih fun m hm => h m (List.mem_cons_of_mem _ hm)]

/-- One group taken out of a fold over a finite set. -/
theorem tFold_erase (σ : HState) {s : Finset Message} {m : Message} (hm : m ∈ s) (F : Multiset Addition → ℝ≥0∞) :
    tFold σ s.toList F = tGroup σ m (tFold σ (s.erase m).toList F) := by
  have hp : s.toList.Perm (m :: (s.erase m).toList) := by
    conv_lhs => rw [← Finset.insert_erase hm]
    exact Finset.toList_insert (Finset.notMem_erase m s)
  exact tFold_perm σ hp F

theorem expect_tFold {α : Type} (μ : PMF α) (σ : HState) (l : List Message) (F : α → Multiset Addition → ℝ≥0∞)
    (W : Multiset Addition) :
    expect μ (fun a => tFold σ l (F a) W) = tFold σ l (fun W' => expect μ fun a => F a W') W := by
  induction l generalizing W with
  | nil => rfl
  | cons m l ih =>
    simp only [tFold, List.foldr_cons, tGroup] at ih ⊢
    obtain ⟨M, hM⟩ := grp_eq_mixAp (σ := succRand) (p := landE) (A := digestAttemptLimit) (U := phantomSet)
      (stOf σ m) (extOf σ m)
    simp only [hM, expect_mixAp, ih]

theorem tFold_mono (σ : HState) (l : List Message) {F G : Multiset Addition → ℝ≥0∞} (h : ∀ W, F W ≤ G W)
    (W : Multiset Addition) : tFold σ l F W ≤ tFold σ l G W := by
  induction l generalizing W with
  | nil => exact h W
  | cons m l ih => exact grp_le_of_le _ _ ih W

/-! ## Isolating one group -/

/-- The group of a message with no cached randomizer is the identity. -/
theorem tGroup_of_notMem {σ : HState} (hσ : σ.WF) {m : Message} (hm : m ∉ σ.cachedMsgs)
    (F : Multiset Addition → ℝ≥0∞) : tGroup σ m F = F := by
  funext d
  have hst : ∀ r, stOf σ m r = .fresh := fun r => by
    have h : σ.cache m r = .fresh := by
      by_contra hne
      exact hm ((hσ.cachedMsgs_iff m).2 ⟨r, hne⟩)
    simp [stOf, h]
  exact grp_fresh landE_le_one _ hst _ F d

/-- `E_T = E_{T_{−m}} ∘ G_m` for a live message. -/
theorem tExp_eq_tRest_of_mem {σ : HState} {m : Message} (hm : m ∈ liveMsgs σ) (F : Multiset Addition → ℝ≥0∞) :
    tExp σ F = tRest σ m (tGroup σ m F) := by
  unfold tRest
  rw [tFold_tGroup]
  exact tFold_erase σ hm F

/-- `E_T = E_{T_{−m}} ∘ G_m` for an unsigned message (its group is the identity when its cache is empty). -/
theorem tExp_eq_tRest {σ : HState} (hσ : σ.WF) {m : Message} (hs : m ∉ σ.signed) (F : Multiset Addition → ℝ≥0∞) :
    tExp σ F = tRest σ m (tGroup σ m F) := by
  by_cases hm : m ∈ liveMsgs σ
  · exact tExp_eq_tRest_of_mem hm F
  · have hc : m ∉ σ.cachedMsgs := fun h => hm (Finset.mem_filter.2 ⟨h, hs⟩)
    rw [tGroup_of_notMem hσ hc, tRest, Finset.erase_eq_of_notMem hm]
    rfl

/-- A group depends on the state only through the message's cache. -/
theorem tGroup_congr {σ σ' : HState} {m : Message} (h : ∀ R, σ'.cache m R = σ.cache m R) :
    tGroup σ' m = tGroup σ m := by
  have hst : stOf σ' m = stOf σ m := funext fun R => stOf_congr (h R)
  have hext : extOf σ' m = extOf σ m := funext fun R => by simp only [extOf, h R]
  funext F d
  simp only [tGroup, hst, hext]

/-- After signing `m` (same cache and cached messages, `m` now signed) the completion draws `T_{−m}`. -/
theorem tExp_of_signed_succ {σ σ' : HState} {m : Message} (hc : σ'.cache = σ.cache)
    (hcm : σ'.cachedMsgs = σ.cachedMsgs) (hs : σ'.signed = insert m σ.signed) (F : Multiset Addition → ℝ≥0∞) :
    tExp σ' F = tRest σ m F := by
  have hl : liveMsgs σ' = (liveMsgs σ).erase m := by
    ext m'
    simp only [liveMsgs, Finset.mem_filter, Finset.mem_erase, hcm, hs, Finset.mem_insert, not_or]
    tauto
  rw [tExp_eq_tFold, hl, tRest]
  exact tFold_congr (fun m' _ => tGroup_congr fun R => by rw [hc]) F

/-- After a digest of an unsigned `m` (cache changed at `m` only, `m` now cached) the completion is `T_{−m}` of the
new group of `m`. -/
theorem tExp_of_digest_succ {σ σ' : HState} {m : Message} (hc : ∀ m', m' ≠ m → ∀ R, σ'.cache m' R = σ.cache m' R)
    (hcm : σ'.cachedMsgs = insert m σ.cachedMsgs) (hs : σ'.signed = σ.signed) (hm : m ∉ σ.signed)
    (F : Multiset Addition → ℝ≥0∞) : tExp σ' F = tRest σ m (tGroup σ' m F) := by
  have hl : liveMsgs σ' = insert m (liveMsgs σ) := by
    ext m'
    simp only [liveMsgs, Finset.mem_filter, Finset.mem_insert, hcm, hs]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h, h'⟩
    · rintro (rfl | ⟨h, h'⟩)
      · exact ⟨Or.inl rfl, hm⟩
      · exact ⟨Or.inr h, h'⟩
  have hmem : m ∈ liveMsgs σ' := by rw [hl]; exact Finset.mem_insert_self _ _
  rw [tExp_eq_tRest_of_mem hmem, tRest, tRest, hl, Finset.erase_insert_eq_erase]
  exact tFold_congr (fun m' hm' => tGroup_congr (hc m' (Finset.ne_of_mem_erase (Finset.mem_toList.1 hm')))) _

/-- After a digest of a signed `m` the completion is unchanged. -/
theorem tExp_of_digest_succ_signed {σ σ' : HState} {m : Message}
    (hc : ∀ m', m' ≠ m → ∀ R, σ'.cache m' R = σ.cache m' R) (hcm : σ'.cachedMsgs = insert m σ.cachedMsgs)
    (hs : σ'.signed = σ.signed) (hm : m ∈ σ.signed) (F : Multiset Addition → ℝ≥0∞) : tExp σ' F = tExp σ F := by
  have hl : liveMsgs σ' = liveMsgs σ := by
    ext m'
    simp only [liveMsgs, Finset.mem_filter, Finset.mem_insert, hcm, hs]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact absurd hm h'
      · exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨Or.inr h, h'⟩
  rw [tExp_eq_tFold, tExp_eq_tFold, hl]
  refine tFold_congr (fun m' hm' => tGroup_congr (hc m' fun he => ?_)) F
  subst he
  exact (Finset.mem_filter.1 (Finset.mem_toList.1 hm')).2 hm

/-! ## One more averaged item -/

/-- `E_v[F(d + {f v})]`: one added item with a uniform view (`f = Addition.uniform`: a future signature;
`f = Addition.phantom`: a phantom). -/
noncomputable def addAvg (f : View → Addition) (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) : ℝ≥0∞ :=
  freshAvg (Finset.univ : Finset View) fun v => F (d + {f v})

theorem tGroup_addAvg (σ : HState) (m : Message) (f : View → Addition) (F : Multiset Addition → ℝ≥0∞) :
    tGroup σ m (addAvg f F) = addAvg f (tGroup σ m F) := by
  funext d
  unfold tGroup addAvg
  have h := grp_freshAvg (σ := succRand) (p := landE) (A := digestAttemptLimit) (U := phantomSet)
    (Finset.univ : Finset View) (stOf σ m) (extOf σ m) (fun v e => F (e + {f v})) d
  rw [h]
  exact congrArg _ (funext fun v => grp_shift _ _ F {f v} d)

theorem tFold_addAvg (σ : HState) (l : List Message) (f : View → Addition) (F : Multiset Addition → ℝ≥0∞) :
    tFold σ l (addAvg f F) = addAvg f (tFold σ l F) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change tGroup σ a (tFold σ l (addAvg f F)) = addAvg f (tGroup σ a (tFold σ l F))
    rw [ih, tGroup_addAvg]

theorem tExp_addAvg (σ : HState) (f : View → Addition) (F : Multiset Addition → ℝ≥0∞) :
    tExp σ (addAvg f F) = addAvg f (tExp σ F) :=
  tFold_addAvg σ _ f F

theorem tRest_tGroup_addAvg (σ : HState) (m : Message) (f : View → Addition) (F : Multiset Addition → ℝ≥0∞) :
    tRest σ m (tGroup σ m (addAvg f F)) = addAvg f (tRest σ m (tGroup σ m F)) := by
  rw [tGroup_addAvg, tRest, tFold_addAvg]
  rfl

theorem phantomsAvg_addAvg (y : ℕ) (f : View → Addition) (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    phantomsAvg y (addAvg f F) d = addAvg f (phantomsAvg y F) d := by
  induction y generalizing d with
  | zero => rfl
  | succ y ih =>
    simp only [phantomsAvg, ih, addAvg]
    rw [freshAvg_comm]
    simp only [add_right_comm]

theorem viewsAvg_addAvg (k : ℕ) (f : View → Addition) (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    viewsAvg k (addAvg f F) d = addAvg f (viewsAvg k F) d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    simp only [viewsAvg, ih, addAvg]
    rw [freshAvg_comm]
    simp only [add_right_comm]

/-- One more phantom is one more averaged phantom item. -/
theorem phantomsAvg_succ (y : ℕ) (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    phantomsAvg (y + 1) F d = phantomsAvg y (addAvg Addition.phantom F) d := by
  induction y generalizing d with
  | zero => rfl
  | succ y ih =>
    change freshAvg _ (fun u => phantomsAvg (y + 1) F (d + {Addition.phantom u})) = _
    simp only [ih]
    rfl

/-- One more signature left is one more averaged uniform view. -/
theorem viewsAvg_succ (k : ℕ) (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    viewsAvg (k + 1) F d = viewsAvg k (addAvg Addition.uniform F) d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    change freshAvg _ (fun v => viewsAvg (k + 1) F (d + {Addition.uniform v})) = _
    simp only [ih]
    rfl

theorem addAvg_mono (f : View → Addition) {F G : Multiset Addition → ℝ≥0∞} (h : ∀ W, F W ≤ G W)
    (d : Multiset Addition) : addAvg f F d ≤ addAvg f G d :=
  freshAvg_mono _ fun _ _ => h _

theorem addAvg_monotone (f : View → Addition) {F : Multiset Addition → ℝ≥0∞} (hF : Monotone' F) :
    Monotone' (addAvg f F) :=
  freshAvg_view_monotone hF f

theorem le_addAvg (f : View → Addition) {F : Multiset Addition → ℝ≥0∞} (hF : Monotone' F) (d : Multiset Addition) :
    F d ≤ addAvg f F d :=
  le_freshAvg_view hF f d

/-- The uniform average over views. -/
theorem expect_unif_eq_freshAvg {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ≥0∞) :
    expect (unif α) g = freshAvg (Finset.univ : Finset α) g := by
  simp only [expect, unif, freshAvg, PMF.ofFintype_apply, tsum_fintype, Finset.card_univ, ← Finset.mul_sum]

/-- Averaging over `phantomSet` is averaging over the phantom's view. -/
theorem freshAvg_phantomSet (g : Addition → ℝ≥0∞) :
    freshAvg phantomSet g = freshAvg (Finset.univ : Finset View) fun u => g (Addition.phantom u) := by
  have hinj : Function.Injective Addition.phantom := fun _ _ h => by cases h; rfl
  unfold freshAvg phantomSet
  rw [Finset.card_image_of_injective _ hinj, Finset.sum_image hinj.injOn]

theorem addAvg_phantom_eq (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    addAvg Addition.phantom F d = freshAvg phantomSet fun a => F (d + {a}) := by
  unfold addAvg
  exact (freshAvg_phantomSet fun a => F (d + {a})).symm

/-! ## The rest of the completion around one message -/

/-- `E_{Y∼Bin(n, p)} E_{V∼Λ^k} E_{Y phantoms} E_{T_{−m}}`: the completion without `m`'s group. -/
noncomputable def outerOp (pY : ℝ≥0∞) (σ : HState) (m : Message) (n k : ℕ) (F : Multiset Addition → ℝ≥0∞) :
    ℝ≥0∞ :=
  binomAvg n pY fun y => viewsAvg k (phantomsAvg y (tRest σ m F)) 0

theorem outerOp_mono (pY : ℝ≥0∞) (σ : HState) (m : Message) (n k : ℕ) {F G : Multiset Addition → ℝ≥0∞}
    (h : ∀ W, F W ≤ G W) : outerOp pY σ m n k F ≤ outerOp pY σ m n k G :=
  binomAvg_mono n pY fun y => viewsAvg_mono k (phantomsAvg_mono y (tFold_mono σ _ h)) 0

theorem expect_outerOp {α : Type} (μ : PMF α) (pY : ℝ≥0∞) (σ : HState) (m : Message) (n k : ℕ)
    (F : α → Multiset Addition → ℝ≥0∞) :
    expect μ (fun a => outerOp pY σ m n k (F a)) = outerOp pY σ m n k (fun W => expect μ fun a => F a W) := by
  simp only [outerOp, tRest, expect_binomAvg, expect_viewsAvg, expect_phantomsAvg, expect_tFold]

/-- `outerOp` of a two-point mixture (Fubini over `Bern(p)`). -/
theorem outerOp_mix (pY : ℝ≥0∞) (σ : HState) (m : Message) (n k : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1)
    (F G : Multiset Addition → ℝ≥0∞) :
    outerOp pY σ m n k (fun W => p * F W + (1 - p) * G W) = p * outerOp pY σ m n k F + (1 - p) * outerOp pY σ m n k G := by
  have h := expect_outerOp (bern p hp) pY σ m n k fun b => if b then F else G
  simp only [expect_bern, ite_true, Bool.false_eq_true, ite_false] at h
  exact h.symm

/-- For an unsigned `m`, `R(σ, n, k) = outerOp(G_m(g))`. -/
theorem risk_eq_outerOp {σ : HState} (hσ : σ.WF) {m : Message} (hs : m ∉ σ.signed) (pY : ℝ≥0∞) (n k : ℕ) :
    risk pY σ n k = outerOp pY σ m n k (tGroup σ m fun W => gfun (σ.complete W) n) := by
  unfold risk compOp outerOp
  simp only [tExp_eq_tRest hσ hs]

/-- `R(σ, n, k + 1)`: one more uniform view, inside `m`'s group. -/
theorem risk_succ_k_eq {σ : HState} (hσ : σ.WF) {m : Message} (hs : m ∉ σ.signed) (pY : ℝ≥0∞) (n k : ℕ) :
    risk pY σ n (k + 1) =
      outerOp pY σ m n k (tGroup σ m (addAvg Addition.uniform fun W => gfun (σ.complete W) n)) := by
  unfold risk compOp outerOp
  simp only [tExp_eq_tRest hσ hs, tRest_tGroup_addAvg]
  congr 1
  funext y
  rw [viewsAvg_succ]
  congr 1
  funext d
  exact (phantomsAvg_addAvg y _ _ d).symm

/-- `R(σ, n + 1, k)`: `Bin(n + 1) = Bin(n) + B`, the coin's phantom inside `m`'s group. -/
theorem risk_succ_n_eq {σ : HState} (hσ : σ.WF) {m : Message} (hs : m ∉ σ.signed) (pY : ℝ≥0∞) (n k : ℕ) :
    risk pY σ (n + 1) k =
      pY * outerOp pY σ m n k (tGroup σ m (addAvg Addition.phantom fun W => gfun (σ.complete W) (n + 1))) +
        (1 - pY) * outerOp pY σ m n k (tGroup σ m fun W => gfun (σ.complete W) (n + 1)) := by
  unfold risk compOp
  rw [binomAvg_succ]
  unfold outerOp
  simp only [tExp_eq_tRest hσ hs, tRest_tGroup_addAvg]
  congr 2
  congr 1
  funext y
  congr 1
  funext d
  exact phantomsAvg_succ y _ d


/-! ## The laws of a fresh digest and of a signature -/

theorem expect_digestLaw (σ : HState) (m : Message) (R : Randomness) (f : HState → ℝ≥0∞) :
    expect (digestLaw σ m R) f =
      landE * expect (unif View) (fun v => f (σ.landDigest m R v)) + (1 - landE) * f (σ.missDigest m R) := by
  rw [digestLaw, expect_bind, expect_bern]
  simp only [ite_true, ite_false, expect_map, expect_pure, Bool.false_eq_true]

/-- The payoff of the scan at a cached hit. -/
noncomputable def scanItem (σ : HState) (m : Message) (g : ScanEnd → ℝ≥0∞) (R : Randomness) : ℝ≥0∞ :=
  match σ.cache m R with
  | .hit v => g (.sel R v)
  | _ => 0

/-- The signer's scan is the walk of `m`'s status map (SELECTION §2.1: `W_r` is the real scan). -/
theorem expect_scanLaw (σ : HState) (m : Message) (g : ScanEnd → ℝ≥0∞) :
    ∀ (A : ℕ) (r : Randomness), expect (scanLaw (σ.cache m) A r) g =
      walk succRand landE (stOf σ m) (scanItem σ m g) (g .landed) (g .exhausted) A r
  | 0, r => by simp only [scanLaw, expect_pure, walk_zero]
  | A + 1, r => by
    cases h : σ.cache m r with
    | fresh =>
      have hs : stOf σ m r = .fresh := by simp [stOf, h]
      rw [walk_succ_fresh _ _ _ _ hs, ← expect_scanLaw σ m g A (succRand r)]
      simp only [scanLaw, h, expect_bind, expect_bern, ite_true, ite_false, Bool.false_eq_true, expect_pure]
    | miss =>
      have hs : stOf σ m r = .miss := by simp [stOf, h]
      rw [walk_succ_miss _ _ _ _ hs, ← expect_scanLaw σ m g A (succRand r)]
      simp only [scanLaw, h]
    | hit v =>
      have hs : stOf σ m r = .hit := by simp [stOf, h]
      rw [walk_succ_hit _ _ _ _ hs]
      simp only [scanLaw, h, expect_pure, scanItem]

/-- **The sign law against a group** (SELECTION §4.4): couple the real scan with `T_m` through the same start. A
selected hit, a fresh landing and an exhausted scan are bounded by the group's payoffs at the same end. -/
theorem expect_signLaw_le (σ : HState) (m : Message) (f : HState → ℝ≥0∞) (K : Multiset Addition → ℝ≥0∞)
    (W : Multiset Addition)
    (hsel : ∀ R v, σ.cache m R = .hit v →
      f ((σ.disclose ⟨v, .sel ⟨.real m R, v⟩⟩).markSigned m) ≤ K (W + {Addition.tagged ⟨.real m R, v⟩}))
    (hland : expect (unif View) (fun v => f ((σ.disclose ⟨v, .uniform⟩).markSigned m)) ≤ K W)
    (hcached : K W ≤ freshAvg phantomSet fun a => K (W + {a}))
    (hex : f (σ.markSigned m) ≤ K W) :
    expect (signLaw σ m) f ≤ tGroup σ m K W := by
  rw [signLaw, expect_bind, expect_bind, expect_unif_eq_freshAvg]
  refine le_trans (le_of_eq (congrArg (freshAvg Finset.univ)
    (funext fun r => expect_scanLaw σ m _ digestAttemptLimit r))) ?_
  unfold tGroup grp gv freshAvg
  rw [Finset.card_univ]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun r _ => walk_mono _ (fun x => ?_) ?_ ?_ _ r)
  · unfold scanItem
    cases h : σ.cache m x with
    | hit v =>
      simp only [expect_pure]
      have he : extOf σ m x = {Addition.tagged ⟨.real m x, v⟩} := by simp [extOf, h]
      rw [he]
      exact hsel x v h
    | _ => exact zero_le
  · simp only [expect_map]
    split_ifs
    · exact hland
    · exact hland.trans hcached
  · simp only [expect_pure]
    exact hex

/-! ## Completed successors -/

/-- `gfun` sees only the probes, disclosures, pending elements, flags, WOTS data and `bad`. -/
theorem gfun_congr {τ τ' : HState} (hp : τ'.probes = τ.probes) (hv : τ'.views = τ.views)
    (hpe : τ'.pending = τ.pending) (hs : τ'.skH = τ.skH) (hpr : τ'.pre = τ.pre) (hl : τ'.labH = τ.labH)
    (hd : τ'.depth = τ.depth) (hm : τ'.mark = τ.mark) (ht : τ'.tickets = τ.tickets) (hb : τ'.bad = τ.bad)
    (n : ℕ) : gfun τ' n = gfun τ n := by
  have h1 : τ.Le τ' :=
    { probes := hp.symm, views := hv.ge, pending := hpe.ge, skH := by rw [hs], pre := by rw [hpr],
      labH := by rw [hl], depth := fun ℓ => Or.inr (congrFun hd ℓ).symm, mark := fun ℓ => by rw [hm],
      tickets := by simp [HState.ticketCount, ht], bad := fun h => hb.trans h }
  have h2 : τ'.Le τ :=
    { probes := hp, views := hv.le, pending := hpe.le, skH := by rw [hs], pre := by rw [hpr],
      labH := by rw [hl], depth := fun ℓ => Or.inr (congrFun hd ℓ), mark := fun ℓ => by rw [hm],
      tickets := by simp [HState.ticketCount, ht], bad := fun h => hb.symm.trans h }
  exact le_antisymm (gfun_mono h2 n) (gfun_mono h1 n)

theorem gfun_missDigest_complete (σ : HState) (m : Message) (R : Randomness) (W : Multiset Addition) (n : ℕ) :
    gfun ((σ.missDigest m R).complete W) n = gfun (σ.complete W) n :=
  gfun_congr (τ := σ.complete W) (τ' := (σ.missDigest m R).complete W) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl n

theorem gfun_markSigned_complete (σ : HState) (m : Message) (W : Multiset Addition) (n : ℕ) :
    gfun ((σ.markSigned m).complete W) n = gfun (σ.complete W) n :=
  gfun_congr (τ := σ.complete W) (τ' := (σ.markSigned m).complete W) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl n

/-- A disclosure at signing is the completion by the addition that discloses it. -/
theorem gfun_disclose_complete (σ : HState) (m : Message) (a : Addition) (d : Disclosure) (ha : a.discs = {d})
    (hp : a.pends = 0) (W : Multiset Addition) (n : ℕ) :
    gfun (((σ.disclose d).markSigned m).complete W) n = gfun (σ.complete (W + {a})) n := by
  refine gfun_congr (τ := σ.complete (W + {a})) (τ' := ((σ.disclose d).markSigned m).complete W) rfl ?_ ?_ rfl rfl
    rfl rfl rfl rfl rfl n
  · simp only [HState.complete, HState.disclose, HState.markSigned, Multiset.add_bind, Multiset.singleton_bind, ha]
    rw [Multiset.cons_add, ← Multiset.singleton_add, add_comm ({d} : Multiset Disclosure), add_assoc]
  · simp only [HState.complete, HState.disclose, HState.markSigned, Multiset.add_bind, Multiset.singleton_bind,
      hp, add_zero]

/-- Landing a digest commutes with completing. -/
theorem landDigest_complete (σ : HState) (m : Message) (R : Randomness) (v : View) (W : Multiset Addition) :
    (σ.landDigest m R v).complete W = (σ.complete W).landDigest m R v := by
  simp only [HState.complete, HState.landDigest, Multiset.cons_add]
  rfl

/-- A completion of a well-formed state has its phantoms disclosed (a well-formed state has no phantoms). -/
theorem HState.WF.phantomsDisclosed_complete {σ : HState} (h : σ.WF) (W : Multiset Addition) :
    (σ.complete W).PhantomsDisclosed := by
  intro u
  change (σ.pending + W.bind Addition.pends).count ⟨.phantom, u⟩ ≤
    (σ.views + W.bind Addition.discs).count ⟨u, .sel ⟨.phantom, u⟩⟩
  have h0 : σ.pending.count ⟨.phantom, u⟩ = 0 := Multiset.count_eq_zero.2 fun he => by
    obtain ⟨m, R, hid, -⟩ := h.pending_hit _ he
    cases hid
  rw [Multiset.count_add, Multiset.count_add, h0, zero_add, Multiset.count_bind, Multiset.count_bind]
  refine le_add_left (Multiset.sum_map_le_sum_map _ _ fun a _ => ?_)
  cases a with
  | uniform v => simp [Addition.pends]
  | tagged e => simp [Addition.pends]
  | phantom u' =>
    simp only [Addition.pends, Addition.discs, Multiset.count_singleton]
    by_cases hu : u = u'
    · subst hu
      simp
    · simp [hu]

/-- **Label invariance**, the exact item of Lemma GR (SELECTION §4.2 (i); the first step of Lemma EX): a landed
pending element disclosed with its own tag is at most a phantom. -/
theorem expect_tagged_le_phantom (X : HState) (m : Message) (R : Randomness) (n : ℕ) (hX : X.PhantomsDisclosed)
    (hmR : ∀ e ∈ X.pending, e.id ≠ .real m R) :
    expect (unif View) (fun v => gfun ((X.landDigest m R v).complete {Addition.tagged ⟨.real m R, v⟩}) n) ≤
      freshAvg phantomSet fun a => gfun (X.complete {a}) n := by
  rw [freshAvg_phantomSet, ← expect_unif_eq_freshAvg]
  exact expect_mono _ fun v => tsub_le_tsub_left (psi0_phantom_le_tagged X m R v n hX hmR) 1

/-! ## Walk lemmas: payment and mass transfer -/

section Walk

omit [Params]

variable {α V : Type} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α} {p : ℝ≥0∞} {A : ℕ} {U : Finset V}

/-- The group value splits into its payoffs at hits and cached landings, and the base payoff times the identity
mass. -/
theorem gv_split (st : α → St) (item : α → ℝ≥0∞) (base favg : ℝ≥0∞) (A : ℕ) :
    gv σ p st item base favg A = gv σ p st item 0 favg A + base * gv σ p st (fun _ => 0) 1 0 A := by
  have h1 := gv_add (σ := σ) (p := p) st item (fun _ => 0) 0 base favg 0 A
  have h2 := gv_const_mul (σ := σ) (p := p) st (fun _ => (0 : ℝ≥0∞)) 1 0 base A
  simp only [add_zero, zero_add, mul_zero, mul_one] at h1 h2
  rw [h1, h2]

/-- **Payment** (SELECTION §4.3): raising the payoff from `K₀` to `K₁ ≥ K₀` raises the group by at least the
identity mass times the raise at the empty outcome: `G(K₀) + N₀ K₁(d) ≤ G(K₁) + N₀ K₀(d)`. -/
theorem grp_pay (st : α → St) (ext : α → Multiset V) {K0 K1 : Multiset V → ℝ≥0∞} (h : ∀ e, K0 e ≤ K1 e)
    (d : Multiset V) :
    grp σ p A U st ext K0 d + idMass σ p A st * K1 d ≤ grp σ p A U st ext K1 d + idMass σ p A st * K0 d := by
  unfold grp idMass
  rw [gv_split st (fun x => K0 (d + ext x)), gv_split st (fun x => K1 (d + ext x))]
  have hm := gv_mono (σ := σ) (p := p) st (fun x => h (d + ext x)) (le_refl (0 : ℝ≥0∞))
    (freshAvg_mono U fun v _ => h (d + {v})) A
  calc (Fintype.card α : ℝ≥0∞)⁻¹ * (gv σ p st (fun x => K0 (d + ext x)) 0 (freshAvg U fun v => K0 (d + {v})) A +
          K0 d * gv σ p st (fun _ => 0) 1 0 A) + (Fintype.card α : ℝ≥0∞)⁻¹ * gv σ p st (fun _ => 0) 1 0 A * K1 d
      ≤ (Fintype.card α : ℝ≥0∞)⁻¹ * (gv σ p st (fun x => K1 (d + ext x)) 0 (freshAvg U fun v => K1 (d + {v})) A +
          K0 d * gv σ p st (fun _ => 0) 1 0 A) + (Fintype.card α : ℝ≥0∞)⁻¹ * gv σ p st (fun _ => 0) 1 0 A * K1 d := by
        gcongr
    _ = (Fintype.card α : ℝ≥0∞)⁻¹ * (gv σ p st (fun x => K1 (d + ext x)) 0 (freshAvg U fun v => K1 (d + {v})) A +
          K1 d * gv σ p st (fun _ => 0) 1 0 A) + (Fintype.card α : ℝ≥0∞)⁻¹ * gv σ p st (fun _ => 0) 1 0 A * K0 d := by
        ring

/-- At `p = 1` a fresh start lands at once, so the identity mass is at least the fresh fraction. -/
theorem idMass_one_ge (st : α → St) (hA : 0 < A) :
    (Fintype.card α : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun r => st r = .fresh).card : ℝ≥0∞) ≤ idMass σ 1 A st := by
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  unfold idMass gv
  refine mul_le_mul' le_rfl ?_
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs with hf
  · rw [walk_succ_fresh _ _ _ _ hf]
    simp
  · exact zero_le

/-- **Lemma MT at `p = 1`, with misses allowed** (PHASE1B-v2 §6.2, additive): a fresh `y` lands with a drawn view
`w` (outcome `tag w`), on base functions `F¹_w` with the item `E_w F¹_w(tag w) ≤ E_w F¹_w(ph)`. Fresh starts other
than `y` stop at once; cached starts that reach `y` trade a cached landing for `sel y`, which the item bounds; the
start `y` trades `∅` for `sel y`. -/
theorem gv_probe_one_le {W : Type} (hA1 : 0 < A) (hA : ∀ x j, 0 < j → j < A → (σ ^ j) x ≠ x) (st : α → St)
    (y : α) (hy : st y = .fresh) (ext : α → Multiset V) (μ : PMF W) (tag : W → Multiset V)
    (F1 : W → Multiset V → ℝ≥0∞) (hfin : ∀ w d, F1 w d ≤ 1)
    (hitem : expect μ (fun w => F1 w (tag w)) ≤ freshAvg U (fun a => expect μ fun w => F1 w {a})) :
    expect μ (fun w => gv σ 1 (Function.update st y .hit) (fun x => F1 w (Function.update ext y (tag w) x))
          (F1 w 0) (freshAvg U fun a => F1 w {a}) A) + expect μ (fun w => F1 w 0) ≤
      gv σ 1 st (fun x => expect μ fun w => F1 w (ext x)) (expect μ fun w => F1 w 0)
          (freshAvg U fun a => expect μ fun w => F1 w {a}) A +
        freshAvg U (fun a => expect μ fun w => F1 w {a}) := by
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  have hitem' : ∀ w, (fun x => F1 w (Function.update ext y (tag w) x)) =
      Function.update (fun x => F1 w (ext x)) y (F1 w (tag w)) := fun w => by
    funext x
    by_cases hx : x = y
    · rw [hx]
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hx]
  have hPt : freshAvg U (fun a => expect μ fun w => F1 w {a}) ≠ ⊤ := by
    rcases U.eq_empty_or_nonempty with hU | hU
    · simp [freshAvg, hU]
    · exact ne_top_of_le_ne_top one_ne_top ((freshAvg_mono U fun a _ => expect_le_const μ fun w => hfin w _).trans
        (freshAvg_const U hU 1).le)
  set P := freshAvg U (fun a => expect μ fun w => F1 w {a}) with hP
  have hpt : ∀ r, expect μ (fun w => walk σ 1 (Function.update st y .hit)
          (fun x => F1 w (Function.update ext y (tag w) x))
          (if Function.update st y .hit r = .fresh then F1 w 0 else freshAvg U fun a => F1 w {a}) (F1 w 0)
          (A' + 1) r) + (if r = y then expect μ (fun w => F1 w 0) else 0) ≤
      walk σ 1 st (fun x => expect μ fun w => F1 w (ext x)) (if st r = .fresh then expect μ (fun w => F1 w 0) else P)
          (expect μ fun w => F1 w 0) (A' + 1) r + (if r = y then P else 0) := by
    intro r
    by_cases hr : r = y
    · rw [hr]
      simp only [↓reduceIte, hy]
      have hw : ∀ w, walk σ 1 (Function.update st y .hit) (fun x => F1 w (Function.update ext y (tag w) x))
          (if Function.update st y .hit y = .fresh then F1 w 0 else freshAvg U fun a => F1 w {a}) (F1 w 0)
          (A' + 1) y = F1 w (tag w) := fun w => by
        rw [walk_succ_hit _ _ _ _ (Function.update_self ..), Function.update_self]
      simp only [hw]
      rw [walk_succ_fresh _ _ _ _ hy, tsub_self, zero_mul, add_zero, one_mul, add_comm]
      exact add_le_add le_rfl hitem
    · simp only [hr, ↓reduceIte, add_zero, Function.update_of_ne hr]
      by_cases hf : st r = .fresh
      · have hw : ∀ w, walk σ 1 (Function.update st y .hit) (fun x => F1 w (Function.update ext y (tag w) x))
            (if st r = .fresh then F1 w 0 else freshAvg U fun a => F1 w {a}) (F1 w 0) (A' + 1) r = F1 w 0 :=
          fun w => by
            rw [walk_succ_fresh _ _ _ _ ((Function.update_of_ne hr _ _).trans hf), tsub_self, zero_mul, add_zero,
              one_mul, ite_eq_left hf]
        simp only [hw]
        rw [walk_succ_fresh _ _ _ _ hf, tsub_self, zero_mul, add_zero, one_mul, ite_eq_left hf]
      · simp only [hf, ↓reduceIte]
        have heq : ∀ w, walk σ 1 (Function.update st y .hit) (fun x => F1 w (Function.update ext y (tag w) x))
              (freshAvg U fun a => F1 w {a}) (F1 w 0) (A' + 1) r +
              reach σ 1 st y (A' + 1) r * freshAvg U (fun a => F1 w {a}) =
            walk σ 1 st (fun x => F1 w (ext x)) (freshAvg U fun a => F1 w {a}) (F1 w 0) (A' + 1) r +
              reach σ 1 st y (A' + 1) r * F1 w (tag w) := fun w => by
          have h := probe_eq (σ := σ) (p := 1) le_rfl st (fun x => F1 w (ext x)) (freshAvg U fun a => F1 w {a})
            (F1 w 0) (F1 w (tag w)) y hy (A' + 1) (hA y) r
          simp only [tsub_self, zero_mul, add_zero, one_mul] at h
          rw [hitem' w]
          exact h
        have hE := congrArg (expect μ) (funext heq)
        simp only [expect_add, expect_const_mul] at hE
        rw [expect_freshAvg, ← hP] at hE
        have hW : walk σ 1 st (fun x => expect μ fun w => F1 w (ext x)) P (expect μ fun w => F1 w 0) (A' + 1) r =
            expect μ (fun w => walk σ 1 st (fun x => F1 w (ext x)) (freshAvg U fun a => F1 w {a}) (F1 w 0)
              (A' + 1) r) := by
          rw [hP, expect_walk, expect_freshAvg]
        rw [hW]
        have hρ : reach σ 1 st y (A' + 1) r * P ≠ ⊤ := ENNReal.mul_ne_top (reach_ne_top st y _ r) hPt
        refine (ENNReal.add_le_add_iff_right hρ).1 ?_
        calc _ = _ := hE
          _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hitem)
  unfold gv
  rw [expect_finset_sum]
  calc ∑ r, expect μ (fun w => walk σ 1 (Function.update st y .hit)
          (fun x => F1 w (Function.update ext y (tag w) x))
          (if Function.update st y .hit r = .fresh then F1 w 0 else freshAvg U fun a => F1 w {a}) (F1 w 0)
          (A' + 1) r) + expect μ (fun w => F1 w 0)
      = ∑ r, (expect μ (fun w => walk σ 1 (Function.update st y .hit)
          (fun x => F1 w (Function.update ext y (tag w) x))
          (if Function.update st y .hit r = .fresh then F1 w 0 else freshAvg U fun a => F1 w {a}) (F1 w 0)
          (A' + 1) r) + (if r = y then expect μ (fun w => F1 w 0) else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
    _ ≤ ∑ r, (walk σ 1 st (fun x => expect μ fun w => F1 w (ext x))
          (if st r = .fresh then expect μ (fun w => F1 w 0) else P) (expect μ fun w => F1 w 0) (A' + 1) r +
          (if r = y then P else 0)) := Finset.sum_le_sum fun r _ => hpt r
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp

end Walk

end leanSphincs.V2
