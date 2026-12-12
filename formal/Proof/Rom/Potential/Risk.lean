module

public import Proof.Rom.Potential.Selection

@[expose] public section

/-!
# The risk-to-go `R` and the supersolution

  `R(σ, n, k) = E_{Y∼Bin(n, p_Y)} E_{V∼Λ^k} E_{Y phantoms} E_T [ g(σ ⊕ (V, Y, T), n) ]`

with `n` paid steps and `k` signatures left, `Λ` uniform on kept views, `T` the selection draws of the live
messages (`tExp`), and `p_Y` the payment coin: `2ν` on the automated key, `p_std(x)` on the standard key. The `V`
views stand for the future signatures, the `Y` phantoms pay for future selections, and `T` holds the selections the
cache already determines. On the standard key the potential is `P = min(1, R + Λ(L, n))`, and `P = 1` once the
landed-pair counter `L` reaches the cap `Lmax`; the cap term `Λ` is a supermartingale that pays for that event.

`Supersolution`: `R ≤ 1`, `R(bad) = 1`, `R` nondecreasing in `n` and `k` (it is not claimed monotone in the state
order: `T`'s law depends on the cache), and the one-step inequality for every kernel row, under the run invariant
`Inv` at the budget `x`.
-/

open ENNReal

namespace leanSphincs.Rom

variable [Params]

open LoopWalk Base.Domination

/-! ## Completion operators -/

/-- `E_{V∼Λ^k}[F(d + V)]`: `k` uniform views (future signatures). -/
noncomputable def viewsAvg : ℕ → (Multiset Addition → ℝ≥0∞) → Multiset Addition → ℝ≥0∞
  | 0, F, d => F d
  | k + 1, F, d => freshAvg (Finset.univ : Finset View) fun v => viewsAvg k F (d + {Addition.uniform v})

/-- `E[F(d + Y phantoms)]` for `y` phantoms with independent uniform views. -/
noncomputable def phantomsAvg : ℕ → (Multiset Addition → ℝ≥0∞) → Multiset Addition → ℝ≥0∞
  | 0, F, d => F d
  | y + 1, F, d => freshAvg (Finset.univ : Finset View) fun u => phantomsAvg y F (d + {Addition.phantom u})

/-- `viewsAvg` is monotone in the function. -/
theorem viewsAvg_mono (k : ℕ) {F G : Multiset Addition → ℝ≥0∞} (h : ∀ W, F W ≤ G W) (d : Multiset Addition) :
    viewsAvg k F d ≤ viewsAvg k G d := by
  induction k generalizing d with
  | zero => exact h d
  | succ k ih =>
    simp only [viewsAvg, freshAvg]
    exact mul_le_mul_right (Finset.sum_le_sum fun v _ => ih _) _

/-- `E_{Y∼Bin(n, p)}[G(Y)]`. -/
noncomputable def binomAvg (n : ℕ) (p : ℝ≥0∞) (G : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ y ∈ Finset.range (n + 1), (n.choose y : ℝ≥0∞) * p ^ y * (1 - p) ^ (n - y) * G y

/-- The completion operator of `σ` with `n` steps and `k` signatures left: `F ↦ E_Y E_V E_ph E_T F(V + Y + T)`.
It depends on `σ` only through its cache, cached and signed messages. -/
noncomputable def compOp (pY : ℝ≥0∞) (σ : HState) (n k : ℕ) (F : Multiset Addition → ℝ≥0∞) : ℝ≥0∞ :=
  binomAvg n pY fun y => viewsAvg k (phantomsAvg y (tExp σ F)) 0

/-- **The risk-to-go** `R(σ, n, k)`: the completion operator applied to `g(σ ⊕ W, n)`. -/
noncomputable def risk (pY : ℝ≥0∞) (σ : HState) (n k : ℕ) : ℝ≥0∞ :=
  compOp pY σ n k fun W => gfun (σ.complete W) n

open Classical in
/-- **The standard potential** `P = min(1, R + Λ(L, n))`, `1` once bad or `L ≥ Lmax`. -/
noncomputable def riskStd (x : ℕ) (σ : HState) (n k : ℕ) : ℝ≥0∞ :=
  if σ.IsBad ∨ capOf x ≤ σ.landedLive then 1 else min 1 (risk (pStd x) σ n k + capLam x σ.landedLive n)

/-! ## The budget invariant and the supersolution structure -/

/-- The cached randomizers of a message. -/
noncomputable def cachedCount (σ : HState) (m : Message) : ℕ :=
  (Finset.univ.filter fun R => stOf σ m R ≠ .fresh).card

/-- Well-formedness of a real (uncompleted) hazard state, preserved by every kernel row:
- `cachedMsgs` is exactly the set of messages with a cached randomizer (so `liveMsgs`, the messages whose `T_m`
  is drawn, are the unsigned messages with a nonempty cache);
- every cached hit `(m, R) ↦ v` is the pending element `⟨real m R, v⟩`, and every pending element is such a hit
  (landed digests stay pending; in particular a real state has no phantom ids);
- for every unsigned `m`, its hits number at most the landed-pair counter `L` (so the cap on `L` bounds the hits,
  which the identity-mass bound `N0min_ge` needs). -/
structure HState.WF (σ : HState) : Prop where
  cachedMsgs_iff : ∀ m, m ∈ σ.cachedMsgs ↔ ∃ R, σ.cache m R ≠ .fresh
  hit_pending : ∀ m R v, σ.cache m R = .hit v → (⟨.real m R, v⟩ : PendingElt) ∈ σ.pending
  pending_hit : ∀ e ∈ σ.pending, ∃ m R, e.id = .real m R ∧ σ.cache m R = .hit e.view
  hits_le_landed : ∀ m, m ∉ σ.signed → hitCount σ m ≤ σ.landedLive

/-- The run invariant at budget `x`: `p + n ≤ x`, each message has at most `x − n` cached
randomizers (a step makes at most one probe and caches at most one digest), and the state is well formed. -/
def Inv (x : ℕ) (σ : HState) (n : ℕ) : Prop :=
  σ.probes + n ≤ x ∧ (∀ m, cachedCount σ m + n ≤ x) ∧ σ.WF

/-- A supersolution of the hazard game at budget `x`: `R ≤ 1`, `R(bad) = 1`, nondecreasing in `n` and `k`, and the
one-step inequality `E_μ[R(σ', n, k)] ≤ R(σ, n + cost, k + signs)` for every kernel row at a non-bad state within
the invariant. -/
structure Supersolution (x : ℕ) where
  R : HState → ℕ → ℕ → ℝ≥0∞
  le_one : ∀ σ n k, R σ n k ≤ 1
  of_bad : ∀ σ n k, σ.IsBad → R σ n k = 1
  mono_n : ∀ σ n k, Inv x σ (n + 1) → R σ n k ≤ R σ (n + 1) k
  mono_k : ∀ σ n k, R σ n k ≤ R σ n (k + 1)
  step : ∀ σ s μ n k, ¬ σ.IsBad → KernelRow σ s μ → Inv x σ (n + s.cost) →
    expect μ (fun σ' => R σ' n k) ≤ R σ (n + s.cost) (k + s.signs)

/-! ### Counts and well-formedness along the updates -/

theorem stOf_congr {σ σ' : HState} {m : Message} {R : Randomness} (h : σ'.cache m R = σ.cache m R) :
    stOf σ' m R = stOf σ m R := by
  simp only [stOf, h]

theorem cachedCount_congr {σ σ' : HState} (h : σ'.cache = σ.cache) (m : Message) :
    cachedCount σ' m = cachedCount σ m := by
  unfold cachedCount
  congr 1
  ext R
  simp only [Finset.mem_filter, stOf_congr (congrFun (congrFun h m) R)]

theorem hitCount_congr {σ σ' : HState} {m : Message} (h : ∀ R, σ'.cache m R = σ.cache m R) :
    hitCount σ' m = hitCount σ m := by
  unfold hitCount
  congr 1
  ext R
  simp only [Finset.mem_filter, stOf_congr (h R)]

/-- A cache that differs at most at `(m, R)` adds at most one position to any filter of the status map. -/
theorem card_filter_stOf_le {σ σ' : HState} {m : Message} {R : Randomness}
    (h : ∀ m' R', (m', R') ≠ (m, R) → σ'.cache m' R' = σ.cache m' R') (m' : Message) (P : LoopWalk.St → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun R' => P (stOf σ' m' R')).card ≤
      (Finset.univ.filter fun R' => P (stOf σ m' R')).card + 1 := by
  refine (Finset.card_le_card fun R' hR' => ?_).trans (Finset.card_insert_le R _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hR' ⊢
  by_cases hRR : R' = R
  · exact Or.inl hRR
  · exact Or.inr (stOf_congr (h m' R' fun he => hRR (congrArg Prod.snd he)) ▸ hR')

theorem cachedCount_le_of_agree {σ σ' : HState} {m : Message} {R : Randomness}
    (h : ∀ m' R', (m', R') ≠ (m, R) → σ'.cache m' R' = σ.cache m' R') (m' : Message) :
    cachedCount σ' m' ≤ cachedCount σ m' + 1 :=
  card_filter_stOf_le h m' (· ≠ .fresh)

theorem hitCount_le_of_agree {σ σ' : HState} {m : Message} {R : Randomness}
    (h : ∀ m' R', (m', R') ≠ (m, R) → σ'.cache m' R' = σ.cache m' R') (m' : Message) :
    hitCount σ' m' ≤ hitCount σ m' + 1 :=
  card_filter_stOf_le h m' (· = .hit)

/-- A miss adds no hit. -/
theorem hitCount_missDigest_le (σ : HState) (m : Message) (R : Randomness) (m' : Message) :
    hitCount (σ.missDigest m R) m' ≤ hitCount σ m' := by
  refine Finset.card_le_card fun R' hR' => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR' ⊢
  by_cases he : (m', R') = (m, R)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp [stOf, HState.missDigest_cache_self] at hR'
  · rwa [stOf_congr (σ.missDigest_cache_of_ne he)] at hR'

namespace HState.WF

variable {σ : HState}

/-- `WF` depends only on the cache, the cached messages, the pending set and `L`, and survives more signed
messages. -/
theorem of_eq (h : σ.WF) {σ' : HState} (hc : σ'.cache = σ.cache) (hm : σ'.cachedMsgs = σ.cachedMsgs)
    (hp : σ'.pending = σ.pending) (hl : σ'.landedLive = σ.landedLive) (hs : σ.signed ⊆ σ'.signed) :
    σ'.WF where
  cachedMsgs_iff m := by rw [hm, hc]; exact h.cachedMsgs_iff m
  hit_pending m R v hv := by rw [hc] at hv; rw [hp]; exact h.hit_pending m R v hv
  pending_hit e he := by rw [hp] at he; rw [hc]; exact h.pending_hit e he
  hits_le_landed m hm' := by
    rw [hitCount_congr fun R => congrFun (congrFun hc m) R, hl]
    exact h.hits_le_landed m fun h' => hm' (hs h')

/-- A landed fresh digest keeps the state well formed: its hit, its pending element and (for an unsigned message)
one more unit of `L` are added together. -/
theorem landDigest (h : σ.WF) {m : Message} {R : Randomness} (hR : σ.cache m R = .fresh) (v : View) :
    (σ.landDigest m R v).WF where
  cachedMsgs_iff m' := by
    change m' ∈ insert m σ.cachedMsgs ↔ _
    rw [Finset.mem_insert, h.cachedMsgs_iff]
    by_cases hm : m' = m
    · subst hm
      refine iff_of_true (Or.inl rfl) ⟨R, ?_⟩
      rw [σ.landDigest_cache_self]
      exact fun h' => by cases h'
    · simp only [hm, false_or]
      exact exists_congr fun R' => by rw [σ.landDigest_cache_of_ne v fun he => hm (congrArg Prod.fst he)]
  hit_pending m' R' v' hv := by
    change _ ∈ (⟨.real m R, v⟩ : PendingElt) ::ₘ σ.pending
    by_cases he : (m', R') = (m, R)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [σ.landDigest_cache_self] at hv
      cases hv
      exact Multiset.mem_cons_self _ _
    · rw [σ.landDigest_cache_of_ne v he] at hv
      exact Multiset.mem_cons_of_mem (h.hit_pending _ _ _ hv)
  pending_hit e he := by
    rcases Multiset.mem_cons.1 he with rfl | he
    · exact ⟨m, R, rfl, σ.landDigest_cache_self m R v⟩
    · obtain ⟨m', R', hid, hc⟩ := h.pending_hit e he
      refine ⟨m', R', hid, ?_⟩
      have hne : (m', R') ≠ (m, R) := fun he' => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
        rw [hR] at hc
        cases hc
      rw [σ.landDigest_cache_of_ne v hne]
      exact hc
  hits_le_landed m' hm' := by
    have hm'' : m' ∉ σ.signed := hm'
    have h1 := h.hits_le_landed m' hm''
    by_cases hmm : m' = m
    · subst hmm
      have h2 := hitCount_le_of_agree (m := m') (R := R) (fun _ _ h => σ.landDigest_cache_of_ne v h) m'
      change hitCount _ m' ≤ if m' ∈ σ.signed then σ.landedLive else σ.landedLive + 1
      simp only [hm'', ↓reduceIte]
      omega
    · rw [hitCount_congr fun R' => σ.landDigest_cache_of_ne v fun he => hmm (congrArg Prod.fst he)]
      change _ ≤ if m ∈ σ.signed then σ.landedLive else σ.landedLive + 1
      split_ifs <;> omega

/-- A missed fresh digest keeps the state well formed. -/
theorem missDigest (h : σ.WF) {m : Message} {R : Randomness} (hR : σ.cache m R = .fresh) :
    (σ.missDigest m R).WF where
  cachedMsgs_iff m' := by
    change m' ∈ insert m σ.cachedMsgs ↔ _
    rw [Finset.mem_insert, h.cachedMsgs_iff]
    by_cases hm : m' = m
    · subst hm
      refine iff_of_true (Or.inl rfl) ⟨R, ?_⟩
      rw [σ.missDigest_cache_self]
      exact fun h' => by cases h'
    · simp only [hm, false_or]
      exact exists_congr fun R' => by rw [σ.missDigest_cache_of_ne fun he => hm (congrArg Prod.fst he)]
  hit_pending m' R' v' hv := by
    by_cases he : (m', R') = (m, R)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [σ.missDigest_cache_self] at hv
      cases hv
    · rw [σ.missDigest_cache_of_ne he] at hv
      exact h.hit_pending _ _ _ hv
  pending_hit e he := by
    obtain ⟨m', R', hid, hc⟩ := h.pending_hit e he
    refine ⟨m', R', hid, ?_⟩
    have hne : (m', R') ≠ (m, R) := fun he' => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      rw [hR] at hc
      cases hc
    rw [σ.missDigest_cache_of_ne hne]
    exact hc
  hits_le_landed m' hm' :=
    (hitCount_missDigest_le σ m R m').trans (h.hits_le_landed m' hm')

/-- No pending element of a completion carries the label of an uncached pair: the real pending elements are cached
hits, and a completion adds only phantom copies. This is the label hypothesis of `expect_tagged_le_phantom` at
the completed states of a fresh digest. -/
theorem pending_complete_ne (h : σ.WF) {m : Message} {R : Randomness} (hR : σ.cache m R = .fresh)
    (W : Multiset Addition) : ∀ e ∈ (σ.complete W).pending, e.id ≠ .real m R := by
  intro e he hid
  simp only [HState.complete, Multiset.mem_add, Multiset.mem_bind] at he
  rcases he with he | ⟨a, -, ha⟩
  · obtain ⟨m', R', hid', hc⟩ := h.pending_hit e he
    rw [hid] at hid'
    obtain ⟨rfl, rfl⟩ : m = m' ∧ R = R' := by simpa using hid'
    rw [hR] at hc
    cases hc
  · cases a with
    | uniform v => simp [Addition.pends] at ha
    | tagged e' => simp [Addition.pends] at ha
    | phantom u =>
        simp only [Addition.pends, Multiset.mem_singleton] at ha
        rw [ha] at hid
        cases hid

end HState.WF

/-- Successors of a kernel row stay within the invariant: a step makes at most one probe and caches at most one
digest, signatures cache nothing, and every update preserves `WF` (`landDigest` adds the hit, its pending element
and, for an unsigned message, one to `L`; `missDigest` adds a miss; `markSigned` only drops messages from the cap
clause). -/
theorem KernelRow.inv_step {x : ℕ} {σ : HState} {s : StepClass} {μ : PMF HState} (h : KernelRow σ s μ)
    {n : ℕ} (hI : Inv x σ (n + s.cost)) : ∀ σ' ∈ μ.support, Inv x σ' n := by
  intro σ' hσ'
  obtain ⟨hp, hc, hwf⟩ := hI
  have hpr := h.probes_le σ' hσ'
  refine ⟨by omega, ?_⟩
  by_cases hs : s.IsLocal
  · obtain ⟨-, hca, hcm, hsg, -, hpe, hll⟩ := h.local_succ hs hσ'
    refine ⟨fun m => ?_, hwf.of_eq hca hcm hpe hll hsg.ge⟩
    rw [cachedCount_congr hca]
    have := hc m
    omega
  cases s with
  | digest m R =>
      obtain ⟨hfr, rfl⟩ := h
      have hc1 : ∀ m', cachedCount σ m' + n + 1 ≤ x := fun m' => by
        have := hc m'
        simp only [StepClass.cost] at this
        omega
      rcases mem_support_digestLaw hσ' with ⟨v, rfl⟩ | rfl
      · refine ⟨fun m' => ?_, hwf.landDigest hfr v⟩
        have := cachedCount_le_of_agree (m := m) (R := R) (fun _ _ h => σ.landDigest_cache_of_ne v h) m'
        have := hc1 m'
        omega
      · refine ⟨fun m' => ?_, hwf.missDigest hfr⟩
        have := cachedCount_le_of_agree (m := m) (R := R) (fun _ _ h => σ.missDigest_cache_of_ne h) m'
        have := hc1 m'
        omega
  | sign m =>
      obtain ⟨-, rfl⟩ := h
      have hc0 : ∀ m', cachedCount σ m' + n ≤ x := fun m' => hc m'
      rcases mem_support_signLaw hσ' with ⟨d, rfl⟩ | rfl
      · exact ⟨hc0, hwf.of_eq rfl rfl rfl rfl (Finset.subset_insert _ _)⟩
      · exact ⟨hc0, hwf.of_eq rfl rfl rfl rfl (Finset.subset_insert _ _)⟩
  | _ => exact absurd trivial hs

theorem HState.WF.init : HState.init.WF where
  cachedMsgs_iff m := by simp [HState.init]
  hit_pending m R v h := by simp [HState.init] at h
  pending_hit e he := by simp [HState.init] at he
  hits_le_landed m _ := by simp [hitCount, stOf, HState.init]

theorem Inv.init (x : ℕ) : Inv x HState.init x := by
  refine ⟨by simp [HState.init], fun m => ?_, HState.WF.init⟩
  have : cachedCount HState.init m = 0 := by
    simp [cachedCount, stOf, HState.init]
  omega

/-! ## Facts about the operators and `R` -/

/-! ### Expectations of finite sums -/

section ExpectSum

omit [Params]

variable {α : Type}

theorem expect_mixAp {V : Type} (μ : PMF α) (M : List (ℝ≥0∞ × Multiset V)) (F : α → Multiset V → ℝ≥0∞)
    (d : Multiset V) : expect μ (fun a => mixAp M (F a) d) = mixAp M (fun W => expect μ fun a => F a W) d := by
  induction M with
  | nil => simpa [mixAp] using expect_const μ 0
  | cons c M ih =>
    simp only [mixAp, List.map_cons, List.sum_cons] at ih ⊢
    rw [expect_add, expect_const_mul, ih]

end ExpectSum

/-! ### The selection groups -/

theorem phantomSet_nonempty : phantomSet.Nonempty := Finset.univ_nonempty.image _

theorem tExp_eq_foldr (σ : HState) (F : Multiset Addition → ℝ≥0∞) :
    tExp σ F = (liveMsgs σ).toList.foldr (fun m G => tGroup σ m G) F := rfl

theorem tExp_const (σ : HState) (c : ℝ≥0∞) : tExp σ (fun _ => c) = fun _ => c := by
  rw [tExp_eq_foldr]
  induction (liveMsgs σ).toList with
  | nil => rfl
  | cons m l ih =>
    rw [List.foldr_cons, ih]
    funext d
    exact grp_const landE_le_one phantomSet_nonempty _ _ c d

theorem tExp_mono (σ : HState) {F G : Multiset Addition → ℝ≥0∞} (h : ∀ W, F W ≤ G W) (W : Multiset Addition) :
    tExp σ F W ≤ tExp σ G W := by
  rw [tExp_eq_foldr, tExp_eq_foldr]
  induction (liveMsgs σ).toList generalizing W with
  | nil => exact h W
  | cons m l ih => exact grp_le_of_le _ _ ih W

theorem tExp_monotone (σ : HState) {F : Multiset Addition → ℝ≥0∞} (hF : Monotone' F) : Monotone' (tExp σ F) := by
  rw [tExp_eq_foldr]
  induction (liveMsgs σ).toList with
  | nil => exact hF
  | cons m l ih => exact grp_mono _ _ ih

/-- `E_T` is a finite mixture (`LoopWalk.grp_eq_mixAp`), so it commutes with expectations. -/
theorem expect_tExp {α : Type} (μ : PMF α) (σ : HState) (F : α → Multiset Addition → ℝ≥0∞) (W : Multiset Addition) :
    expect μ (fun a => tExp σ (F a) W) = tExp σ (fun W' => expect μ fun a => F a W') W := by
  simp only [tExp_eq_foldr]
  induction (liveMsgs σ).toList generalizing W with
  | nil => rfl
  | cons m l ih =>
    simp only [List.foldr_cons, tGroup]
    obtain ⟨M, hM⟩ := grp_eq_mixAp (σ := succRand) (p := landE) (A := digestAttemptLimit) (U := phantomSet)
      (stOf σ m) (extOf σ m)
    simp only [hM, expect_mixAp, ih]

/-! ### Averages over views, phantoms and `Bin(n, p)` -/

theorem freshAvg_view_monotone {F : Multiset Addition → ℝ≥0∞} (hF : Monotone' F) (f : View → Addition) :
    Monotone' fun d => freshAvg (Finset.univ : Finset View) fun v => F (d + {f v}) :=
  fun _ _ h => freshAvg_mono _ fun _ _ => hF _ _ (add_le_add_left h _)

/-- One more averaged addition raises a function nondecreasing in the completion. -/
theorem le_freshAvg_view {F : Multiset Addition → ℝ≥0∞} (hF : Monotone' F) (f : View → Addition)
    (d : Multiset Addition) : F d ≤ freshAvg (Finset.univ : Finset View) fun v => F (d + {f v}) := by
  calc F d = freshAvg (Finset.univ : Finset View) fun _ => F d := (freshAvg_const _ Finset.univ_nonempty _).symm
    _ ≤ _ := freshAvg_mono _ fun v _ => hF _ _ (Multiset.le_add_right _ _)

theorem viewsAvg_const (k : ℕ) (c : ℝ≥0∞) : viewsAvg k (fun _ => c) = fun _ => c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext d
    simp only [viewsAvg, ih]
    exact freshAvg_const _ Finset.univ_nonempty c

theorem viewsAvg_monotone (k : ℕ) {F : Multiset Addition → ℝ≥0∞} (hF : Monotone' F) : Monotone' (viewsAvg k F) := by
  induction k with
  | zero => exact hF
  | succ k ih => exact freshAvg_view_monotone ih _

theorem viewsAvg_le_succ (k : ℕ) {F : Multiset Addition → ℝ≥0∞} (hF : Monotone' F) (d : Multiset Addition) :
    viewsAvg k F d ≤ viewsAvg (k + 1) F d :=
  le_freshAvg_view (viewsAvg_monotone k hF) _ d

theorem expect_viewsAvg {α : Type} (μ : PMF α) (k : ℕ) (F : α → Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    expect μ (fun a => viewsAvg k (F a) d) = viewsAvg k (fun W => expect μ fun a => F a W) d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => simp only [viewsAvg, expect_freshAvg, ih]

theorem phantomsAvg_const (y : ℕ) (c : ℝ≥0∞) : phantomsAvg y (fun _ => c) = fun _ => c := by
  induction y with
  | zero => rfl
  | succ y ih =>
    funext d
    simp only [phantomsAvg, ih]
    exact freshAvg_const _ Finset.univ_nonempty c

theorem phantomsAvg_mono (y : ℕ) {F G : Multiset Addition → ℝ≥0∞} (h : ∀ W, F W ≤ G W) (d : Multiset Addition) :
    phantomsAvg y F d ≤ phantomsAvg y G d := by
  induction y generalizing d with
  | zero => exact h d
  | succ y ih => exact freshAvg_mono _ fun u _ => ih _

theorem phantomsAvg_monotone (y : ℕ) {F : Multiset Addition → ℝ≥0∞} (hF : Monotone' F) :
    Monotone' (phantomsAvg y F) := by
  induction y with
  | zero => exact hF
  | succ y ih => exact freshAvg_view_monotone ih _

theorem phantomsAvg_le_succ (y : ℕ) {F : Multiset Addition → ℝ≥0∞} (hF : Monotone' F) (d : Multiset Addition) :
    phantomsAvg y F d ≤ phantomsAvg (y + 1) F d :=
  le_freshAvg_view (phantomsAvg_monotone y hF) _ d

theorem expect_phantomsAvg {α : Type} (μ : PMF α) (y : ℕ) (F : α → Multiset Addition → ℝ≥0∞)
    (d : Multiset Addition) :
    expect μ (fun a => phantomsAvg y (F a) d) = phantomsAvg y (fun W => expect μ fun a => F a W) d := by
  induction y generalizing d with
  | zero => rfl
  | succ y ih => simp only [phantomsAvg, expect_freshAvg, ih]

section Binomial

omit [Params]

/-- The binomial weights sum to `1` (`p ≤ 1`). -/
theorem binomAvg_const (n : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) (c : ℝ≥0∞) : binomAvg n p (fun _ => c) = c := by
  have h := add_pow p (1 - p) n
  rw [add_tsub_cancel_of_le hp, one_pow] at h
  rw [binomAvg, ← Finset.sum_mul]
  generalize 1 - p = q at h ⊢
  have hs : ∑ y ∈ Finset.range (n + 1), (n.choose y : ℝ≥0∞) * p ^ y * q ^ (n - y) = 1 :=
    (Finset.sum_congr rfl fun y _ => by ring).trans h.symm
  rw [hs, one_mul]

theorem binomAvg_mono (n : ℕ) (p : ℝ≥0∞) {G G' : ℕ → ℝ≥0∞} (h : ∀ y, G y ≤ G' y) :
    binomAvg n p G ≤ binomAvg n p G' :=
  Finset.sum_le_sum fun y _ => mul_le_mul_right (h y) _

theorem expect_binomAvg {α : Type} (μ : PMF α) (n : ℕ) (p : ℝ≥0∞) (G : α → ℕ → ℝ≥0∞) :
    expect μ (fun a => binomAvg n p (G a)) = binomAvg n p fun y => expect μ fun a => G a y := by
  simp only [binomAvg, expect_finset_sum, expect_const_mul]

/-- Pascal's rule for binomial sums: `Bin(n + 1)` is `Bin(n)` plus an independent coin. -/
theorem binom_sum_succ {R : Type*} [CommSemiring R] (n : ℕ) (p q : R) (G : ℕ → R) :
    ∑ y ∈ Finset.range (n + 1 + 1), ((n + 1).choose y : R) * p ^ y * q ^ (n + 1 - y) * G y =
      p * ∑ y ∈ Finset.range (n + 1), (n.choose y : R) * p ^ y * q ^ (n - y) * G (y + 1) +
        q * ∑ y ∈ Finset.range (n + 1), (n.choose y : R) * p ^ y * q ^ (n - y) * G y := by
  have hA : ∑ y ∈ Finset.range (n + 1), (n.choose y : R) * p ^ (y + 1) * q ^ (n - y) * G (y + 1) =
      p * ∑ y ∈ Finset.range (n + 1), (n.choose y : R) * p ^ y * q ^ (n - y) * G (y + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hB : ∑ y ∈ Finset.range (n + 1), (n.choose (y + 1) : R) * p ^ (y + 1) * q ^ (n - y) * G (y + 1) +
      q ^ (n + 1) * G 0 = q * ∑ y ∈ Finset.range (n + 1), (n.choose y : R) * p ^ y * q ^ (n - y) * G y := by
    rw [Finset.sum_range_succ (fun y => (n.choose (y + 1) : R) * p ^ (y + 1) * q ^ (n - y) * G (y + 1)) n,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero,
      Finset.sum_range_succ' (fun y => (n.choose y : R) * p ^ y * q ^ (n - y) * G y), mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun y hy => ?_
      have hy := Finset.mem_range.1 hy
      rw [show n - y = n - (y + 1) + 1 by omega]
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      ring
  rw [Finset.sum_range_succ' (fun y => ((n + 1).choose y : R) * p ^ y * q ^ (n + 1 - y) * G y), ← hA, ← hB]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.add_sub_add_right,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  ring

/-- Pascal's rule for `binomAvg`. -/
theorem binomAvg_succ (n : ℕ) (p : ℝ≥0∞) (G : ℕ → ℝ≥0∞) :
    binomAvg (n + 1) p G = p * binomAvg n p (fun y => G (y + 1)) + (1 - p) * binomAvg n p G :=
  binom_sum_succ n p (1 - p) G

/-- `Bin(n + 1, p)` dominates `Bin(n, p)` stochastically: for `G` nondecreasing, `E G` grows with `n`. -/
theorem binomAvg_le_succ (n : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) {G : ℕ → ℝ≥0∞} (hG : ∀ y, G y ≤ G (y + 1)) :
    binomAvg n p G ≤ binomAvg (n + 1) p G := by
  rw [binomAvg_succ]
  calc binomAvg n p G = p * binomAvg n p G + (1 - p) * binomAvg n p G := by
        rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_right (binomAvg_mono n p hG) p) _

end Binomial

/-! ### The completion operator -/

/-- The completion operator is monotone in the function. -/
theorem compOp_mono (pY : ℝ≥0∞) (σ : HState) (n k : ℕ) {F G : Multiset Addition → ℝ≥0∞}
    (h : ∀ W, F W ≤ G W) : compOp pY σ n k F ≤ compOp pY σ n k G :=
  binomAvg_mono n pY fun y => viewsAvg_mono k (phantomsAvg_mono y (tExp_mono σ h)) 0

/-- The completion operator of a constant. -/
theorem compOp_const (pY : ℝ≥0∞) (hp : pY ≤ 1) (σ : HState) (n k : ℕ) (c : ℝ≥0∞) :
    compOp pY σ n k (fun _ => c) = c := by
  simp only [compOp, tExp_const, phantomsAvg_const, viewsAvg_const, binomAvg_const n hp]

/-- The completion operator is a mixture: it is at most `1` on functions at most `1` (`p ≤ 1`). -/
theorem compOp_le_one (pY : ℝ≥0∞) (hp : pY ≤ 1) (σ : HState) (n k : ℕ) (F : Multiset Addition → ℝ≥0∞)
    (hF : ∀ W, F W ≤ 1) : compOp pY σ n k F ≤ 1 :=
  (compOp_mono pY σ n k hF).trans (compOp_const pY hp σ n k 1).le

/-- The completion operator depends on the state only through its cache and its cached and signed messages. -/
theorem compOp_congr (pY : ℝ≥0∞) {σ σ' : HState} (hc : σ'.cache = σ.cache)
    (hm : σ'.cachedMsgs = σ.cachedMsgs) (hs : σ'.signed = σ.signed) (n k : ℕ) (F : Multiset Addition → ℝ≥0∞) :
    compOp pY σ' n k F = compOp pY σ n k F := by
  have hst : stOf σ' = stOf σ := by
    funext m R
    simp only [stOf, hc]
  have hext : extOf σ' = extOf σ := by
    funext m R
    simp only [extOf, hc]
  have hg : tGroup σ' = tGroup σ := by
    funext m G d
    simp only [tGroup, hst, hext]
  simp only [compOp, tExp, liveMsgs, hg, hm, hs]

/-- **Fubini** for the completion operator: an expectation over a law of states with the same completion law
commutes with it (it is a finite mixture, `LoopWalk.grp_eq_mixAp`). -/
theorem expect_compOp (pY : ℝ≥0∞) (σ : HState) (n k : ℕ) (μ : PMF HState)
    (F : HState → Multiset Addition → ℝ≥0∞) :
    expect μ (fun σ' => compOp pY σ n k (F σ')) = compOp pY σ n k (fun W => expect μ fun σ' => F σ' W) := by
  simp only [compOp, expect_binomAvg, expect_viewsAvg, expect_phantomsAvg, expect_tExp]

/-- One more paid step adds a `Bin` trial, i.e. possibly one more phantom, which only raises `g`:
the completion at `n` is dominated by the completion at `n + 1` on functions nondecreasing in phantoms. -/
theorem compOp_le_succ (pY : ℝ≥0∞) (hp : pY ≤ 1) (σ : HState) (n k : ℕ) (F : Multiset Addition → ℝ≥0∞)
    (hF : ∀ W W', W ≤ W' → F W ≤ F W') : compOp pY σ n k F ≤ compOp pY σ (n + 1) k F :=
  binomAvg_le_succ n hp fun y => viewsAvg_mono k (phantomsAvg_le_succ y (tExp_monotone σ hF)) 0

/-- One more signature left adds one uniform view, which only raises a function nondecreasing in the completion. -/
theorem compOp_le_succ_k (pY : ℝ≥0∞) (σ : HState) (n k : ℕ) (F : Multiset Addition → ℝ≥0∞)
    (hF : ∀ W W', W ≤ W' → F W ≤ F W') : compOp pY σ n k F ≤ compOp pY σ n (k + 1) F :=
  binomAvg_mono n pY fun y => viewsAvg_le_succ k (phantomsAvg_monotone y (tExp_monotone σ hF)) 0

theorem risk_le_one (pY : ℝ≥0∞) (hp : pY ≤ 1) (σ : HState) (n k : ℕ) : risk pY σ n k ≤ 1 :=
  compOp_le_one pY hp σ n k _ fun _ => gfun_le_one _ _

/-- `R(bad) = 1`: completions keep a bad state bad (`HState.isBad_mono`). -/
theorem risk_of_bad (pY : ℝ≥0∞) (hp : pY ≤ 1) (σ : HState) (h : σ.IsBad) (n k : ℕ) : risk pY σ n k = 1 := by
  unfold risk
  have : ∀ W, gfun (σ.complete W) n = 1 := fun W =>
    gfun_of_bad (HState.isBad_mono (σ.le_complete W) h) n
  simp_rw [this]
  exact compOp_const pY hp σ n k 1

/-- `R(σ, n, k) ≤ R(σ, n+1, k)`: one more step raises `g` (`gfun_le_succ`) and adds a possible phantom
(`compOp_le_succ`). -/
theorem risk_mono_n (pY : ℝ≥0∞) (hp : pY ≤ 1) (σ : HState) (n k : ℕ)
    (hb : (σ.probes + n + 1 : ℝ) < Security.HiddenDebt.spaceReal) :
    risk pY σ n k ≤ risk pY σ (n + 1) k := by
  unfold risk
  calc compOp pY σ n k (fun W => gfun (σ.complete W) n)
      ≤ compOp pY σ n k (fun W => gfun (σ.complete W) (n + 1)) :=
        compOp_mono pY σ n k fun W => gfun_le_succ _ n (by simpa [HState.complete] using hb)
    _ ≤ compOp pY σ (n + 1) k (fun W => gfun (σ.complete W) (n + 1)) :=
        compOp_le_succ pY hp σ n k _ fun W W' h => gfun_complete_mono σ W W' h (n + 1)

/-- `R(σ, n, k) ≤ R(σ, n, k+1)`: one more uniform view raises `g`. -/
theorem risk_mono_k (pY : ℝ≥0∞) (σ : HState) (n k : ℕ) : risk pY σ n k ≤ risk pY σ n (k + 1) :=
  compOp_le_succ_k pY σ n k _ fun W W' h => gfun_complete_mono σ W W' h n

end leanSphincs.Rom
