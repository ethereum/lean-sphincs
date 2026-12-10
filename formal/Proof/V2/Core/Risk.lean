module

public import Proof.V2.Core.Selection

@[expose] public section

/-!
# The risk-to-go `R` and the supersolution (PHASE1B-v2 §1.5, §6.5; SELECTION §2.2, §2.3)

  `R(σ, n, k) = E_{Y∼Bin(n, p_Y)} E_{V∼Λ^k} E_{Y phantoms} E_T [ g(σ ⊕ (V, Y, T), n) ]`   (Def R)

with `Λ` uniform on kept views, `T` the selection draws of the live messages (`tExp`), `p_Y = 2ν` on automated and
`p_std(x)` on standard. On standard the potential is `P = min(1, R + Λ(L, n))`, and `P = 1` once `L ≥ Lmax`
(SELECTION §2.3).

`Supersolution` is BLUEPRINT §4.1's structure with Erratum 8: `R ≤ 1`, `R(bad) = 1`, `R` nondecreasing in `n` and
`k` only (it is not claimed monotone in the state order: `T`'s law depends on the cache), and the one-step
inequality for every kernel row, under the budget `p + n ≤ x < S/2`.
-/

open ENNReal

namespace leanSphincs.V2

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

/-- **Def R** (PHASE1B-v2 §1.5, SELECTION §2.2). -/
noncomputable def risk (pY : ℝ≥0∞) (σ : HState) (n k : ℕ) : ℝ≥0∞ :=
  compOp pY σ n k fun W => gfun (σ.complete W) n

open Classical in
/-- **The standard potential** `P = min(1, R + Λ(L, n))`, `1` once bad or `L ≥ Lmax` (SELECTION §2.3). -/
noncomputable def riskStd (x : ℕ) (σ : HState) (n k : ℕ) : ℝ≥0∞ :=
  if σ.IsBad ∨ capOf x ≤ σ.landedLive then 1 else min 1 (risk (pStd x) σ n k + capLam x σ.landedLive n)

/-! ## The budget invariant and the supersolution structure (BLUEPRINT §4.1 with Erratum 8; PHASE1B-v2 §6.5) -/

/-- The cached randomizers of a message. -/
noncomputable def cachedCount (σ : HState) (m : Message) : ℕ :=
  (Finset.univ.filter fun R => stOf σ m R ≠ .fresh).card

/-- Well-formedness of a real (uncompleted) hazard state, preserved by every kernel row:
- `cachedMsgs` is exactly the set of messages with a cached randomizer (so `liveMsgs`, the messages whose `T_m`
  is drawn, are the unsigned messages with a nonempty cache, SELECTION §2.1);
- every cached hit `(m, R) ↦ v` is the pending element `⟨real m R, v⟩`, and every pending element is such a hit
  (Erratum 1: landed digests stay pending; in particular a real state has no phantom ids);
- for every unsigned `m`, its hits number at most the landed-pair counter `L` (SELECTION §2.3: the cap on `L`
  bounds `h`, which Lemma N0 needs). -/
structure HState.WF (σ : HState) : Prop where
  cachedMsgs_iff : ∀ m, m ∈ σ.cachedMsgs ↔ ∃ R, σ.cache m R ≠ .fresh
  hit_pending : ∀ m R v, σ.cache m R = .hit v → (⟨.real m R, v⟩ : PendingElt) ∈ σ.pending
  pending_hit : ∀ e ∈ σ.pending, ∃ m R, e.id = .real m R ∧ σ.cache m R = .hit e.view
  hits_le_landed : ∀ m, m ∉ σ.signed → hitCount σ m ≤ σ.landedLive

/-- The run invariant at budget `x` (BLUEPRINT §5.2): `p + n ≤ x`, each message has at most `x − n` cached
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

/-- Successors of a kernel row stay within the invariant: a step makes at most one probe and caches at most one
digest, signatures cache nothing, and every update preserves `WF` (`landDigest` adds the hit, its pending element
and, for an unsigned message, one to `L`; `missDigest` adds a miss; `markSigned` only drops messages from the cap
clause). -/
theorem KernelRow.inv_step {x : ℕ} {σ : HState} {s : StepClass} {μ : PMF HState} (h : KernelRow σ s μ)
    {n : ℕ} (hI : Inv x σ (n + s.cost)) : ∀ σ' ∈ μ.support, Inv x σ' n := by
  sorry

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

variable {α ι : Type}

theorem expect_finset_sum (μ : PMF α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    expect μ (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expect μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expect_const μ 0
  | insert i s hi ih => simp only [Finset.sum_insert hi, expect_add, ih]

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

omit [Params] in
theorem expect_freshAvg {α W : Type} (μ : PMF α) (U : Finset W) (g : α → W → ℝ≥0∞) :
    expect μ (fun a => freshAvg U (g a)) = freshAvg U fun u => expect μ fun a => g a u := by
  simp only [freshAvg, expect_const_mul, expect_finset_sum]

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

/-- **(M6), (M7)**: one more paid step adds a `Bin` trial, i.e. possibly one more phantom, which only raises `g`:
the completion at `n` is dominated by the completion at `n + 1` on functions nondecreasing in phantoms. -/
theorem compOp_le_succ (pY : ℝ≥0∞) (hp : pY ≤ 1) (σ : HState) (n k : ℕ) (F : Multiset Addition → ℝ≥0∞)
    (hF : ∀ W W', W ≤ W' → F W ≤ F W') : compOp pY σ n k F ≤ compOp pY σ (n + 1) k F :=
  binomAvg_le_succ n hp fun y => viewsAvg_mono k (phantomsAvg_le_succ y (tExp_monotone σ hF)) 0

/-- **(M5)**: one more signature left adds one uniform view: `R(σ, n, k) ≤ R(σ, n, k+1)`. -/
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

/-- **(M7)**: `R(σ, n, k) ≤ R(σ, n+1, k)` (PHASE1B-v2 §3, (M4) and (M6)). -/
theorem risk_mono_n (pY : ℝ≥0∞) (hp : pY ≤ 1) (σ : HState) (n k : ℕ)
    (hb : (σ.probes + n + 1 : ℝ) < Security.HiddenDebt.spaceReal) :
    risk pY σ n k ≤ risk pY σ (n + 1) k := by
  unfold risk
  calc compOp pY σ n k (fun W => gfun (σ.complete W) n)
      ≤ compOp pY σ n k (fun W => gfun (σ.complete W) (n + 1)) :=
        compOp_mono pY σ n k fun W => gfun_le_succ _ n (by simpa [HState.complete] using hb)
    _ ≤ compOp pY σ (n + 1) k (fun W => gfun (σ.complete W) (n + 1)) :=
        compOp_le_succ pY hp σ n k _ fun W W' h => gfun_complete_mono σ W W' h (n + 1)

/-- **(M5)**: `R(σ, n, k) ≤ R(σ, n, k+1)`. -/
theorem risk_mono_k (pY : ℝ≥0∞) (σ : HState) (n k : ℕ) : risk pY σ n k ≤ risk pY σ n (k + 1) :=
  compOp_le_succ_k pY σ n k _ fun W W' h => gfun_complete_mono σ W W' h n

end leanSphincs.V2
