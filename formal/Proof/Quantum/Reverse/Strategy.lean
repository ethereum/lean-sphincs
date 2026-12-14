module

public import Proof.Quantum.RpmClassical.Game
public import Proof.Quantum.Games.Instances

@[expose] public section

/-!
# Deterministic classical strategies against the measured permutation oracle

A `Tree` is a deterministic classical strategy at a fixed public key: it stops with a forgery,
asks the forward (`false`) or inverse (`true`) direct port on a basis input `x : X × Z` and
continues on the answer, or asks the signing port and continues on the signer's answer.

At a world `w = (σ, s)` the direct ports of `classicalPermutation w` answer by the translated
permutation `perm w` and its inverse (`ans`), the signing port by the honest signer of
`permHonest p w`; `Tree.run` is the resulting forgery with its signing log, `Tree.directs` and
`Tree.signs` count the calls on that path, and `Tree.Fits t q s` is the all-path budget of at
most `q` direct calls and at most `s` signing requests.

`Tree.oneKey` compiles a tree into a classical one-key computation (coins unused, `π`/`π⁻¹` on
Keccak states through `keccakStateEquiv`, signing requests); `Tree.adv` and `adversary` into the
statement's one-user adversary. Its counted classical run at `σ` is exactly the tree's run with
the tree's counts (`Tree.countRunFrom_oneKey`, `joint_oneKeyOf`), and `Fits` becomes the
statement's all-path budgets (`queryCostAtMost_adversary`) and the QRPM game's `Bounded`
(`bounded_embed_oneKeyOf`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.Reverse

open Model Spec Transfer QuantumBridge _root_.Quantum _root_.leanSphincs.QuantumGame.Embedding
  RpmClassical

/-- The permutation of `X × Z` that the direct ports of `classicalPermutation w` translate. -/
def perm (w : PermWorld) : Equiv.Perm (X × Z) :=
  keccakStateEquiv.symm.trans (w.1.trans keccakStateEquiv)

/-- The classical answer of the forward (`false`) and inverse (`true`) direct port at `w`. -/
def ans (w : PermWorld) : Bool → X × Z → X × Z
  | false => perm w
  | true => (perm w).symm

theorem classicalPermutation_eq (w : PermWorld) :
    classicalPermutation w = classicalRpmOracle (perm w) := rfl

theorem rpmAction_eq (w : PermWorld) : rpmAction w.1 = rpmAct (perm w) := rfl

/-- A deterministic classical strategy: a forgery, a direct call on a basis input, or a signing
request, each call followed by the strategy on its answer. -/
inductive Tree where
  | done (f : F)
  | direct (i : Bool) (x : X × Z) (k : X × Z → Tree)
  | sign (m : Req) (k : Resp → Tree)

namespace Tree

/-- The forgery and signing log of a tree at the world `w`, after the signing log `log`. -/
noncomputable def run : Tree → Profile → PermWorld → Log → Output
  | done f, _, _, log => (f, log)
  | direct i x k, p, w, log => (k (ans w i x)).run p w log
  | sign m k, p, w, log =>
      (k ((permHonest p w).sign m)).run p w (log ++ [(m, (permHonest p w).sign m)])

/-- The number of direct calls on the path of a tree at the world `w`. -/
noncomputable def directs : Tree → Profile → PermWorld → ℕ
  | done _, _, _ => 0
  | direct i x k, p, w => 1 + (k (ans w i x)).directs p w
  | sign m k, p, w => (k ((permHonest p w).sign m)).directs p w

/-- The number of signing requests on the path of a tree at the world `w`. -/
noncomputable def signs : Tree → Profile → PermWorld → ℕ
  | done _, _, _ => 0
  | direct i x k, p, w => (k (ans w i x)).signs p w
  | sign m k, p, w => 1 + (k ((permHonest p w).sign m)).signs p w

/-- All-path budget: at most `q` direct calls and at most `s` signing requests on every path. -/
def Fits : Tree → ℕ → ℕ → Prop
  | done _, _, _ => True
  | direct _ _ k, q, s => 1 ≤ q ∧ ∀ y, (k y).Fits (q - 1) s
  | sign _ k, q, s => 1 ≤ s ∧ ∀ r, (k r).Fits q (s - 1)

theorem Fits.mono {t : Tree} {q s q' s' : ℕ} (h : t.Fits q s) (hq : q ≤ q') (hs : s ≤ s') :
    t.Fits q' s' := by
  induction t generalizing q s q' s' with
  | done f => trivial
  | direct i x k ih =>
    exact ⟨h.1.trans hq, fun y ↦ ih y (h.2 y) (by omega) hs⟩
  | sign m k ih =>
    exact ⟨h.1.trans hs, fun r ↦ ih r (h.2 r) hq (by omega)⟩

theorem Fits.directs_le {t : Tree} {q s : ℕ} (h : t.Fits q s) (p : Profile) (w : PermWorld) :
    t.directs p w ≤ q := by
  induction t generalizing q s with
  | done f => exact Nat.zero_le _
  | direct i x k ih =>
    have h1 : 1 ≤ q := h.1
    have h2 : (k (ans w i x)).directs p w ≤ q - 1 := ih (ans w i x) (h.2 (ans w i x))
    show 1 + (k (ans w i x)).directs p w ≤ q
    omega
  | sign m k ih => exact ih _ (h.2 _)

theorem Fits.signs_le {t : Tree} {q s : ℕ} (h : t.Fits q s) (p : Profile) (w : PermWorld) :
    t.signs p w ≤ s := by
  induction t generalizing q s with
  | done f => exact Nat.zero_le _
  | direct i x k ih => exact ih _ (h.2 _)
  | sign m k ih =>
    have h1 : 1 ≤ s := h.1
    have h2 : (k ((permHonest p w).sign m)).signs p w ≤ s - 1 := ih _ (h.2 _)
    show 1 + (k ((permHonest p w).sign m)).signs p w ≤ s
    omega

/-! ## Compilation into classical computations -/

/-- The statement's query of a direct call: `π` (`false`) or `π⁻¹` (`true`) at the Keccak state
of the basis input. -/
def query : Bool → X × Z → PermutationQuery KeccakState
  | false, x => .forward (keccakStateEquiv.symm x)
  | true, x => .inverse (keccakStateEquiv.symm x)

/-- A tree as a classical one-key computation: each direct call a query of `π`/`π⁻¹` whose answer
is read back through `keccakStateEquiv`, each signing request a query of the signing oracle. -/
def oneKey : Tree → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F
  | done f => pure f
  | direct i x k =>
      liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl (.inr (query i x)))) >>=
        fun (u : KeccakState) ↦ (k (keccakStateEquiv u)).oneKey
  | sign m k =>
      liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr m)) >>=
        fun (r : Resp) ↦ (k r).oneKey

/-- A tree as a computation of the statement's one-user adversary: the signing requests and the
forgery for the user `0`. -/
def adv : Tree →
    OracleComp (RandomPermutationOracles + SigningOracle 1 Req Bytes) (Fin 1 × Req × Bytes)
  | done f => pure (0, f)
  | direct i x k =>
      liftM ((RandomPermutationOracles + SigningOracle 1 Req Bytes).query
          (.inl (.inr (query i x)))) >>=
        fun (u : KeccakState) ↦ (k (keccakStateEquiv u)).adv
  | sign m k =>
      liftM ((RandomPermutationOracles + SigningOracle 1 Req Bytes).query (.inr (0, m))) >>=
        fun (r : Option Bytes) ↦ (k r).adv

/-- The fixed permutation answers the query of a direct call with the Keccak state of `ans`. -/
theorem permutationImpl_query (σ : Equiv.Perm KeccakState) (s : Seed) (i : Bool) (x : X × Z) :
    permutationImpl σ (.inr (query i x)) = pure (keccakStateEquiv.symm (ans (σ, s) i x)) := by
  cases i <;> simp [permutationImpl, query, ans, perm]

/-- **The counted classical run of a compiled tree at a fixed permutation**: from the log `log`
and the counts `d`, `c`, it returns the tree's run at `(σ, s)` and adds the tree's direct calls
and signing requests on that path. -/
theorem countRunFrom_oneKey (p : Profile) (σ : Equiv.Perm KeccakState) (s : Seed) (t : Tree)
    (log : Log) (d c : ℕ) :
    simulateQ (permutationImpl σ) (countRunFrom (permHonest p (σ, s)).sign (log, d, c) t.oneKey) =
      pure (t.run p (σ, s) log, d + t.directs p (σ, s), c + t.signs p (σ, s)) := by
  induction t generalizing log d c with
  | done f => simp [oneKey, run, directs, signs]
  | direct i x k ih =>
    rw [oneKey, countRunFrom_query_bind_direct, simulateQ_bind, simulateQ_spec_query,
      permutationImpl_query σ s, pure_bind, Equiv.apply_symm_apply, ih, run, directs, signs,
      Nat.add_assoc]
  | sign m k ih =>
    rw [oneKey, countRunFrom_query_bind_sign, ih, run, directs, signs, Nat.add_assoc]

end Tree

/-- A strategy family, one tree for each public key, as a classical one-key adversary. -/
def oneKeyOf (t : PK → Tree) : OneKey := fun pk ↦ (t pk).oneKey

/-- A strategy family as the statement's one-user adversary. -/
def adversary (t : PK → Tree) : Model.Adversary 1 PK Req Bytes := fun pks ↦ (t (pks 0)).adv

/-- **The fixed run of a compiled strategy family**: the run of the tree of the honest public key
of `permHonest p (σ, s)`, with its direct calls and signing requests. -/
theorem joint_oneKeyOf (p : Profile) (σ : Equiv.Perm KeccakState) (s : Seed) (t : PK → Tree) :
    joint p σ s (oneKeyOf t) =
      pure ((t (permHonest p (σ, s)).pk).run p (σ, s) [],
        (t (permHonest p (σ, s)).pk).directs p (σ, s),
        (t (permHonest p (σ, s)).pk).signs p (σ, s)) := by
  rw [joint, ← schemeAt_eq]
  refine (Tree.countRunFrom_oneKey p σ s (t (permHonest p (σ, s)).pk) [] 0 0).trans ?_
  simp only [Nat.zero_add]

/-! ## Budgets -/

namespace Tree

/-- A tree within budget makes at most `q` queries of `π`/`π⁻¹` and at most `s` signing requests
on every path of its one-key computation, under any weights charging at most one per query of
its kind and nothing for the other kind. -/
theorem queryCostAtMost_oneKey {t : Tree} {q s : ℕ} (h : t.Fits q s)
    (wd ws : (RandomPermutationOracles + (Req →ₒ Resp)).Domain → ℕ)
    (hd : ∀ u, wd (.inl (.inr u)) ≤ 1) (hdm : ∀ m, wd (.inr m) = 0)
    (hs : ∀ m, ws (.inr m) ≤ 1) (hsu : ∀ u, ws (.inl (.inr u)) = 0) :
    QueryCostAtMost t.oneKey wd q ∧ QueryCostAtMost t.oneKey ws s := by
  induction t generalizing q s with
  | done f => exact ⟨trivial, trivial⟩
  | direct i x k ih =>
    rw [oneKey]
    refine ⟨(isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨(hd _).trans h.1, fun u ↦ (ih _ (h.2 _)).1.mono (by have := hd (query i x); omega)⟩,
      (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨by rw [hsu]; exact Nat.zero_le _, fun u ↦ ?_⟩⟩
    rw [hsu, Nat.sub_zero]
    exact (ih _ (h.2 _)).2
  | sign m k ih =>
    rw [oneKey]
    refine ⟨(isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨by rw [hdm]; exact Nat.zero_le _, fun r ↦ ?_⟩,
      (isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨(hs _).trans h.1, fun r ↦ (ih _ (h.2 _)).2.mono (by have := hs m; omega)⟩⟩
    rw [hdm, Nat.sub_zero]
    exact (ih _ (h.2 _)).1

/-- The same for the statement's one-user computation `Tree.adv`. -/
theorem queryCostAtMost_adv {t : Tree} {q s : ℕ} (h : t.Fits q s)
    (wd ws : (RandomPermutationOracles + SigningOracle 1 Req Bytes).Domain → ℕ)
    (hd : ∀ u, wd (.inl (.inr u)) ≤ 1) (hdm : ∀ m, wd (.inr m) = 0)
    (hs : ∀ m, ws (.inr m) ≤ 1) (hsu : ∀ u, ws (.inl (.inr u)) = 0) :
    QueryCostAtMost t.adv wd q ∧ QueryCostAtMost t.adv ws s := by
  induction t generalizing q s with
  | done f => exact ⟨trivial, trivial⟩
  | direct i x k ih =>
    rw [adv]
    refine ⟨(isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨(hd _).trans h.1, fun u ↦ (ih _ (h.2 _)).1.mono (by have := hd (query i x); omega)⟩,
      (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨by rw [hsu]; exact Nat.zero_le _, fun u ↦ ?_⟩⟩
    rw [hsu, Nat.sub_zero]
    exact (ih _ (h.2 _)).2
  | sign m k ih =>
    rw [adv]
    refine ⟨(isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨by rw [hdm]; exact Nat.zero_le _, fun r ↦ ?_⟩,
      (isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨(hs _).trans h.1, fun r ↦ (ih _ (h.2 _)).2.mono (by have := hs (0, m); omega)⟩⟩
    rw [hdm, Nat.sub_zero]
    exact (ih _ (h.2 _)).1

end Tree

/-- **The statement's budgets of a compiled strategy family**: for every list of public keys and
on every path, at most `q` calls of `π`/`π⁻¹` and at most `s` signing requests. -/
theorem queryCostAtMost_adversary {t : PK → Tree} {q s : ℕ} (h : ∀ pk, (t pk).Fits q s)
    (pks : Fin 1 → PK) :
    QueryCostAtMost (adversary t pks) ownCalls q ∧
      QueryCostAtMost (adversary t pks) signingRequests s :=
  Tree.queryCostAtMost_adv (h (pks 0)) ownCalls signingRequests (fun _ ↦ le_rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ rfl)

/-- The classical budgets of the compiled one-key adversary. -/
theorem queryCostAtMost_oneKeyOf {t : PK → Tree} {q s : ℕ} (h : ∀ pk, (t pk).Fits q s)
    (pk : PK) :
    QueryCostAtMost (oneKeyOf t pk) directCost q ∧ QueryCostAtMost (oneKeyOf t pk) signCost s :=
  Tree.queryCostAtMost_oneKey (h pk) directCost signCost (fun _ ↦ le_rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ rfl)

/-- **`Fits` is the QRPM game's `Bounded`** for the embedded compiled one-key adversary. -/
theorem bounded_embed_oneKeyOf {t : PK → Tree} {q s : ℕ} (h : ∀ pk, (t pk).Fits q s) :
    Bounded (calls.embed (oneKeyOf t)) q s :=
  bounded_embed calls (fun pk ↦ (queryCostAtMost_oneKeyOf h pk).1)
    (fun pk ↦ (queryCostAtMost_oneKeyOf h pk).2)

end leanSphincs.QuantumGame.Reverse

end
