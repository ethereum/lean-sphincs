module

public import Model.Correctness
public import Model.SeedRecovery
public import Proof.VcvModel.Correctness
public import Proof.VcvModel.SeedRecovery
public import VCVio.OracleComp.EvalDist.Sum

/-!
# Bridge between the standalone `Model/` and the internal `Proof/VcvModel/`

Translates computations, schemes, and games between the self-contained, VCVio-free `Model/` and
the VCVio-based `Proof/VcvModel/` used throughout `Proof/`. All headline theorems in `Statements/`
are obtained by transporting the VCVio proofs across this bridge.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.VcvModel.Bridge

/-! ## Translating computations -/

/-- Translate a standalone `Model.OracleComp` to a VCVio `OracleComp` over the same spec. -/
def toVcv {ι : Type} {spec : Model.OracleSpec ι} {α : Type} :
    Model.OracleComp spec α → _root_.OracleComp (spec : _root_.OracleSpec.{0, 0} ι) α
  | .pure a => pure a
  | .query t k =>
      liftM (_root_.OracleSpec.query (spec := (spec : _root_.OracleSpec.{0, 0} ι)) t) >>=
        fun u ↦ toVcv (k u)

/-- Translate a VCVio `OracleComp` back to a standalone `Model.OracleComp`. -/
noncomputable def ofVcv {ι : Type} {spec : Model.OracleSpec ι} {α : Type} :
    _root_.OracleComp (spec : _root_.OracleSpec.{0, 0} ι) α → Model.OracleComp spec α :=
  _root_.OracleComp.construct Model.OracleComp.pure fun t _ next ↦ .query t next

section ToVcv

variable {ι : Type} {spec : Model.OracleSpec ι}

@[simp] theorem toVcv_pure {α : Type} (a : α) :
    toVcv (Model.OracleComp.pure (spec := spec) a) = pure a := rfl

@[simp] theorem toVcv_pure' {α : Type} (a : α) :
    toVcv (Pure.pure a : Model.OracleComp spec α) = pure a := rfl

@[simp] theorem toVcv_query {α : Type} (t : ι) (k : spec t → Model.OracleComp spec α) :
    toVcv (Model.OracleComp.query t k) =
      liftM (_root_.OracleSpec.query (spec := (spec : _root_.OracleSpec.{0, 0} ι)) t) >>=
        fun u ↦ toVcv (k u) := rfl

@[simp] theorem toVcv_doQuery (t : ι) :
    toVcv (Model.OracleSpec.query spec t) =
      liftM (_root_.OracleSpec.query (spec := (spec : _root_.OracleSpec.{0, 0} ι)) t) := by
  simp [Model.OracleSpec.query, Model.OracleComp.doQuery, toVcv]

@[simp] theorem toVcv_bind {α β : Type} (x : Model.OracleComp spec α)
    (f : α → Model.OracleComp spec β) :
    toVcv (x >>= f) = toVcv x >>= fun a ↦ toVcv (f a) := by
  induction x with
  | pure a => simp [Bind.bind, Model.OracleComp.bind]
  | query t k ih =>
    change toVcv (.query t fun u ↦ (k u) >>= f) = _
    simp only [toVcv_query, bind_assoc]
    congr 1
    funext u
    exact ih u

@[simp] theorem toVcv_map {α β : Type} (f : α → β) (x : Model.OracleComp spec α) :
    toVcv (f <$> x) = f <$> toVcv x := by
  rw [← bind_pure_comp, toVcv_bind]
  simp [bind_pure_comp]

@[simp] theorem ofVcv_toVcv {α : Type} (x : Model.OracleComp spec α) :
    ofVcv (toVcv x) = x := by
  induction x with
  | pure a => simp [ofVcv, toVcv, OracleComp.construct_pure]
  | query t k ih =>
    simp only [toVcv_query, ofVcv, OracleComp.construct_query_bind]
    congr 1
    funext u
    exact ih u

@[simp] theorem toVcv_ofVcv {α : Type} (x : _root_.OracleComp (spec : _root_.OracleSpec.{0, 0} ι) α) :
    toVcv (ofVcv x) = x := by
  induction x using OracleComp.inductionOn with
  | pure a => simp [ofVcv, OracleComp.construct_pure]
  | query_bind t k ih =>
    simp only [ofVcv, OracleComp.construct_query_bind, toVcv_query]
    congr 1
    funext u
    exact ih u

@[simp] theorem toVcv_mOfFn {α : Type} (n : ℕ) (f : Fin n → Model.OracleComp spec α) :
    toVcv (Model.mOfFn n f) = Fin.mOfFn n fun i ↦ toVcv (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Model.mOfFn, Fin.mOfFn, toVcv_bind, toVcv_pure', ih]

@[simp] theorem toVcv_withQueryCost {α : Type} (cost : ι → ℕ) (oa : Model.OracleComp spec α) :
    toVcv (Model.withQueryCost cost oa) = VcvModel.withQueryCost cost (toVcv oa) := by
  induction oa with
  | pure a =>
    simp [Model.withQueryCost, VcvModel.withQueryCost, OracleComp.construct_pure]
  | query t k ih =>
    simp only [Model.withQueryCost, VcvModel.withQueryCost, toVcv_query,
      OracleComp.construct_query_bind, toVcv_map, ih, bind_pure_comp]

theorem queryCostAtMost_iff {α : Type} (oa : Model.OracleComp spec α) (cost : ι → ℕ) (Q : ℕ) :
    Model.QueryCostAtMost oa cost Q ↔ VcvModel.QueryCostAtMost (toVcv oa) cost Q := by
  induction oa generalizing Q with
  | pure a =>
    simp [Model.QueryCostAtMost, VcvModel.QueryCostAtMost, isQueryBound_pure]
  | query t k ih =>
    simp only [Model.QueryCostAtMost, VcvModel.QueryCostAtMost, toVcv_query,
      isQueryBound_query_bind_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun u ↦ ih u (Q - cost t)

end ToVcv

/-! ## Specializing to the model's combined specs -/

/-- Translate a `Model.RandomPermutationOracles` computation to `VcvModel.RandomPermutationOracles`. -/
def toVcvRpm {α : Type} (oa : Model.OracleComp Model.RandomPermutationOracles α) :
    _root_.OracleComp VcvModel.RandomPermutationOracles α :=
  toVcv oa

@[simp] theorem toVcvRpm_pure {α : Type} (a : α) :
    toVcvRpm (Pure.pure a : Model.OracleComp Model.RandomPermutationOracles α) = pure a := rfl

@[simp] theorem toVcvRpm_bind {α β : Type}
    (x : Model.OracleComp Model.RandomPermutationOracles α)
    (f : α → Model.OracleComp Model.RandomPermutationOracles β) :
    toVcvRpm (x >>= f) = toVcvRpm x >>= fun a ↦ toVcvRpm (f a) :=
  toVcv_bind x f

@[simp] theorem toVcvRpm_map {α β : Type} (f : α → β)
    (x : Model.OracleComp Model.RandomPermutationOracles α) :
    toVcvRpm (f <$> x) = f <$> toVcvRpm x :=
  toVcv_map f x

@[simp] theorem toVcvRpm_mOfFn {α : Type} (n : ℕ)
    (f : Fin n → Model.OracleComp Model.RandomPermutationOracles α) :
    toVcvRpm (Model.mOfFn n f) = Fin.mOfFn n fun i ↦ toVcvRpm (f i) :=
  toVcv_mOfFn n f

@[simp] theorem toVcvRpm_withQueryCost {α : Type}
    (cost : (ℕ ⊕ PermutationQuery KeccakState) → ℕ)
    (oa : Model.OracleComp Model.RandomPermutationOracles α) :
    toVcvRpm (Model.withQueryCost cost oa) = VcvModel.withQueryCost cost (toVcvRpm oa) :=
  toVcv_withQueryCost cost oa

@[simp] theorem toVcvRpm_liftProb {α : Type} (p : Model.ProbComp α) :
    toVcvRpm (liftM p : Model.OracleComp Model.RandomPermutationOracles α) =
      (liftM (toVcv p) : _root_.OracleComp VcvModel.RandomPermutationOracles α) := by
  induction p with
  | pure a =>
    change pure a = liftComp (pure a) VcvModel.RandomPermutationOracles
    simp
  | query n k ih =>
    change liftM (VcvModel.RandomPermutationOracles.query (.inl n)) >>=
        (fun u ↦ toVcvRpm (Model.liftProb (k u))) =
      liftComp (liftM (unifSpec.query n) >>= fun u ↦ toVcv (k u))
        VcvModel.RandomPermutationOracles
    rw [liftComp_bind, liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    congr 1
    funext u
    exact ih u

theorem queryCostAtMost_rpm_iff {α : Type}
    (oa : Model.OracleComp Model.RandomPermutationOracles α)
    (cost : (ℕ ⊕ PermutationQuery KeccakState) → ℕ) (Q : ℕ) :
    Model.QueryCostAtMost oa cost Q ↔ VcvModel.QueryCostAtMost (toVcvRpm oa) cost Q :=
  queryCostAtMost_iff oa cost Q

/-- Translate a computation over `Model.RandomPermutationOracles +ₒ extra` to its VCVio counterpart. -/
def toVcvExt {ι : Type} {extra : _root_.OracleSpec.{0, 0} ι} {α : Type}
    (oa : Model.OracleComp (Model.OracleSpec.add Model.RandomPermutationOracles extra) α) :
    _root_.OracleComp (VcvModel.RandomPermutationOracles + extra) α :=
  toVcv oa

theorem queryCostAtMost_ext_iff {ι : Type} {extra : _root_.OracleSpec.{0, 0} ι} {α : Type}
    (oa : Model.OracleComp (Model.OracleSpec.add Model.RandomPermutationOracles extra) α)
    (cost : (ℕ ⊕ PermutationQuery KeccakState) ⊕ ι → ℕ) (Q : ℕ) :
    Model.QueryCostAtMost oa cost Q ↔ VcvModel.QueryCostAtMost (toVcvExt oa) cost Q :=
  queryCostAtMost_iff oa cost Q

/-! ## Simulation commutation -/

theorem toVcv_simulateQ {ι₁ ι₂ : Type} {s₁ : Model.OracleSpec ι₁} {s₂ : Model.OracleSpec ι₂}
    (impl : Model.QueryImpl s₁ (Model.OracleComp s₂))
    (implV : _root_.QueryImpl (s₁ : _root_.OracleSpec.{0, 0} ι₁)
      (_root_.OracleComp (s₂ : _root_.OracleSpec.{0, 0} ι₂)))
    (h : ∀ t, toVcv (impl t) = implV t) {α : Type} (oa : Model.OracleComp s₁ α) :
    toVcv (Model.simulateQ impl oa) = simulateQ implV (toVcv oa) := by
  induction oa with
  | pure a => simp [Model.simulateQ]
  | query t k ih =>
    simp only [Model.simulateQ, toVcv_bind, toVcv_query, simulateQ_bind, simulateQ_spec_query, h]
    congr 1
    funext u
    exact ih u

theorem toVcv_simulateQ_stateT {ι₁ ι₂ : Type} {s₁ : Model.OracleSpec ι₁} {s₂ : Model.OracleSpec ι₂}
    {σ : Type}
    (impl : Model.QueryImpl s₁ (StateT σ (Model.OracleComp s₂)))
    (implV : _root_.QueryImpl (s₁ : _root_.OracleSpec.{0, 0} ι₁)
      (StateT σ (_root_.OracleComp (s₂ : _root_.OracleSpec.{0, 0} ι₂))))
    (h : ∀ t st, toVcv ((impl t).run st) = (implV t).run st) {α : Type}
    (oa : Model.OracleComp s₁ α) (st : σ) :
    toVcv ((Model.simulateQ impl oa).run st) = (simulateQ implV (toVcv oa)).run st := by
  induction oa generalizing st with
  | pure a => simp [Model.simulateQ, StateT.run_pure]
  | query t k ih =>
    simp only [Model.simulateQ, StateT.run_bind, toVcv_bind, toVcv_query,
      simulateQ_bind, simulateQ_spec_query, h]
    congr 1
    funext ⟨u, st'⟩
    exact ih u st'

theorem toVcv_simulateQ_stateT_evalDistEq {ι₁ : Type} {s₁ : Model.OracleSpec ι₁} {σ : Type}
    (impl : Model.QueryImpl s₁ (StateT σ Model.ProbComp))
    (implV : _root_.QueryImpl (s₁ : _root_.OracleSpec.{0, 0} ι₁) (StateT σ ProbComp))
    (h : ∀ t st, toVcv ((impl t).run st) =ᵈ (implV t).run st) {α : Type}
    (oa : Model.OracleComp s₁ α) (st : σ) :
    toVcv ((Model.simulateQ impl oa).run st) =ᵈ (simulateQ implV (toVcv oa)).run st := by
  induction oa generalizing st with
  | pure a =>
    simp only [Model.simulateQ, StateT.run_pure, toVcv_pure']
    rfl
  | query t k ih =>
    simp only [Model.simulateQ, StateT.run_bind, toVcv_bind, toVcv_query,
      simulateQ_bind, simulateQ_spec_query]
    exact (h t st).bind fun ⟨u, st'⟩ ↦ ih u st'

/-! ## Probability semantics equivalence -/

theorem evalDist_eq_vcv_singleton {α : Type} (p : Model.ProbComp α) (a : α) :
    Model.evalDist p a = Pr{let y ← toVcv p}[y = a] := by
  induction p with
  | pure b =>
    classical
    simp only [Model.evalDist, PMF.pure_apply, toVcv_pure, prEvent_pure]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  | query n k ih =>
    simp only [Model.evalDist, PMF.bind_apply, Model.uniformFinPMF, PMF.ofFintype_apply,
      toVcv_query]
    rw [prEvent_bind_eq_tsum]
    refine tsum_congr fun u ↦ ?_
    rw [ih u, prEvent_liftM_query_eq_card_div]
    have hcard : (Finset.univ.filter (fun y : Fin (n + 1) ↦ y = u)).card = 1 := by
      rw [Finset.filter_eq']
      simp
    simp [hcard]

theorem prEvent_eq_vcv {α : Type} (p : Model.ProbComp α) (P : α → Prop) :
    Model.prEvent p P = Pr{let y ← toVcv p}[P y] := by
  classical
  rw [Model.prEvent, prEvent_eq_tsum_ite]
  refine tsum_congr fun a ↦ ?_
  split_ifs
  · exact evalDist_eq_vcv_singleton p a
  · rfl

theorem evalDistEq_iff_vcv {α : Type} (p q : Model.ProbComp α) :
    Model.EvalDistEq p q ↔ toVcv p =ᵈ toVcv q := by
  constructor
  · intro h
    refine evalDistEq_of_forall_prEvent_eq_output fun a ↦ ?_
    rw [← evalDist_eq_vcv_singleton, ← evalDist_eq_vcv_singleton, h]
  · intro h
    ext a
    rw [evalDist_eq_vcv_singleton, evalDist_eq_vcv_singleton]
    exact h.prEvent_eq (· = a)

/-! ## Uniform sampling equivalence -/

private theorem evalDist_map {α β : Type} (f : α → β) (x : Model.ProbComp α) :
    Model.evalDist (f <$> x) = (Model.evalDist x).map f := by
  induction x with
  | pure b =>
    ext y
    classical
    change Model.evalDist (.pure (f b)) y = _
    simp only [Model.evalDist, PMF.map_apply, PMF.pure_apply]
    rw [tsum_eq_single b]
    · simp
    · intro a ha; simp [ha]
  | query n k ih =>
    ext y
    change Model.evalDist (.query n fun u ↦ f <$> k u) y = _
    simp only [Model.evalDist, PMF.map_bind, PMF.bind_apply]
    refine tsum_congr fun u ↦ ?_
    rw [ih u]

private theorem evalDist_uniformFin (n : ℕ) (hn : 0 < n) (i : Fin n) :
    Model.evalDist (Model.uniformFin n hn) i = (n : ℝ≥0∞)⁻¹ := by
  cases n with
  | zero => omega
  | succ m =>
    simp [Model.uniformFin, Model.evalDist, Model.uniformFinPMF, PMF.ofFintype_apply]

theorem toVcv_uniformFintype_evalDistEq (α : Type) [Fintype α] [Nonempty α] [SampleableType α] :
    toVcv (Model.uniformFintype α) =ᵈ ($ᵗ α : ProbComp α) := by
  classical
  refine evalDistEq_of_forall_prEvent_eq_output fun a ↦ ?_
  rw [← evalDist_eq_vcv_singleton, SampleableType.prEvent_uniformSample_eq_singleton]
  unfold Model.uniformFintype
  rw [evalDist_map, PMF.map_apply]
  have hunique : ∀ i : Fin (Fintype.card α),
      (if a = (Fintype.equivFin α).symm i then
        Model.evalDist (Model.uniformFin (Fintype.card α) Fintype.card_pos) i else 0) =
      (if i = Fintype.equivFin α a then (Fintype.card α : ℝ≥0∞)⁻¹ else 0) := by
    intro i
    by_cases hi : i = Fintype.equivFin α a
    · subst hi
      simp [evalDist_uniformFin]
    · have hne : a ≠ (Fintype.equivFin α).symm i := fun h ↦ hi (by simp [h])
      simp [hi, hne]
  simp_rw [hunique]
  simp

theorem toVcv_uniformAvoiding_evalDistEq {S : Type} [DecidableEq S] [Fintype S] [Nonempty S]
    [SampleableType S] (l : List S) :
    toVcv (Model.uniformAvoiding l) =ᵈ VcvModel.uniformAvoiding l := by
  unfold Model.uniformAvoiding VcvModel.uniformAvoiding
  split_ifs with h
  · let : Nonempty {y // y ∉ l} := ⟨⟨h.choose, h.choose_spec⟩⟩
    let : SampleableType {y // y ∉ l} := SampleableType.subtype S (· ∉ l)
    rw [toVcv_map]
    exact (toVcv_uniformFintype_evalDistEq {y // y ∉ l}).map Subtype.val
  · exact toVcv_uniformFintype_evalDistEq S

private theorem uniformFintype_fintype_irrel (α : Type) (f₁ f₂ : Fintype α) [Nonempty α] :
    @Model.uniformFintype α f₁ _ = @Model.uniformFintype α f₂ _ := by
  cases Subsingleton.elim f₁ f₂
  rfl

private theorem uniformAvoiding_fintype_irrel {S : Type} [DecidableEq S] (f₁ f₂ : Fintype S)
    [Nonempty S] (l : List S) :
    @Model.uniformAvoiding S _ f₁ _ l = @Model.uniformAvoiding S _ f₂ _ l := by
  cases Subsingleton.elim f₁ f₂
  rfl

theorem toVcv_uniformPermutation_evalDistEq :
    toVcv Model.uniformPermutation =ᵈ VcvModel.uniformPermutation := by
  unfold Model.uniformPermutation VcvModel.uniformPermutation
  let : SampleableType (Equiv.Perm KeccakState) :=
    SampleableType.ofFintype (Equiv.Perm KeccakState)
  rw [uniformFintype_fintype_irrel (Equiv.Perm KeccakState) _ inferInstance]
  exact toVcv_uniformFintype_evalDistEq (Equiv.Perm KeccakState)

/-! ## Random permutation model equivalence -/

theorem toVcv_runWithRandomPermutation_evalDistEq {α : Type}
    (g : Model.OracleComp Model.RandomPermutationOracles α) :
    toVcv (Model.runWithRandomPermutation g) =ᵈ
      VcvModel.runWithRandomPermutation (toVcvRpm g) := by
  unfold Model.runWithRandomPermutation VcvModel.runWithRandomPermutation StateT.run'
  rw [toVcv_map]
  refine (toVcv_simulateQ_stateT_evalDistEq Model.lazyRandomPermutationOracles
    VcvModel.lazyRandomPermutationOracles ?_ g []).map Prod.fst
  intro t E
  rcases t with n | (x | y)
  · change toVcv (do let a ← Model.OracleSpec.unifSpec.query n; pure (a, E)) =ᵈ
      (do let a ← liftM (unifSpec.query n); pure (a, E))
    simp only [toVcv_bind, toVcv_doQuery, toVcv_pure']
    rfl
  · unfold Model.lazyRandomPermutationOracles VcvModel.lazyRandomPermutationOracles
      Model.lazyRandomPermutation VcvModel.lazyRandomPermutation
    dsimp only [StateT.run, StateT.mk]
    cases Model.forwardLookup E x with
    | some b => rfl
    | none =>
      have hstep := (toVcv_uniformAvoiding_evalDistEq (E.map Prod.snd)).map (fun y ↦ (y, (x, y) :: E))
      rw [← toVcv_map, ← uniformAvoiding_fintype_irrel Model.fintypeKeccakState inferInstance] at hstep
      exact hstep
  · unfold Model.lazyRandomPermutationOracles VcvModel.lazyRandomPermutationOracles
      Model.lazyRandomPermutation VcvModel.lazyRandomPermutation
    dsimp only [StateT.run, StateT.mk]
    cases Model.inverseLookup E y with
    | some a => rfl
    | none =>
      have hstep := (toVcv_uniformAvoiding_evalDistEq (E.map Prod.fst)).map (fun x ↦ (x, (x, y) :: E))
      rw [← toVcv_map, ← uniformAvoiding_fintype_irrel Model.fintypeKeccakState inferInstance] at hstep
      exact hstep

theorem prEvent_runWithRandomPermutation {α : Type}
    (g : Model.OracleComp Model.RandomPermutationOracles α) (P : α → Prop) :
    Model.prEvent (Model.runWithRandomPermutation g) P =
      Pr{let y ← VcvModel.runWithRandomPermutation (toVcvRpm g)}[P y] := by
  rw [prEvent_eq_vcv]
  exact (toVcv_runWithRandomPermutation_evalDistEq g).prEvent_eq P

theorem toVcv_simulateQ_permutationImpl (σ : Equiv.Perm KeccakState) {α : Type}
    (g : Model.OracleComp Model.RandomPermutationOracles α) :
    toVcv (Model.simulateQ (Model.permutationImpl σ) g) =
      simulateQ (VcvModel.permutationImpl σ) (toVcvRpm g) := by
  refine toVcv_simulateQ (Model.permutationImpl σ) (VcvModel.permutationImpl σ) ?_ g
  intro t
  rcases t with n | (x | y) <;>
    simp [Model.permutationImpl, VcvModel.permutationImpl]

/-! ## Scheme translation and headline theorem transport -/

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- Translate a standalone `Model.SignatureScheme` to a VCVio `VcvModel.SignatureScheme`. -/
def toVcvScheme
    (s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature) :
    VcvModel.SignatureScheme Seed PublicKey SecretKey Message Signature where
  sampleSeed := toVcv s.sampleSeed
  generateKeys seed := toVcvRpm (s.generateKeys seed)
  sign sk m := toVcvRpm (s.sign sk m)
  verify pk m sig := toVcvRpm (s.verify pk m sig)

theorem toVcv_countedOracles {numUsers : ℕ}
    (s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature)
    (secretKeys : Fin numUsers → SecretKey)
    (t : (ℕ ⊕ PermutationQuery KeccakState) ⊕ (Fin numUsers × Message))
    (st : QueryLog (VcvModel.SigningOracle numUsers Message Signature) × QueryCounts) :
    toVcvRpm ((Model.countedOracles s secretKeys t).run st) =
      (VcvModel.countedOracles (toVcvScheme s) secretKeys t).run st := by
  rcases t with t | ⟨u, m⟩
  · simp only [Model.countedOracles, VcvModel.countedOracles, StateT.run_bind, StateT.run_modify,
      StateT.run_monadLift, pure_bind]
    change (liftM (VcvModel.RandomPermutationOracles.query t) >>= fun a ↦
        pure (a, (st.1, st.2 + QueryCounts.single .direct (Model.permutationCallCost t)))) =
      (liftM (VcvModel.RandomPermutationOracles.query t) >>= fun a ↦
        pure (a, (st.1, st.2 + QueryCounts.single .direct (VcvModel.permutationCallCost t))))
    cases t <;> rfl
  · have hlhs : (Model.countedOracles s secretKeys (.inr (u, m))).run st =
        (Model.withQueryCost Model.permutationCallCost (s.sign (secretKeys u) m) >>=
          fun r ↦ pure (r.1, (st.1 ++ [⟨(u, m), r.1⟩],
            st.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2))) := by
      simp [Model.countedOracles, StateT.run_bind, StateT.run_modify, StateT.run_monadLift]
    have hrhs : (VcvModel.countedOracles (toVcvScheme s) secretKeys (.inr (u, m))).run st =
        (VcvModel.withQueryCost VcvModel.permutationCallCost ((toVcvScheme s).sign (secretKeys u) m) >>=
          fun r ↦ pure (r.1, (st.1 ++ [⟨(u, m), r.1⟩],
            st.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2))) := by
      simp [VcvModel.countedOracles, StateT.run_bind, StateT.run_modify, StateT.run_monadLift]
    rw [hlhs, hrhs]
    exact (toVcvRpm_bind _ _).trans (by rw [toVcvRpm_withQueryCost]; rfl)

theorem toVcvRpm_simulateQ_stateT {ι : Type} {extra : _root_.OracleSpec.{0, 0} ι} {σ : Type}
    (impl : Model.QueryImpl (Model.OracleSpec.add Model.RandomPermutationOracles extra)
      (StateT σ (Model.OracleComp Model.RandomPermutationOracles)))
    (implV : _root_.QueryImpl (VcvModel.RandomPermutationOracles + extra)
      (StateT σ (_root_.OracleComp VcvModel.RandomPermutationOracles)))
    (h : ∀ t st, toVcvRpm ((impl t).run st) = (implV t).run st) {α : Type}
    (oa : Model.OracleComp (Model.OracleSpec.add Model.RandomPermutationOracles extra) α)
    (st : σ) :
    toVcvRpm ((Model.simulateQ impl oa).run st) = (simulateQ implV (toVcvExt oa)).run st :=
  toVcv_simulateQ_stateT impl implV h oa st

theorem toVcv_forgeryGame [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adv : Model.Adversary numUsers PublicKey Message Signature) :
    toVcvRpm (Model.forgeryGame s adv) =
      VcvModel.forgeryGame (toVcvScheme s) (fun pks ↦ toVcvExt (adv pks)) := by
  unfold Model.forgeryGame VcvModel.forgeryGame
  simp only [toVcvRpm_bind, toVcvRpm_mOfFn, toVcvRpm_liftProb, toVcvRpm_withQueryCost,
    toVcvRpm_pure]
  congr 1
  funext keys
  rw [toVcvRpm_simulateQ_stateT (Model.countedOracles s _)
    (VcvModel.countedOracles (toVcvScheme s) _) (toVcv_countedOracles s _)]
  rfl

theorem toVcv_seedRecoveryGame [DecidableEq PublicKey]
    (s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adv : Model.SeedAdversary Seed PublicKey Message Signature) :
    toVcvRpm (Model.seedRecoveryGame s adv) =
      VcvModel.seedRecoveryGame (toVcvScheme s) (fun pk ↦ toVcvExt (adv pk)) := by
  unfold Model.seedRecoveryGame VcvModel.seedRecoveryGame
  simp only [toVcvRpm_bind, toVcvRpm_liftProb, toVcvRpm_withQueryCost, toVcvRpm_pure]
  congr 1
  funext seed
  congr 1
  funext ⟨⟨pk, sk⟩, keygenCalls⟩
  rw [toVcvRpm_simulateQ_stateT (Model.countedOracles s _)
    (VcvModel.countedOracles (toVcvScheme s) _) (toVcv_countedOracles s _)]
  rfl

theorem toVcv_correctnessGame
    (s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adv : Model.OracleComp Model.RandomPermutationOracles (Seed × Message)) :
    toVcvRpm (Model.correctnessGame s adv) =
      VcvModel.correctnessGame (toVcvScheme s) (toVcvRpm adv) := by
  unfold Model.correctnessGame VcvModel.correctnessGame
  simp only [toVcvRpm_bind, toVcvScheme]
  congr 1
  funext ⟨seed, m⟩
  congr 1
  funext ⟨pk, sk⟩
  congr 1
  funext resp
  cases resp <;> rfl

theorem toVcv_signingCostGame
    (s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adv : PublicKey →
      Model.OracleComp (Model.OracleSpec.add Model.RandomPermutationOracles
        (Model.OracleSpec.single Message (Option Signature))) Message) :
    toVcvRpm (Model.signingCostGame s adv) =
      VcvModel.signingCostGame (toVcvScheme s) (fun pk ↦ toVcvExt (adv pk)) := by
  unfold Model.signingCostGame VcvModel.signingCostGame
  simp only [toVcvRpm_bind, toVcvRpm_liftProb, toVcvRpm_withQueryCost, toVcvScheme]
  congr 1
  funext seed
  congr 1
  funext ⟨pk, sk⟩
  congr 1
  refine toVcv_simulateQ _ _ (fun t ↦ ?_) (adv pk)
  rcases t with t | m
  · change (liftM (VcvModel.RandomPermutationOracles.query t) >>= pure) =
      liftM (VcvModel.RandomPermutationOracles.query t)
    exact bind_pure _
  · rfl

/-- Transport SUF-CMA security from `VcvModel` to standalone `Model`. -/
theorem stronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    {s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature}
    {maxUsers : ℕ} {bounds : List (Finset QueryKind × ℕ)} {mode : Finset QueryKind}
    {securityBits : ℕ}
    (h : VcvModel.StronglyUnforgeable (toVcvScheme s) maxUsers bounds mode securityBits) :
    Model.StronglyUnforgeable s maxUsers bounds mode securityBits := by
  intro numUsers h1 hmax q hq adv
  unfold Model.advantage
  rw [prEvent_runWithRandomPermutation, toVcv_forgeryGame]
  exact h numUsers h1 hmax q hq (fun pks ↦ toVcvExt (adv pks))

/-- Transport seed-recovery resistance from `VcvModel` to standalone `Model`. -/
theorem seedRecoveryResistant [DecidableEq PublicKey]
    {s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature}
    {mode : Finset QueryKind} {securityBits : ℕ}
    (h : VcvModel.SeedRecoveryResistant (toVcvScheme s) mode securityBits) :
    Model.SeedRecoveryResistant s mode securityBits := by
  intro q hq adv
  unfold Model.seedRecoveryAdvantage
  rw [prEvent_runWithRandomPermutation, toVcv_seedRecoveryGame]
  exact h q hq (fun pk ↦ toVcvExt (adv pk))

/-- Transport correctness from `VcvModel` to standalone `Model`. -/
theorem correct {s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature}
    {failure : ℕ → ℝ≥0∞}
    (h : VcvModel.Correct (toVcvScheme s) failure) :
    Model.Correct s failure := by
  intro q hq adv hadv
  rw [prEvent_runWithRandomPermutation, toVcv_correctnessGame]
  exact h q hq (toVcvRpm adv) ((queryCostAtMost_rpm_iff adv _ q).mp hadv)

/-- Transport fixed honest-party costs from `VcvModel` to standalone `Model`. -/
theorem costsAtMost {s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature}
    {keygenCalls verifyCalls : ℕ}
    (h : VcvModel.CostsAtMost (toVcvScheme s) keygenCalls verifyCalls) :
    Model.CostsAtMost s keygenCalls verifyCalls where
  keygen seed := by
    rw [prEvent_runWithRandomPermutation, toVcvRpm_withQueryCost]
    exact h.keygen seed
  verify pk m sig := by
    rw [prEvent_runWithRandomPermutation, toVcvRpm_withQueryCost]
    exact h.verify pk m sig

/-- Transport adaptive signing cost bounds from `VcvModel` to standalone `Model`. -/
theorem signsWithin {s : Model.SignatureScheme Seed PublicKey SecretKey Message Signature}
    {maxSignings calls : ℕ} {failure : ℕ → ℝ≥0∞}
    (h : VcvModel.SignsWithin (toVcvScheme s) maxSignings calls failure) :
    Model.SignsWithin s maxSignings calls failure := by
  intro q adv hown hsign
  rw [prEvent_runWithRandomPermutation, toVcv_signingCostGame]
  exact h q (fun pk ↦ toVcvExt (adv pk))
    (fun pk ↦ (queryCostAtMost_ext_iff (adv pk) Model.ownCalls q).mp (hown pk))
    (fun pk ↦ (queryCostAtMost_ext_iff (adv pk) Model.signingRequests maxSignings).mp (hsign pk))

/-- Transport lazy-vs-eager random permutation equivalence from `VcvModel` to standalone `Model`. -/
theorem randomPermutationModelEquiv {α : Type}
    (hEager : ∀ g : _root_.OracleComp VcvModel.RandomPermutationOracles α,
      VcvModel.runWithRandomPermutation g =ᵈ
        VcvModel.uniformPermutation >>= fun σ ↦ simulateQ (VcvModel.permutationImpl σ) g)
    (game : Model.OracleComp Model.RandomPermutationOracles α) :
    Model.EvalDistEq (Model.runWithRandomPermutation game)
      (Model.uniformPermutation >>= fun σ ↦ Model.simulateQ (Model.permutationImpl σ) game) := by
  rw [evalDistEq_iff_vcv, toVcv_bind]
  refine (toVcv_runWithRandomPermutation_evalDistEq game).trans ?_
  refine (hEager (toVcvRpm game)).trans ?_
  refine toVcv_uniformPermutation_evalDistEq.symm.bind fun σ ↦ ?_
  rw [toVcv_simulateQ_permutationImpl]

/-- Transport event-level lazy-vs-eager equivalence from `VcvModel` to standalone `Model`. -/
theorem randomPermutationModelEquiv_prEvent {α : Type}
    (hEager : ∀ g : _root_.OracleComp VcvModel.RandomPermutationOracles α,
      VcvModel.runWithRandomPermutation g =ᵈ
        VcvModel.uniformPermutation >>= fun σ ↦ simulateQ (VcvModel.permutationImpl σ) g)
    (game : Model.OracleComp Model.RandomPermutationOracles α) (p : α → Prop) :
    Model.prEvent (Model.runWithRandomPermutation game) p =
      Model.prEvent (Model.uniformPermutation >>= fun σ ↦
        Model.simulateQ (Model.permutationImpl σ) game) p := by
  have h := randomPermutationModelEquiv hEager game
  unfold Model.prEvent
  rw [h]

end leanSphincs.VcvModel.Bridge
