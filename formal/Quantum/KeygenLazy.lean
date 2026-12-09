module

public import Quantum.RoundCounts

@[expose] public section

/-!
# The honest computations at the `SK.prf` stage

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 10. The lazy challenger
(`Quantum/LazyRandomizers.lean`, `Quantum/RandomizerExchange.lean`) computes the honest keys when
the queries of the rest of key generation are *lazily good*: good for the seed stage, and
reading `rateKey` at no signed message's randomizer position, with no round entering the
permutation at a cell of `SK.prf`. The first condition is `Quantum/KeygenRounds.lean`'s. This
file reduces the other two to events on the **public rounds** of the computation: its Keccak-256
rounds under the public evaluation of the stage, a function of the stage's public part alone.
The argument is made for any **lazy family** (`LazyFamily`): a computation of the parameter, the
seed and `SK.prf` whose queries do not read `SK.prf`, are shaped, are good on the tables that are
not bad for the family's full computation (the key derivation followed by it), and are bounded in
number; key generation is the first instance (`keygenFamily`), the honest calls of
`Quantum/SignerCalls.lean` the second (`Quantum/HonestLazy.lean`).

* **The first stopped query.** `find?_queries_eq_of_agree`: two implementations agreeing on the
  queries a predicate does not stop at make the same queries up to the first stopped one;
  `find?_absorbInputs_eq_of_mem`, the same for the rounds of one call.
* **The public evaluation of the stage** (`toPublicTable p 0`, `Quantum/LazyRandomizers.lean`)
  **agrees with the honest table** on a shaped good query whose rounds read no cell of `SK.prf`
  (`publicHashes_prfReparam_eq_hashes`): `rateKey` agrees off the hidden positions, `capacityKeyIn`
  off the cells of `SK.prf`, and the derivations are read off the slots.
* **The public rounds.** `publicQueries F p`, `publicRounds F p`: the queries of the family's
  computation under the public evaluation at `p`, and the rounds of its Keccak-256 calls
  under the public permutation `spongePerm p.1 p.2.1`.
* **The bad event of the stage.** `PrfBad F θ m`: a public round enters at a cell of `SK.prf`,
  or reads `rateKey` at the randomizer position of a message of `m`.
  `exists_publicRound_of_prf`: an honest round at a cell of `SK.prf` is one (the honest and the
  public runs agree up to the first such round); `publicQueries_eq`: with no such round the
  public queries and rounds are the honest ones. **`lazyGoodQuery`**: on a table that is neither
  bad for the family (`BadTable F.full`) nor bad for the stage, every query of the family's
  computation is lazily good; `lazyGoodQuery_keygen` is the instance for key generation.

**Status.** This file states no security bound: it transfers the honest computations to the
lazy challenger. The count of `PrfBad` (over `SK.prf` and the κ-slots) is not here.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

universe u v

/-! ## The first stopped query -/

section queries

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

/-- **Two implementations agreeing on the queries a predicate does not stop at make the same
queries up to the first stopped one**, and the same queries when none is stopped. -/
theorem find?_queries_eq_of_agree (impl impl' : QueryImpl spec Id) (stop : ι → Bool)
    (h : ∀ t, stop t = false → impl' t = impl t) {α : Type v} (computation : OracleComp spec α) :
    (queries impl' computation).find? stop = (queries impl computation).find? stop ∧
      ((queries impl computation).find? stop = none →
        queries impl' computation = queries impl computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact ⟨rfl, fun _ ↦ rfl⟩
  | query_bind t next ih =>
    rw [queries_query_bind, queries_query_bind]
    cases hstop : stop t with
    | true =>
      refine ⟨by rw [List.find?_cons_of_pos hstop, List.find?_cons_of_pos hstop], fun h' ↦ ?_⟩
      rw [List.find?_cons_of_pos hstop] at h'
      exact absurd h' (Option.some_ne_none t)
    | false =>
      have hneg : ¬ stop t = true := by rw [hstop]; exact Bool.false_ne_true
      rw [h t hstop, List.find?_cons_of_neg hneg, List.find?_cons_of_neg hneg]
      exact ⟨(ih _).1, fun h' ↦ by rw [(ih _).2 h']⟩

end queries

section absorb

variable {Rate Capacity : Type} [AddCommGroup Rate] [AddCommGroup Capacity]

/-- The sponge tail is the rates of the rounds. -/
theorem spongeTailFrom_eq_map (φ : Equiv.Perm (Rate × Capacity)) :
    ∀ (state : Rate × Capacity) (blocks : List Rate),
      spongeTailFrom φ state blocks = (absorbInputs φ state blocks).map Prod.fst
  | _, [] => rfl
  | state, block :: rest => by
    rw [spongeTailFrom_cons, absorbInputs_cons, List.map_cons, spongeTailFrom_eq_map φ _ rest]

/-- **Two permutations agreeing at the rounds a predicate does not stop at find the same first
stopped round.** -/
theorem find?_absorbInputs_eq_of_mem (φ φ' : Equiv.Perm (Rate × Capacity))
    (p : Rate × Capacity → Bool) :
    ∀ (state : Rate × Capacity) (blocks : List Rate),
      (∀ x ∈ absorbInputs φ state blocks, p x = false → φ' x = φ x) →
        (absorbInputs φ' state blocks).find? p = (absorbInputs φ state blocks).find? p
  | _, [], _ => rfl
  | state, block :: rest, hp => by
    rw [absorbInputs_cons, absorbInputs_cons]
    cases hx : p (state.1 + block, state.2) with
    | true => rw [List.find?_cons_of_pos hx, List.find?_cons_of_pos hx]
    | false =>
      have hneg : ¬ p (state.1 + block, state.2) = true := by rw [hx]; exact Bool.false_ne_true
      rw [List.find?_cons_of_neg hneg, List.find?_cons_of_neg hneg,
        show absorbStep φ' state block = absorbStep φ state block from
          hp _ (List.mem_cons_self ..) hx]
      exact find?_absorbInputs_eq_of_mem φ φ' p _ rest fun x hx' ↦ hp x (List.mem_cons_of_mem _ hx')

end absorb

section roundCapacity

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity]

/-- The capacity a round reads depends on `capacityKeyIn` at its rate alone. -/
theorem roundCapacity_eq_of_keys_at {keys keys' : SpongeKeys Rate Capacity}
    (inner : Equiv.Perm (Rate × Capacity)) (state : Rate × Capacity)
    (hin : keys'.capacityKeyIn state.1 = keys.capacityKeyIn state.1)
    (hout : keys'.capacityKeyOut = keys.capacityKeyOut) :
    roundCapacity keys' inner state = roundCapacity keys inner state := by
  simp only [roundCapacity, hin, hout]

end roundCapacity

variable [Params]

/-! ## The public evaluation of the stage against the honest table -/

/-- The parameter of the public evaluation of the stage is the honest one. -/
theorem publicParameter_prfReparam (θ : PrfTable) :
    publicParameter (toPublicTable (prfReparam θ).1 0) = (decomposedTable θ.1.1).parameter := by
  rw [publicParameter_toPublicTable, ← PrfState.parameter_prfReparam]
  rfl

/-- **The public evaluation of the stage agrees with the honest table** on a shaped good query
whose Keccak-256 rounds read no cell of `SK.prf`. -/
theorem publicHashes_prfReparam_eq_hashes {θ : PrfTable} (hgood : GoodSeedStage θ.1)
    {m : Finset Message} {t : SchemeHashSpec.Domain}
    (hshape : QueryShape (decomposedTable θ.1.1).parameter θ.1.1.2.2 (decomposedTable θ.1.1).prf
      m t)
    (ht : GoodQuery θ.1 t)
    (hprf : ∀ input, t = .inl input →
      ∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
        rate ∉ prfKeyCells (tablePrf θ)) :
    publicHashes (toPublicTable (prfReparam θ).1 0) t = (decomposedTable θ.1.1).hashes t := by
  cases t with
  | inl input =>
    obtain ⟨hderivation, hrounds⟩ := ht
    rw [publicHashes_inl_of_derivationOf_eq_none _ (by rwa [publicParameter_prfReparam])]
    change _ = pure ((decomposedTable θ.1.1).keccakValue input)
    rw [HonestTable.keccakValue_eq, decomposedTable_view]
    congr 2
    rw [publicView, toPublicTable_keys, toPublicTable_inner, prfReparam_inner]
    refine spongeOutput_eq_of_keys_eq_on θ.1.1.2.1 (prfReparam_capacityKeyOut θ) _ ?_ ?_
    · intro rate hrate
      exact prfReparam_capacityKeyIn_of_notMem _ (hprf input rfl rate hrate)
    · intro capacity hcapacity
      rw [prfReparam_rateKey, seedStage_rateKey_of_notMem hgood (hrounds capacity hcapacity)]
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    obtain ⟨domain, hdomain, hreach, -, hinput⟩ := hshape.derivation_cases
    have hanswer := publicHashes_keygenHashInput (toPublicTable (prfReparam θ).1 0) domain
      θ.1.1.2.2 read
    rw [publicParameter_prfReparam, ite_eq_right hdomain, ← hinput] at hanswer
    rw [hanswer]
    change _ = pure ((decomposedTable θ.1.1).shakeValue input read)
    congr 1
    rw [hinput]
    change _ = (decomposedTable θ.1.1).secrets read domain
    rw [secrets_eq_slots hgood ⟨domain, hdomain, hreach⟩ read, slotsReading_eq_blocksReading]
    congr 1
    funext k
    rw [publicSlots_of_ne _ hdomain hreach, toPublicTable_otherSlots, prfReparam_otherSlots]

/-! ## The lazy families -/

/-- **A lazy family**: a computation of the parameter, the seed and `SK.prf` (the rest of key
generation, or key generation followed by the signer's calls), with the properties the transfer
to the lazy challenger needs: its queries do not depend on `SK.prf`; they are shaped at the honest
table; they are good on the tables that are not bad for the family's full computation (the key
derivation followed by it, counted by `Quantum/ComputationFraction.lean`); and they make at most
`roundBound` rounds under any permutation. -/
structure LazyFamily where
  /-- The result type of the full computation. -/
  {β : Type}
  /-- The full computation from the seed, whose bad tables the seed stage counts. -/
  full : MasterSeed → OracleComp SchemeHashSpec β
  /-- The result type of the computation. -/
  {α : Type}
  /-- The computation of the parameter, the seed and `SK.prf`. -/
  rest : PublicParameter → MasterSeed → HashOutput → OracleComp SchemeHashSpec α
  /-- The queries do not read `SK.prf`. -/
  queries_prf : ∀ (impl : QueryImpl SchemeHashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (prf prf' : HashOutput),
    queries impl (rest parameter seed prf) = queries impl (rest parameter seed prf')
  /-- The queries are shaped at the honest table, at any set of messages. -/
  shaped : ∀ (L : SeededHashes) (m : Finset Message),
    ∀ t ∈ queries L.hashes (rest L.parameter L.seed 0), QueryShape L.parameter L.seed L.prf m t
  /-- The queries are good on a table that is not bad for the full computation. -/
  good : ∀ θ : SlottedTable, ¬ BadTable full θ →
    ∀ t ∈ queries (decomposedTable θ.1).hashes (rest (decomposedTable θ.1).parameter θ.1.2.2 0),
      GoodQuery θ t
  /-- The bound on the rounds. -/
  roundBound : ℕ
  /-- The computation makes at most `roundBound` rounds under any permutation. -/
  rounds : ∀ (φ : Equiv.Perm SpongeState) (impl : QueryImpl SchemeHashSpec Id)
    (parameter : PublicParameter) (seed : MasterSeed) (prf : HashOutput),
    RoundsLE φ impl (rest parameter seed prf) roundBound

/-! ## The public rounds of a family -/

variable (F : LazyFamily)

/-- **The public queries of a family**: its computation under the public evaluation at the
public part `p`. -/
noncomputable def publicQueries (p : PrfPublic) : List SchemeHashSpec.Domain :=
  queries (publicHashes (toPublicTable p 0))
    (F.rest (publicParameter (toPublicTable p 0)) p.2.2.1 0)

/-- The Keccak-256 rounds of a query. -/
def keccakRoundsOf (φ : Equiv.Perm SpongeState) : SchemeHashSpec.Domain → List SpongeState
  | .inl input => absorbInputs φ 0 (blocks padFirst input)
  | .inr _ => []

/-- **The public rounds of a family**: the rounds of its Keccak-256 calls under the public
permutation of `p`. -/
noncomputable def publicRounds (p : PrfPublic) : List SpongeState :=
  (publicQueries F p).flatMap (keccakRoundsOf (spongePerm p.1 p.2.1))

theorem mem_publicRounds {p : PrfPublic} {input : HashInput}
    (hquery : .inl input ∈ publicQueries F p) {x : SpongeState}
    (hx : x ∈ absorbInputs (spongePerm p.1 p.2.1) 0 (blocks padFirst input)) :
    x ∈ publicRounds F p :=
  List.mem_flatMap.2 ⟨_, hquery, hx⟩

/-- **The bad event of the stage for a family**: a public round enters at a cell of `SK.prf`,
or reads `rateKey` at the randomizer position of a message of `m`. -/
def PrfBad (θ : PrfTable) (m : Finset Message) : Prop :=
  (∃ x ∈ publicRounds F (prfReparam θ).1, x.1 ∈ prfKeyCells (tablePrf θ)) ∨
    ∃ message ∈ m, ∃ x ∈ publicRounds F (prfReparam θ).1,
      roundCapacity (prfReparam θ).1.1 (prfReparam θ).1.2.1 x = randomizerPosition θ message

open scoped Classical in
/-- The queries the stage's public evaluation may not answer as the honest table does: not
shaped, not good, or with a round at a cell of `SK.prf`. -/
noncomputable def stopAt (θ : PrfTable) (m : Finset Message) (t : SchemeHashSpec.Domain) : Bool :=
  @decide (¬ (QueryShape (decomposedTable θ.1.1).parameter θ.1.1.2.2 (decomposedTable θ.1.1).prf
    m t ∧ GoodQuery θ.1 t ∧ ∀ input, t = .inl input →
      ∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
        rate ∉ prfKeyCells (tablePrf θ))) (Classical.propDecidable _)

open scoped Classical in
theorem stopAt_eq_false_iff (θ : PrfTable) (m : Finset Message) (t : SchemeHashSpec.Domain) :
    stopAt θ m t = false ↔
      QueryShape (decomposedTable θ.1.1).parameter θ.1.1.2.2 (decomposedTable θ.1.1).prf m t ∧
        GoodQuery θ.1 t ∧ ∀ input, t = .inl input →
          ∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
            rate ∉ prfKeyCells (tablePrf θ) := by
  rw [stopAt, @decide_eq_false_iff_not _ (Classical.propDecidable _), not_not]

open scoped Classical in
theorem stopAt_eq_true_iff (θ : PrfTable) (m : Finset Message) (t : SchemeHashSpec.Domain) :
    stopAt θ m t = true ↔
      ¬ (QueryShape (decomposedTable θ.1.1).parameter θ.1.1.2.2 (decomposedTable θ.1.1).prf m t ∧
        GoodQuery θ.1 t ∧ ∀ input, t = .inl input →
          ∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
            rate ∉ prfKeyCells (tablePrf θ)) := by
  rw [stopAt]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem hashes_decomposedTable' (θ : PrfTable) :
    (decomposedTable θ.1.1).hashes = viewHashes (spongePerm θ.1.1.1 θ.1.1.2.1) :=
  (decomposedTable θ.1.1).hashes_eq

open scoped Classical in
/-- A round enters at a cell of `SK.prf` (decided classically). -/
noncomputable def atPrfCell (prf : HashOutput) (x : SpongeState) : Bool :=
  @decide (x.1 ∈ prfKeyCells prf) (Classical.propDecidable _)

open scoped Classical in
theorem atPrfCell_eq_true_iff (prf : HashOutput) (x : SpongeState) :
    atPrfCell prf x = true ↔ x.1 ∈ prfKeyCells prf := by
  rw [atPrfCell]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

open scoped Classical in
theorem atPrfCell_eq_false_iff (prf : HashOutput) (x : SpongeState) :
    atPrfCell prf x = false ↔ x.1 ∉ prfKeyCells prf := by
  rw [atPrfCell]
  exact @decide_eq_false_iff_not _ (Classical.propDecidable _)

section transfer

variable {θ : PrfTable} (hθ : ¬ BadTable F.full θ.1) {m : Finset Message}
include hθ

theorem goodSeedStage_of_not_badTable : GoodSeedStage θ.1 :=
  not_not.1 (not_or.1 hθ).1

/-- The queries of the family's computation are good on a table that is not bad. -/
theorem goodQuery_rest :
    ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), GoodQuery θ.1 t :=
  F.good θ.1 hθ

omit hθ in
/-- The queries of the family's computation are shaped. -/
theorem shaped_rest :
    ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0),
      QueryShape (decomposedTable θ.1.1).parameter θ.1.1.2.2 (decomposedTable θ.1.1).prf m t :=
  F.shaped (decomposedTable θ.1.1).toSeededHashes m

/-- The public evaluation agrees with the honest table on the queries not stopped at. -/
theorem publicHashes_eq_of_stopAt_eq_false (t : SchemeHashSpec.Domain)
    (h : stopAt θ m t = false) :
    publicHashes (toPublicTable (prfReparam θ).1 0) t = (decomposedTable θ.1.1).hashes t := by
  obtain ⟨hshape, hgoodq, hprf⟩ := (stopAt_eq_false_iff θ m t).1 h
  exact publicHashes_prfReparam_eq_hashes (goodSeedStage_of_not_badTable F hθ) hshape hgoodq hprf

/-- The honest and the public queries of key generation agree up to the first stopped one. -/
theorem find?_publicQueries :
    (publicQueries F (prfReparam θ).1).find? (stopAt θ m) =
        (queries (decomposedTable θ.1.1).hashes
          (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)).find? (stopAt θ m) ∧
      ((queries (decomposedTable θ.1.1).hashes
          (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)).find? (stopAt θ m) = none →
        publicQueries F (prfReparam θ).1 =
          queries (decomposedTable θ.1.1).hashes
            (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)) := by
  have h := find?_queries_eq_of_agree (decomposedTable θ.1.1).hashes
    (publicHashes (toPublicTable (prfReparam θ).1 0)) (stopAt θ m)
    (fun t ht ↦ publicHashes_eq_of_stopAt_eq_false F hθ t ht)
    (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)
  rw [publicQueries, publicParameter_prfReparam, prfReparam_seed]
  exact h

/-- The public round of a query of key generation: a round stopping the predicate "at a cell of
`SK.prf`" is the same under the honest and the public permutation, on a good query. -/
theorem find?_absorbInputs_prfReparam {input : HashInput} (hgoodq : GoodQuery θ.1 (.inl input)) :
    (absorbInputs (spongePerm (prfReparam θ).1.1 (prfReparam θ).1.2.1) 0
        (blocks padFirst input)).find? (atPrfCell (tablePrf θ)) =
      (absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input)).find?
        (atPrfCell (tablePrf θ)) := by
  have hgood := goodSeedStage_of_not_badTable F hθ
  refine find?_absorbInputs_eq_of_mem _ _ _ 0 _ fun x hx hp ↦ ?_
  rw [prfReparam_inner]
  refine spongePerm_eq_of_keys_eq_at _ _ ?_ (prfReparam_capacityKeyOut θ) ?_
  · exact prfReparam_capacityKeyIn_of_notMem _ ((atPrfCell_eq_false_iff _ _).1 hp)
  · rw [prfReparam_rateKey]
    refine seedStage_rateKey_of_notMem hgood (hgoodq.2 _ ?_)
    rw [roundCapacities_eq_map_absorbInputs, List.mem_map]
    exact ⟨x, hx, (congrArg Prod.snd (spongePerm_apply_round _ _ _)).symm⟩

/-- **An honest round at a cell of `SK.prf` is a public one.** -/
theorem exists_publicRound_of_prf (m : Finset Message) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0))
    {input : HashInput} (hinput : t = .inl input) {rate : RateBits}
    (hrate : rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input))
    (hprf : rate ∈ prfKeyCells (tablePrf θ)) :
    ∃ x ∈ publicRounds F (prfReparam θ).1, x.1 ∈ prfKeyCells (tablePrf θ) := by
  classical
  -- The honest list has a stopped query: `t` itself.
  have hstop : stopAt θ m t = true := (stopAt_eq_true_iff θ m t).2 fun h ↦
    h.2.2 input hinput rate hrate hprf
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, (queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)).find? (stopAt θ m) = some t₀ := by
    cases hfind : (queries (decomposedTable θ.1.1).hashes
        (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)).find? (stopAt θ m) with
    | none => exact absurd hstop (List.find?_eq_none.1 hfind t ht)
    | some t₀ => exact ⟨t₀, rfl⟩
  have hpublic := (find?_publicQueries F hθ (m := m)).1.trans ht₀
  have hmem₀ : t₀ ∈ queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0) := List.mem_of_find?_eq_some ht₀
  have hstop₀ := (stopAt_eq_true_iff θ m t₀).1 (List.find?_some ht₀)
  have hshape₀ := shaped_rest F (m := m) t₀ hmem₀
  have hgood₀ := goodQuery_rest F hθ t₀ hmem₀
  -- `t₀` is stopped by a round at a cell of `SK.prf`.
  obtain ⟨input₀, rfl, rate₀, hrate₀, hprf₀⟩ : ∃ input₀, t₀ = .inl input₀ ∧
      ∃ rate₀ ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input₀),
        rate₀ ∈ prfKeyCells (tablePrf θ) := by
    by_contra hnot
    push Not at hnot
    exact hstop₀ ⟨hshape₀, hgood₀, fun input hinput rate hrate hprf ↦
      hnot input hinput rate hrate hprf⟩
  -- The first such round of `input₀` is the same under the public permutation.
  rw [spongeTail, spongeTailFrom_eq_map, List.mem_map] at hrate₀
  obtain ⟨x, hx, rfl⟩ := hrate₀
  have hstopx : atPrfCell (tablePrf θ) x = true := (atPrfCell_eq_true_iff _ _).2 hprf₀
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, (absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0
      (blocks padFirst input₀)).find? (atPrfCell (tablePrf θ)) = some x₀ := by
    cases hfind : (absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input₀)).find?
        (atPrfCell (tablePrf θ)) with
    | none => exact absurd hstopx (List.find?_eq_none.1 hfind x hx)
    | some x₀ => exact ⟨x₀, rfl⟩
  have hpublicx := (find?_absorbInputs_prfReparam F hθ hgood₀).trans hx₀
  refine ⟨x₀, mem_publicRounds F (List.mem_of_find?_eq_some hpublic)
    (List.mem_of_find?_eq_some hpublicx), ?_⟩
  exact (atPrfCell_eq_true_iff _ _).1 (List.find?_some hx₀)

/-- **With no honest round at a cell of `SK.prf`, the public queries are the honest ones.** -/
theorem publicQueries_eq (m : Finset Message)
    (hprf : ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), ∀ input, t = .inl input →
        ∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
          rate ∉ prfKeyCells (tablePrf θ)) :
    publicQueries F (prfReparam θ).1 =
      queries (decomposedTable θ.1.1).hashes
        (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0) := by
  refine (find?_publicQueries F hθ (m := m)).2 (List.find?_eq_none.2 fun t ht h ↦ ?_)
  exact (stopAt_eq_true_iff θ m t).1 h
    ⟨shaped_rest F t ht, goodQuery_rest F hθ t ht, hprf t ht⟩

/-- With no round of a good call at a cell of `SK.prf`, its public rounds are the honest ones. -/
theorem absorbInputs_prfReparam_eq {input : HashInput} (hgoodq : GoodQuery θ.1 (.inl input))
    (hprf : ∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
      rate ∉ prfKeyCells (tablePrf θ)) :
    absorbInputs (spongePerm (prfReparam θ).1.1 (prfReparam θ).1.2.1) 0 (blocks padFirst input) =
      absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input) := by
  have hgood := goodSeedStage_of_not_badTable F hθ
  refine (absorbInputs_eq_of_agree _ _ 0 _ fun x hx ↦ ?_).1
  rw [prfReparam_inner]
  refine spongePerm_eq_of_keys_eq_at _ _ ?_ (prfReparam_capacityKeyOut θ) ?_
  · refine prfReparam_capacityKeyIn_of_notMem _ (hprf x.1 ?_)
    rw [spongeTail, spongeTailFrom_eq_map, List.mem_map]
    exact ⟨x, hx, rfl⟩
  · rw [prfReparam_rateKey]
    refine seedStage_rateKey_of_notMem hgood (hgoodq.2 _ ?_)
    rw [roundCapacities_eq_map_absorbInputs, List.mem_map]
    exact ⟨x, hx, (congrArg Prod.snd (spongePerm_apply_round _ _ _)).symm⟩

/-- **On a table that is bad neither for the family nor for the stage, every query of the
family's computation is lazily good.** -/
theorem lazyGoodQuery (hprf : ¬ PrfBad F θ m) :
    ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), LazyGoodQuery θ m t := by
  rw [PrfBad, not_or] at hprf
  obtain ⟨hcells, hpositions⟩ := hprf
  -- No honest round is at a cell of `SK.prf`.
  have hnone : ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), ∀ input, t = .inl input →
        ∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
          rate ∉ prfKeyCells (tablePrf θ) :=
    fun t ht input hinput rate hrate hmem ↦
      hcells (exists_publicRound_of_prf F hθ m ht hinput hrate hmem)
  intro t ht
  refine lazyGoodQuery_of_queryShape θ (shaped_rest F t ht) fun input hinput _ ↦ ?_
  have hgoodq := goodQuery_rest F hθ t ht
  rw [hinput] at hgoodq
  refine ⟨fun rate hrate ↦ by rw [← tablePrf_eq]; exact hnone t ht input hinput rate hrate, ?_⟩
  intro capacity hcapacity
  refine ⟨hgoodq.2 capacity hcapacity, fun message hmessage heq ↦ hpositions ?_⟩
  refine ⟨message, hmessage, ?_⟩
  rw [roundCapacities_eq_map_absorbInputs, List.mem_map] at hcapacity
  obtain ⟨x, hx, rfl⟩ := hcapacity
  refine ⟨x, ?_, ?_⟩
  · refine mem_publicRounds F (input := input) ?_ ?_
    · rw [publicQueries_eq F hθ m hnone, ← hinput]
      exact ht
    · rw [absorbInputs_prfReparam_eq F hθ hgoodq (hnone t ht input hinput)]
      exact hx
  · rw [prfReparam_inner, roundCapacity_eq_of_keys_at _ _
      (prfReparam_capacityKeyIn_of_notMem _ (hnone t ht input hinput x.1
        (by rw [spongeTail, spongeTailFrom_eq_map, List.mem_map]; exact ⟨x, hx, rfl⟩)))
      (prfReparam_capacityKeyOut θ), heq]
    exact (congrArg Prod.snd (spongePerm_apply_round _ _ _)).symm

end transfer

/-! ## Key generation as a lazy family -/

/-- The queries of the rest of key generation do not depend on the `SK.prf` stored. -/
theorem queries_keygenRest_prf (impl : QueryImpl SchemeHashSpec Id)
    (parameter : PublicParameter) (seed : MasterSeed) (prf prf' : HashOutput) :
    queries impl (keygenRest parameter seed prf) =
      queries impl (keygenRest parameter seed prf') := by
  simp only [keygenRest, queries_bind, queries_pure]

/-- **Key generation as a lazy family**: the rest of key generation, with the key derivation
as its full computation and `keygenRoundBound` as its bound. -/
noncomputable def keygenFamily : LazyFamily where
  full := keygenOf
  rest := keygenRest
  queries_prf := queries_keygenRest_prf
  shaped := fun L m t ht ↦ SeededHashes.shaped_keygenRest L m 0 t ht
  good := fun θ hθ t ht ↦ by
    refine goodQuery_keygen θ hθ t ?_
    rw [SeededHashes.queries_keygenFromSeed]
    refine List.mem_cons_of_mem _ ?_
    rw [queries_keygenRest_prf _ _ _ _ 0]
    exact ht
  roundBound := keygenRoundBound
  rounds := fun φ impl parameter seed prf ↦
    (roundsLE_keygenRest φ impl parameter seed prf).mono (by rw [keygenRoundBound]; omega)

/-- **On a table that is bad neither for key generation nor for the stage, every query of the
rest of key generation is lazily good.** -/
theorem lazyGoodQuery_keygen {θ : PrfTable} (hθ : ¬ BadTable keygenOf θ.1) {m : Finset Message}
    (hprf : ¬ PrfBad keygenFamily θ m) :
    ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), LazyGoodQuery θ m t :=
  lazyGoodQuery keygenFamily hθ hprf

end leanSphincs.Quantum
