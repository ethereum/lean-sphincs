module

public import Quantum.SeedStage

@[expose] public section

/-!
# The public evaluation: the honest algorithms with the derivations answered by the slots

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 5: the evaluation of the honest
algorithms from the public part of the seed stage (`PublicTable`, `Quantum/SeedStage.lean`:
the staged keys, the inner permutation and the slots), and its agreement with the honest table's
evaluation on the good set `GoodSeedStage`. The seed-level view lemma
(`avg_hiddenMass_seedCells_seedReparam_le`) asks for the challenger's run to be a function of the
public part; this file supplies the function and the condition under which it is the run.

* **The queries of a computation.** `queries impl computation`: the oracle inputs a computation
  queries when every query is answered by a deterministic implementation `impl`, in order
  (`queries_pure`, `queries_query_bind`, `queries_bind`, `queries_map`, `queries_ite`,
  `queries_dite`); `simulateQ_eq_of_forall_mem_queries`: two implementations that agree on these
  inputs give the same result. This is generic over the oracle specification.
* **The derivations by their inputs.** `derivationOfFields parameter inputParameter fields`:
  the seed derivation an address names, the key derivation (type `KEYS = 9`, parameter `keyTag`)
  or a derivation at `parameter` (`keygenDomainOfFields`); `derivationOf parameter input`: the
  derivation an input of the derivations' length (`hashBytes + 54` bytes) names, by its first
  `hashBytes + 22` bytes, the seed bytes unread; `derivationOf_honest`: the honest derivation
  inputs name their derivations, whatever the seed.
* **The public implementation.** `publicView P`, the sponge over the staged keys;
  `publicSlots P domain`, the slots of a derivation, one rate per squeeze round (the key slot at
  round `0` for the key derivation, zero beyond); `blocksReading blocksOf read`, the reading of
  a read's bytes off a sequence of rates; `publicParameter P`, the parameter read off the key
  slot; `publicHashes P`, the two oracles: a SHAKE256 input that names a derivation is answered
  by its slots, a Keccak-256 input that names one by its slot of round `0`, every other input by
  the sponge over the public view; `publicRun P computation`, the public evaluation.
  `publicHashes_keygenHashInput`: a derivation input is answered by its slots whatever its seed
  bytes, so the implementation never reads the seed.
* **The good queries and the transfer.** `NotHidden θ capacity`: the capacity is no hidden
  position of `θ`; `GoodQuery θ`: a SHAKE256 input that names a derivation is the honest
  derivation input at the table's seed (read to the key derivation's bytes when it names the key
  derivation), so that its value is read off the slots; every other call, the squeeze rounds of
  a SHAKE256 call included, reads `rateKey` at no hidden position (`goodQuery_derivation`,
  `goodQuery_inr_of_length_ne`, `goodQuery_inl_of_length_ne`). On the good set:
  `publicParameter_seedReparam` and `publicSlots_seedReparam`, the public parameter and the
  slots are the table's parameter and derivation output blocks (the transfer facts of
  `Quantum/SeedStage.lean`); `publicHashes_eq_hashes`: the public answer to a good query is the
  table's; **`publicRun_eq_run`**: a computation all of whose queries against the table are good
  evaluates publicly to the table's value; `publicRun_keygenFromSeed`, `publicRun_sign`: the
  keys and the signature of a message, when the algorithms' queries are good.
* **The public table and the seed.** The seeded algorithms take the seed as an argument, in the
  inputs of their derivation calls, which the public implementation never reads. `publicTable P
  seed`: the public implementation as a seeded answering (`SeededHashes`,
  `Quantum/HonestTable.lean`), whose values (`Quantum/HonestValues.lean`) are the public
  evaluations of the honest algorithms; `publicTable_keysOutput`, `publicTable_secrets`: its key
  derivation and its secrets are read off the slots; `publicTable_agree`: it agrees with itself
  at every seed (`SeededHashes.Agree`), so its values are functions of the public part.
  **`publicKey_eq_publicTable`, `signature_eq_publicTable`**: on the good set, when the queries
  of key generation and of a signature are good, the honest public key and the honest signature
  of a message are the public table's at any seed: functions of the public part, as the view
  lemma asks.

**What is not here.** The bound on the fraction of tables with a bad query of the honest
algorithms (a call of key generation or of a signature whose rounds read `rateKey` at a hidden
position), and the charge of the `capacityKeyOut` and `rateKey` cells of the seed derivations.

**Status.** This file states no security bound: it is an implementation of the two oracles and
its agreement with the honest table's on a good set. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

universe u v

namespace leanSphincs.Quantum

/-! ## The queries of a computation under a deterministic implementation -/

section queries

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

/-- **The queries of a computation** under a deterministic implementation, in the order made:
every query is answered by `impl` and the next query is read off the continuation. -/
def queries (impl : QueryImpl spec Id) {α : Type v} : OracleComp spec α → List ι
  | .pure _ => []
  | .liftBind t continuation => t :: queries impl (continuation (impl t).run)

variable (impl : QueryImpl spec Id)

theorem queries_pure {α : Type v} (value : α) :
    queries impl (pure value : OracleComp spec α) = [] :=
  rfl

theorem queries_query_bind {α : Type v} (t : ι) (continuation : spec.Range t → OracleComp spec α) :
    queries impl (liftM (spec.query t) >>= continuation) =
      t :: queries impl (continuation (impl t).run) :=
  rfl

theorem queries_bind {α β : Type v} (computation : OracleComp spec α)
    (continuation : α → OracleComp spec β) :
    queries impl (computation >>= continuation) =
      queries impl computation ++
        queries impl (continuation (simulateQ impl computation).run) := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind t next ih =>
    rw [bind_assoc, queries_query_bind, queries_query_bind, List.cons_append, ih,
      simulateQ_bind, simulateQ_spec_query]
    rfl

theorem queries_map {α β : Type v} (function : α → β) (computation : OracleComp spec α) :
    queries impl (function <$> computation) = queries impl computation := by
  rw [map_eq_bind_pure_comp, queries_bind]
  exact List.append_nil _

theorem queries_ite {α : Type v} (condition : Prop) [Decidable condition]
    (computation computation' : OracleComp spec α) :
    queries impl (if condition then computation else computation') =
      if condition then queries impl computation else queries impl computation' := by
  split_ifs <;> rfl

theorem queries_dite {α : Type v} (condition : Prop) [Decidable condition]
    (computation : condition → OracleComp spec α)
    (computation' : ¬ condition → OracleComp spec α) :
    queries impl (if h : condition then computation h else computation' h) =
      if h : condition then queries impl (computation h) else queries impl (computation' h) := by
  split_ifs <;> rfl

/-- **Two implementations that agree on the queries made give the same result.** -/
theorem simulateQ_eq_of_forall_mem_queries {α : Type v} (impl' : QueryImpl spec Id)
    (computation : OracleComp spec α)
    (h : ∀ t ∈ queries impl computation, impl' t = impl t) :
    simulateQ impl' computation = simulateQ impl computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind t next ih =>
    rw [queries_query_bind] at h
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
      h t (List.mem_cons_self ..)]
    exact congrArg (fun computation ↦ (impl t).run >>= fun _ ↦ computation)
      (ih _ fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht'))

end queries

/-! ## The seed derivations by their inputs -/

variable [Params]

/-- **The derivation an addressed input names**, at the key's parameter: the key derivation
(type `KEYS = 9`) must carry `keyTag` in place of `P`, every other derivation `parameter`. -/
def derivationOfFields (parameter inputParameter : PublicParameter) (fields : TweakFields) :
    Option KeygenDomain :=
  if fields.type.toNat = 9 then if inputParameter = keyTag then some .keys else none
  else if inputParameter = parameter then keygenDomainOfFields fields else none

theorem derivationOfFields_keygenDomainFields (parameter : PublicParameter)
    (domain : KeygenDomain) (hdomain : domain ≠ .keys) :
    derivationOfFields parameter parameter (keygenDomainFields domain) = some domain := by
  rw [derivationOfFields, ite_eq_right (type_keygenDomainFields_ne domain hdomain), ite_eq_left rfl,
    keygenDomainOfFields_keygenDomainFields]

theorem derivationOfFields_keys (parameter : PublicParameter) :
    derivationOfFields parameter keyTag (keygenDomainFields .keys) = some .keys := by
  rw [derivationOfFields, keygenDomainFields,
    ite_eq_left (toNat_type_globalFields 9 (by decide) 0 0), ite_eq_left rfl]

/-- **The derivation an input names**: an input of the length of a derivation input,
`P ‖ ADRS ‖ S`, read by its parameter (the first `hashBytes` bytes) and its address (the `22`
bytes after). The seed bytes are not read. -/
def derivationOf (parameter : PublicParameter) (input : HashInput) : Option KeygenDomain :=
  if input.length = hashBytes + 54 then
    derivationOfFields parameter (parameterOfBytes (input.take hashBytes))
      (fieldsOfBytes (input.drop hashBytes))
  else none

theorem derivationOf_of_length_ne (parameter : PublicParameter) {input : HashInput}
    (hlength : input.length ≠ hashBytes + 54) : derivationOf parameter input = none := by
  rw [derivationOf, ite_eq_right hlength]

theorem derivationOf_keygenHashInput (parameter inputParameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    derivationOf parameter (keygenHashInput inputParameter domain seed) =
      derivationOfFields parameter inputParameter (keygenDomainFields domain) := by
  rw [derivationOf, ite_eq_left (length_keygenHashInput ..), keygenHashInput, List.append_assoc,
    List.take_left' (length_bytesLE_parameter inputParameter),
    List.drop_left' (length_bytesLE_parameter inputParameter), parameterOfBytes_bytesLE,
    fieldsOfBytes_fieldBytes]

/-- **The honest derivation inputs name their derivations**, whatever the seed. -/
theorem derivationOf_honest (L : HonestTable) (domain : KeygenDomain) (seed : MasterSeed) :
    derivationOf L.parameter (keygenHashInput (L.keygenParameter domain) domain seed) =
      some domain := by
  rw [derivationOf_keygenHashInput]
  cases domain with
  | keys => exact derivationOfFields_keys _
  | _ => exact derivationOfFields_keygenDomainFields _ _ nofun

/-! ## The public implementation of the two hashes -/

/-- The sponge view of a public part: its keys and inner permutation. -/
def publicView (P : PublicTable) : Equiv.Perm SpongeState := spongePerm P.1 P.2.1

/-- **The slots of a derivation**, one rate per squeeze round: the key slot at round `0` and
zero beyond for the key derivation, its own slots otherwise. -/
def publicSlots (P : PublicTable) (domain : KeygenDomain) : Fin derivationBlocks → RateBits :=
  if h : domain = .keys then fun k ↦ if k.val = 0 then P.2.2.1 else 0
  else if hreach : Reachable domain then fun k ↦ P.2.2.2 k ⟨domain, h, hreach⟩
  else fun _ ↦ 0

theorem publicSlots_keys (P : PublicTable) (k : Fin derivationBlocks) :
    publicSlots P .keys k = if k.val = 0 then P.2.2.1 else 0 := by
  rw [publicSlots, dite_eq_left rfl]

theorem publicSlots_of_ne (P : PublicTable) {domain : KeygenDomain} (hdomain : domain ≠ .keys)
    (hreach : Reachable domain) (k : Fin derivationBlocks) :
    publicSlots P domain k = P.2.2.2 k ⟨domain, hdomain, hreach⟩ := by
  rw [publicSlots, dite_eq_right hdomain, dite_eq_left hreach]

/-- **The reading of a read's bytes off a sequence of rates**: bit `t < 8 · bytes` is bit
`t % 1088` of the rate of round `t / 1088`. -/
def blocksReading (blocksOf : Fin derivationBlocks → RateBits) (read : ShakeRead) :
    ShakeOutput :=
  (bitsEquiv shakeOutputBits).symm fun t ↦
    if ht : t.val < 8 * read.bytes then
      blocksOf ⟨t.val / rateBits, div_rateBits_lt_derivationBlocks ht⟩
        ⟨t.val % rateBits, Nat.mod_lt _ (by decide)⟩
    else 0

theorem slotsReading_eq_blocksReading (slots : OtherSlots) (domain : OtherDomain)
    (read : ShakeRead) :
    slotsReading slots domain read = blocksReading (fun k ↦ slots k domain) read :=
  rfl

/-- A read within one block reads the rate of round `0`. -/
theorem blocksReading_of_le (blocksOf : Fin derivationBlocks → RateBits) (read : ShakeRead)
    (hbytes : 8 * read.bytes ≤ rateBits) :
    blocksReading blocksOf read =
      rateReading read.bytes hbytes (blocksOf ⟨0, derivationBlocks_pos⟩) := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [blocksReading, getLsbD_bitsEquiv_symm _ _ t ht, getLsbD_rateReading _ _ _ _ ht]
  by_cases hlt : t < 8 * read.bytes
  · have hrate : rateBits = 1088 := rfl
    have hdiv : t / rateBits = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : t % rateBits = t := Nat.mod_eq_of_lt (by omega)
    simp only [hlt, dite_true, exists_true_left]
    rw [show (⟨t / rateBits, div_rateBits_lt_derivationBlocks hlt⟩ : Fin derivationBlocks) =
        ⟨0, derivationBlocks_pos⟩ from Fin.ext hdiv,
      show (⟨t % rateBits, Nat.mod_lt _ (by decide)⟩ : Fin rateBits) = ⟨t, by omega⟩ from
        Fin.ext hmod]
  · simp [hlt]

/-- The parameter of a public part: `P`, read off the key slot. -/
def publicParameter (P : PublicTable) : PublicParameter := slotParameter P.2.2.1

/-- **The public implementation** of the classical model's two oracles. A SHAKE256 input that
names a derivation (at the public parameter) is answered by the derivation's slots, whatever its
seed bytes; a Keccak-256 input that names one by the slot of round `0`; every other input by the
sponge over the public view, with its padding and read. -/
def publicHashes (P : PublicTable) : QueryImpl SchemeHashSpec Id
  | .inl input =>
    pure ((derivationOf (publicParameter P) input).elim
      (rateOutput hashOutputBits (by decide) (spongeOutput (publicView P) (blocks padFirst input)))
      fun domain ↦ rateOutput hashOutputBits (by decide)
        (publicSlots P domain ⟨0, derivationBlocks_pos⟩))
  | .inr (input, read) =>
    pure ((derivationOf (publicParameter P) input).elim
      (squeezeReading (publicView P) (blocks shakePadFirst input) read.bytes)
      fun domain ↦ blocksReading (publicSlots P domain) read)

/-- **The public evaluation** of a computation over the two hashes: every query is answered by
`publicHashes`. -/
def publicRun (P : PublicTable) {α : Type} (computation : OracleComp SchemeHashSpec α) : α :=
  (simulateQ (publicHashes P) computation).run

/-- The derivation an honest-shaped input names at the public parameter. -/
theorem derivationOf_publicParameter (P : PublicTable) (domain : KeygenDomain)
    (seed : MasterSeed) :
    derivationOf (publicParameter P)
        (keygenHashInput (if domain = .keys then keyTag else publicParameter P) domain seed) =
      some domain := by
  rw [derivationOf_keygenHashInput]
  by_cases hdomain : domain = .keys
  · subst hdomain
    rw [ite_eq_left rfl, derivationOfFields_keys]
  · rw [ite_eq_right hdomain, derivationOfFields_keygenDomainFields _ _ hdomain]

/-- **A SHAKE256 derivation input at the public parameter is answered by its slots**, whatever
its seed bytes: the public answers do not depend on the seed. -/
theorem publicHashes_keygenHashInput (P : PublicTable) (domain : KeygenDomain)
    (seed : MasterSeed) (read : ShakeRead) :
    publicHashes P (.inr
        (keygenHashInput (if domain = .keys then keyTag else publicParameter P) domain seed,
          read)) =
      pure (blocksReading (publicSlots P domain) read) := by
  rw [publicHashes, derivationOf_publicParameter, Option.elim_some]

theorem publicHashes_inr_of_derivationOf_eq_none (P : PublicTable) {input : HashInput}
    (h : derivationOf (publicParameter P) input = none) (read : ShakeRead) :
    publicHashes P (.inr (input, read)) =
      pure (squeezeReading (publicView P) (blocks shakePadFirst input) read.bytes) := by
  rw [publicHashes, h, Option.elim_none]

theorem publicHashes_inl_of_derivationOf_eq_none (P : PublicTable) {input : HashInput}
    (h : derivationOf (publicParameter P) input = none) :
    publicHashes P (.inl input) =
      pure (rateOutput hashOutputBits (by decide)
        (spongeOutput (publicView P) (blocks padFirst input))) := by
  rw [publicHashes, h, Option.elim_none]

/-! ## The good queries and the transfer -/

/-- A capacity that is no hidden position of the table: the key derivation does not read
`rateKey` there (its one squeeze round), nor does any other derivation at any squeeze round.
These are the positions the seed stage moves; the later squeeze rounds of the key derivation
(which the key derivation never reads, its output being one block) are not among them. -/
def NotHidden (θ : SlottedTable) (capacity : CapacityBits) : Prop :=
  hiddenPosition θ .keys 0 ≠ capacity ∧
    ∀ (domain : OtherDomain) (k : Fin derivationBlocks),
      hiddenPosition θ domain.1 k.val ≠ capacity

/-- A capacity that is hidden is the hidden position of some derivation and round. -/
theorem exists_of_not_notHidden {θ : SlottedTable} {capacity : CapacityBits}
    (h : ¬ NotHidden θ capacity) :
    ∃ (domain : HiddenDomain) (k : Fin derivationBlocks),
      hiddenPosition θ domain.1 k.val = capacity := by
  rw [NotHidden, not_and_or] at h
  rcases h with h | h
  · exact ⟨⟨.keys, reachable_keys⟩, ⟨0, derivationBlocks_pos⟩, not_not.1 h⟩
  · push Not at h
    obtain ⟨domain, k, hk⟩ := h
    exact ⟨domain.toHidden, k, hk⟩

/-- A capacity that is no hidden position of any derivation and round is not hidden. -/
theorem notHidden_of_forall {θ : SlottedTable} {capacity : CapacityBits}
    (h : ∀ (domain : HiddenDomain) (k : Fin derivationBlocks),
      hiddenPosition θ domain.1 k.val ≠ capacity) : NotHidden θ capacity :=
  ⟨h ⟨.keys, reachable_keys⟩ ⟨0, derivationBlocks_pos⟩, fun domain k ↦ h domain.toHidden k⟩

/-- **A good query** of a table with slots. A SHAKE256 input that names a derivation (at the
table's parameter) is the honest derivation input at the table's seed, read to the key
derivation's bytes when it names the key derivation, so that its value is read off the slots.
Every other call reads `rateKey` at no hidden position: a Keccak-256 call names no derivation
and its rounds avoid the hidden positions, a SHAKE256 call's absorbing and squeeze rounds avoid
them. -/
def GoodQuery (θ : SlottedTable) : SchemeHashSpec.Domain → Prop
  | .inl input =>
    derivationOf (decomposedTable θ.1).parameter input = none ∧
      ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0 (blocks padFirst input), NotHidden θ capacity
  | .inr (input, read) =>
    match derivationOf (decomposedTable θ.1).parameter input with
    | some domain =>
      Reachable domain ∧
        input = keygenHashInput ((decomposedTable θ.1).keygenParameter domain) domain θ.1.2.2 ∧
        (domain = .keys → read = .keys)
    | none =>
      ∀ k < read.blocks, ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0
        (blocks shakePadFirst input ++ List.replicate k 0), NotHidden θ capacity

/-- **The honest derivation calls are good.** -/
theorem goodQuery_derivation (θ : SlottedTable) (domain : KeygenDomain) (hreach : Reachable domain)
    (read : ShakeRead) (hread : domain = .keys → read = .keys) :
    GoodQuery θ (.inr
      (keygenHashInput ((decomposedTable θ.1).keygenParameter domain) domain θ.1.2.2, read)) := by
  simp only [GoodQuery, derivationOf_honest]
  exact ⟨hreach, trivial, hread⟩

/-- **A SHAKE256 call of another length is good when its rounds avoid the hidden positions.** -/
theorem goodQuery_inr_of_length_ne (θ : SlottedTable) {input : HashInput} (read : ShakeRead)
    (hlength : input.length ≠ hashBytes + 54)
    (h : ∀ k < read.blocks, ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0
      (blocks shakePadFirst input ++ List.replicate k 0), NotHidden θ capacity) :
    GoodQuery θ (.inr (input, read)) := by
  simp only [GoodQuery, derivationOf_of_length_ne _ hlength]
  exact h

/-- **A Keccak-256 call of another length is good when its rounds avoid the hidden
positions.** Every honest Keccak-256 call has another length. -/
theorem goodQuery_inl_of_length_ne (θ : SlottedTable) {input : HashInput}
    (hlength : input.length ≠ hashBytes + 54)
    (h : ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0 (blocks padFirst input),
      NotHidden θ capacity) :
    GoodQuery θ (.inl input) :=
  ⟨derivationOf_of_length_ne _ hlength, h⟩

section transfer

variable {θ : SlottedTable} (hgood : GoodSeedStage θ)
include hgood

/-- On the good set, the public parameter is the table's. -/
theorem publicParameter_seedReparam :
    publicParameter (seedReparam θ).1 = (decomposedTable θ.1).parameter := by
  rw [publicParameter, seedReparam_fst, slotParameter, ← keysOutput_eq_keySlot]
  rfl

/-- On the good set, the key slot of the public part holds the key derivation's output
block. -/
theorem publicSlots_keys_seedReparam :
    publicSlots (seedReparam θ).1 .keys ⟨0, derivationBlocks_pos⟩ = honestOutput θ .keys 0 := by
  rw [publicSlots_keys, ite_eq_left rfl, seedReparam_fst, seedStage_keySlot]

/-- On the good set, every slot of another derivation holds its output block. -/
theorem publicSlots_seedReparam {domain : KeygenDomain} (hdomain : domain ≠ .keys)
    (hreach : Reachable domain) (k : Fin derivationBlocks) :
    publicSlots (seedReparam θ).1 domain k = honestOutput θ domain k.val := by
  rw [publicSlots_of_ne _ hdomain hreach, seedReparam_fst,
    seedStage_otherSlot hgood ⟨domain, hdomain, hreach⟩]

theorem publicView_seedReparam :
    publicView (seedReparam θ).1 =
      (decomposedTable ((seedStage θ).1.1, θ.1.2.1, θ.1.2.2)).view := by
  rw [publicView, seedReparam_fst, decomposedTable_view, seedStage_inner]

/-- **The public implementation agrees with the table's hashes on good queries.** -/
theorem publicHashes_eq_hashes (t : SchemeHashSpec.Domain) (ht : GoodQuery θ t) :
    publicHashes (seedReparam θ).1 t = (decomposedTable θ.1).hashes t := by
  cases t with
  | inl input =>
    obtain ⟨hnone, hrounds⟩ := ht
    rw [publicHashes_inl_of_derivationOf_eq_none _ (by rwa [publicParameter_seedReparam hgood]),
      publicView_seedReparam hgood, ← HonestTable.keccakValue_eq,
      keccakValue_seedStage_eq hgood input hrounds]
    rfl
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    unfold GoodQuery at ht
    cases h : derivationOf (decomposedTable θ.1).parameter input with
    | none =>
      simp only [h] at ht
      rw [publicHashes_inr_of_derivationOf_eq_none _ (by rwa [publicParameter_seedReparam hgood]),
        publicView_seedReparam hgood, ← HonestTable.shakeValue_eq,
        shakeValue_seedStage_eq hgood input read ht]
      rfl
    | some domain =>
      simp only [h] at ht
      obtain ⟨hreach, hinput, hread⟩ := ht
      have hanswer := publicHashes_keygenHashInput (seedReparam θ).1 domain θ.1.2.2 read
      rw [publicParameter_seedReparam hgood] at hanswer
      have hparameter : (if domain = .keys then keyTag else (decomposedTable θ.1).parameter) =
          (decomposedTable θ.1).keygenParameter domain := by
        cases domain <;> rfl
      rw [hparameter, ← hinput] at hanswer
      rw [hanswer]
      change _ = pure ((decomposedTable θ.1).shakeValue input read)
      congr 1
      by_cases hdomain : domain = .keys
      · subst hdomain
        rw [hread rfl, blocksReading_of_le _ _ HonestTable.keysBytes_le,
          publicSlots_keys_seedReparam hgood, ← seedStage_keySlot, ← keysOutput_eq_keySlot,
          hinput]
        rfl
      · rw [hinput, HonestTable.keygenParameter_of_ne _ hdomain]
        change _ = (decomposedTable θ.1).secrets read domain
        rw [secrets_eq_slots hgood ⟨domain, hdomain, hreach⟩ read, slotsReading_eq_blocksReading]
        congr 1
        funext k
        rw [publicSlots_seedReparam hgood hdomain hreach, seedStage_otherSlot hgood]

/-- **The transfer theorem.** On the good set, a computation all of whose queries against the
table are good evaluates publicly to the table's value. -/
theorem publicRun_eq_run {α : Type} (computation : OracleComp SchemeHashSpec α)
    (hqueries : ∀ t ∈ queries (decomposedTable θ.1).hashes computation, GoodQuery θ t) :
    publicRun (seedReparam θ).1 computation = (decomposedTable θ.1).run computation :=
  congrArg Id.run (simulateQ_eq_of_forall_mem_queries _ _ computation fun t ht ↦
    publicHashes_eq_hashes hgood t (hqueries t ht))

/-- **Key generation evaluates publicly** to the table's keys when its queries are good. -/
theorem publicRun_keygenFromSeed
    (hqueries : ∀ t ∈ queries (decomposedTable θ.1).hashes
      (Seeded.keygenFromSeed θ.1.2.2 : OracleComp SchemeHashSpec _), GoodQuery θ t) :
    publicRun (seedReparam θ).1 (Seeded.keygenFromSeed θ.1.2.2 : OracleComp SchemeHashSpec _) =
      ((decomposedTable θ.1).publicKey, (decomposedTable θ.1).secretKey) := by
  rw [publicRun_eq_run hgood _ hqueries]
  exact (decomposedTable θ.1).run_keygenFromSeed

/-- **Signing evaluates publicly** to the table's signature when its queries are good. -/
theorem publicRun_sign (message : Message)
    (hqueries : ∀ t ∈ queries (decomposedTable θ.1).hashes
      (Seeded.sign (decomposedTable θ.1).secretKey message : OracleComp SchemeHashSpec _),
      GoodQuery θ t) :
    publicRun (seedReparam θ).1
        (Seeded.sign (decomposedTable θ.1).secretKey message : OracleComp SchemeHashSpec _) =
      (decomposedTable θ.1).signature message := by
  rw [publicRun_eq_run hgood _ hqueries]
  exact (decomposedTable θ.1).run_sign message

end transfer

/-! ## The public evaluation as a seeded answering -/

/-- **The public table**: the public implementation as a seeded answering of the two hashes, at
a seed it never reads. Its values (`Quantum/HonestValues.lean`) are the public evaluations of
the honest algorithms. -/
def publicTable (P : PublicTable) (seed : MasterSeed) : SeededHashes := ⟨publicHashes P, seed⟩

theorem publicTable_run (P : PublicTable) (seed : MasterSeed) {α : Type}
    (computation : OracleComp SchemeHashSpec α) :
    (publicTable P seed).run computation = publicRun P computation :=
  rfl

/-- The key derivation of the public table is read off the key slot. -/
theorem publicTable_keysOutput (P : PublicTable) (seed : MasterSeed) :
    (publicTable P seed).keysOutput =
      rateReading (ShakeRead.bytes .keys) HonestTable.keysBytes_le P.2.2.1 := by
  have h := publicHashes_keygenHashInput P .keys seed .keys
  rw [ite_eq_left rfl] at h
  change (publicHashes P (.inr (keygenHashInput keyTag .keys seed, .keys))).run = _
  rw [h, Id.run_pure, blocksReading_of_le _ _ HonestTable.keysBytes_le, publicSlots_keys,
    ite_eq_left rfl]

/-- The parameter of the public table is the public parameter. -/
theorem publicTable_parameter (P : PublicTable) (seed : MasterSeed) :
    (publicTable P seed).parameter = publicParameter P := by
  rw [SeededHashes.parameter, publicTable_keysOutput]
  rfl

/-- A SHAKE256 derivation of the public table is read off its slots. -/
theorem publicTable_secrets (P : PublicTable) (seed : MasterSeed) (read : ShakeRead)
    {domain : KeygenDomain} (hdomain : domain ≠ .keys) :
    (publicTable P seed).secrets read domain = blocksReading (publicSlots P domain) read := by
  have h := publicHashes_keygenHashInput P domain seed read
  rw [ite_eq_right hdomain] at h
  rw [SeededHashes.secrets, publicTable_parameter]
  change (publicHashes P (.inr (keygenHashInput (publicParameter P) domain seed, read))).run = _
  rw [h, Id.run_pure]

/-- **The public table agrees with itself at every seed**: its values are functions of the public
part. -/
theorem publicTable_agree (P : PublicTable) (seed seed' : MasterSeed) :
    (publicTable P seed).Agree (publicTable P seed') where
  hashes := rfl
  keysOutput := by rw [publicTable_keysOutput, publicTable_keysOutput]
  secrets read _ hdomain := by
    rw [publicTable_secrets P seed read hdomain, publicTable_secrets P seed' read hdomain]

section values

variable {θ : SlottedTable} (hgood : GoodSeedStage θ)
  (hkeygen : ∀ t ∈ queries (decomposedTable θ.1).hashes
    (Seeded.keygenFromSeed θ.1.2.2 : OracleComp SchemeHashSpec _), GoodQuery θ t)
include hgood hkeygen

/-- The honest keys are the public table's at the table's seed. -/
theorem keys_eq_publicTable :
    ((publicTable (seedReparam θ).1 θ.1.2.2).publicKey,
        (publicTable (seedReparam θ).1 θ.1.2.2).secretKey) =
      ((decomposedTable θ.1).publicKey, (decomposedTable θ.1).secretKey) :=
  (publicTable (seedReparam θ).1 θ.1.2.2).run_keygenFromSeed.symm.trans
    (publicRun_keygenFromSeed hgood hkeygen)

/-- **The honest public key is a function of the public part**: on the good set, when key
generation's queries are good, it is the public table's at any seed. -/
theorem publicKey_eq_publicTable (seed : MasterSeed) :
    (decomposedTable θ.1).publicKey = (publicTable (seedReparam θ).1 seed).publicKey :=
  ((Prod.mk.inj (keys_eq_publicTable hgood hkeygen)).1.symm).trans
    ((publicTable_agree _ _ _).publicKey)

/-- The honest secret key is the public table's at the table's seed. -/
theorem secretKey_eq_publicTable :
    (decomposedTable θ.1).secretKey = (publicTable (seedReparam θ).1 θ.1.2.2).secretKey :=
  (Prod.mk.inj (keys_eq_publicTable hgood hkeygen)).2.symm

/-- **The honest signature of a message is a function of the public part**: on the good set, when
the queries of key generation and of the signature are good, it is the public table's at any
seed. -/
theorem signature_eq_publicTable (message : Message)
    (hsign : ∀ t ∈ queries (decomposedTable θ.1).hashes
      (Seeded.sign (decomposedTable θ.1).secretKey message : OracleComp SchemeHashSpec _),
      GoodQuery θ t) (seed : MasterSeed) :
    (decomposedTable θ.1).signature message =
      (publicTable (seedReparam θ).1 seed).signature message := by
  have hrun : (publicTable (seedReparam θ).1 θ.1.2.2).run
      (Seeded.sign (publicTable (seedReparam θ).1 θ.1.2.2).secretKey message :
        OracleComp SchemeHashSpec _) = (decomposedTable θ.1).signature message := by
    rw [← secretKey_eq_publicTable hgood hkeygen]
    exact publicRun_sign hgood message hsign
  rw [(publicTable _ _).run_sign] at hrun
  rw [← hrun]
  exact (publicTable_agree _ _ _).signature message

end values

end leanSphincs.Quantum

end
