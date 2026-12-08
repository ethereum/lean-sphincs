module

public import leanSphincs.Quantum.SeedStage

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
  the seed derivation an address names, the key derivation (type `12`, parameter `keyTag`) or a
  derivation at `parameter` (`keygenDomainOfFields`); `derivationOf parameter input`: the
  derivation an input of the derivations' length (`hashBytes + 64` bytes) names, by its first 50
  bytes, the seed bytes unread; `derivationOf_honest`: the honest derivation inputs name their
  derivations, whatever the seed.
* **The public implementation.** `publicView P`, the sponge over the staged keys;
  `publicSlot P domain`, the slot of a derivation; `publicParameter P`, the parameter read off
  the key slot; `publicAnswer P first bits hbits input`: an input that names a derivation is
  answered by its slot, every other input by the sponge over the public view, with the padding
  byte `first`, read to `bits` bits; `publicHashes P`, the two oracles so answered;
  `publicRun P computation`, the public evaluation. `publicAnswer_keygenHashInput`: a derivation
  input is answered by its slot whatever its seed bytes and whatever the padding, so the
  implementation never reads the seed.
* **The good calls and the transfer.** `GoodCall θ first input`: an input that names a
  derivation is the honest derivation input at the table's seed with the derivation's padding
  (so its honest value is the slot), and every other call reads `rateKey` at no hidden position
  (`goodCall_derivation`, `goodCall_of_length_ne`); `GoodQuery θ`, the same for the two oracles.
  On the good set: `publicParameter_seedReparam` and `publicSlot_seedReparam`, the public
  parameter and the slots are the table's parameter and derivation outputs (the transfer facts
  of `Quantum/SeedStage.lean`); `publicAnswer_eq`, `publicHashes_eq_hashes`: the public answer
  to a good call is the table's (`spongeOutput_eq_of_rateKey_eq` off the derivations,
  `spongeOutput_spongePerm_singleton` at them); **`publicRun_eq_run`**: a computation all of
  whose queries against the table are good evaluates publicly to the table's value;
  `publicRun_keygenFromSeed`, `publicRun_sign`: the keys and the signature of a message, when
  the algorithms' queries are good.
* **The public table and the seed.** The seeded algorithms take the seed as an argument, in the
  inputs of their derivation calls, which the public implementation never reads. `publicTable P
  seed`: the public implementation as a seeded answering (`SeededHashes`,
  `Quantum/HonestTable.lean`), whose values (`Quantum/HonestValues.lean`) are the public
  evaluations of the honest algorithms; `publicTable_keysOutput`, `publicTable_secrets`,
  `publicTable_derived`: its key derivation, secrets and surrogates are the slots;
  `publicTable_agree`: it agrees with itself at every seed (`SeededHashes.Agree`), so its values
  are functions of the public part. **`publicKey_eq_publicTable`, `signature_eq_publicTable`**:
  on the good set, when the queries of key generation and of a signature are good, the honest
  public key and the honest signature of a message are the public table's at any seed: functions
  of the public part, as the view lemma asks.

**What is not here.** The bound on the fraction of tables with a bad query of the honest
algorithms (a call of the kept part or of a signature whose rounds read `rateKey` at a hidden
position), and the charge of the `capacityKeyOut` and `rateKey` cells of the seed derivations.

**Status.** This file states no security bound: it is an implementation of the two oracles and
its agreement with the honest table's on a good set. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open OracleComp OracleSpec
open LeanVM.Protocol.KeccakHash (rate padFirst shakePadFirst padBlock)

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
(type `12`) must carry `keyTag` in place of `P`, every other derivation `parameter`. -/
def derivationOfFields (parameter inputParameter : PublicParameter) (fields : TweakFields) :
    Option KeygenDomain :=
  if fields.type.toNat = 12 then if inputParameter = keyTag then some .keys else none
  else if inputParameter = parameter then keygenDomainOfFields fields else none

theorem derivationOfFields_keygenDomainFields (parameter : PublicParameter)
    (domain : KeygenDomain) (hdomain : domain ≠ .keys) :
    derivationOfFields parameter parameter (keygenDomainFields domain) = some domain := by
  rw [derivationOfFields, ite_eq_right (type_keygenDomainFields_ne domain hdomain), ite_eq_left rfl,
    keygenDomainOfFields_keygenDomainFields]

theorem derivationOfFields_keys (parameter : PublicParameter) :
    derivationOfFields parameter keyTag (keygenDomainFields .keys) = some .keys := by
  rw [derivationOfFields, keygenDomainFields,
    ite_eq_left (toNat_type_globalFields 12 (by decide) 0 0), ite_eq_left rfl]

/-- **The derivation an input names**: an input of the length of a derivation input,
`P || ADRS || S`, read by its parameter (bytes `0` to `17`) and its address (bytes `18` to
`49`). The seed bytes are not read. -/
def derivationOf (parameter : PublicParameter) (input : HashInput) : Option KeygenDomain :=
  if input.length = hashBytes + 64 then
    derivationOfFields parameter (parameterOfBytes (input.take hashBytes))
      (fieldsOfBytes (input.drop hashBytes))
  else none

theorem derivationOf_of_length_ne (parameter : PublicParameter) {input : HashInput}
    (hlength : input.length ≠ hashBytes + 64) : derivationOf parameter input = none := by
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

/-- The slot of a derivation: the key slot for the key derivation, its own slot otherwise. -/
def publicSlot (P : PublicTable) : KeygenDomain → RateBits
  | .keys => P.2.2.1
  | .ots lay tree leaf group => P.2.2.2 ⟨.ots lay tree leaf group, nofun⟩
  | .fors index κ group => P.2.2.2 ⟨.fors index κ group, nofun⟩
  | .surrogate level => P.2.2.2 ⟨.surrogate level, nofun⟩

theorem publicSlot_keys (P : PublicTable) : publicSlot P .keys = P.2.2.1 :=
  rfl

theorem publicSlot_of_ne (P : PublicTable) {domain : KeygenDomain} (hdomain : domain ≠ .keys) :
    publicSlot P domain = P.2.2.2 ⟨domain, hdomain⟩ := by
  cases domain with
  | keys => exact absurd rfl hdomain
  | _ => rfl

/-- The parameter of a public part: `P`, read off the key slot. -/
def publicParameter (P : PublicTable) : PublicParameter := slotParameter P.2.2.1

/-- **The public answer to a hash call** with the padding byte `first`, read to `bits` bits: an
input that names a derivation is answered by the derivation's slot, whatever its seed bytes and
whatever the padding; every other input by the sponge over the public view. -/
def publicAnswer (P : PublicTable) (first : UInt8) (bits : ℕ) (hbits : bits ≤ rateBits)
    (input : HashInput) : BitVec bits :=
  (derivationOf (publicParameter P) input).elim
    (rateOutput bits hbits (spongeOutput (publicView P) (blocks first input)))
    fun domain ↦ rateOutput bits hbits (publicSlot P domain)

/-- **The public implementation** of the classical model's two oracles: Keccak-256 with the
padding `padFirst` read to `256` bits, SHAKE256 with `shakePadFirst` read to
`shakeOutputBits`. -/
def publicHashes (P : PublicTable) : QueryImpl HashesSpec Id
  | .inl input => pure (publicAnswer P padFirst hashOutputBits (by decide) input)
  | .inr input =>
    pure (publicAnswer P shakePadFirst shakeOutputBits shakeOutputBits_le_rateBits input)

/-- **The public evaluation** of a computation over the two hashes: every query is answered by
`publicHashes`. -/
def publicRun (P : PublicTable) {α : Type} (computation : OracleComp HashesSpec α) : α :=
  (simulateQ (publicHashes P) computation).run

/-- **A derivation input at the public parameter is answered by its slot**, whatever its seed
bytes and whatever the padding: the public answers do not depend on the seed. -/
theorem publicAnswer_keygenHashInput (P : PublicTable) (domain : KeygenDomain) (first : UInt8)
    (bits : ℕ) (hbits : bits ≤ rateBits) (seed : MasterSeed) :
    publicAnswer P first bits hbits
        (keygenHashInput (if domain = .keys then keyTag else publicParameter P) domain seed) =
      rateOutput bits hbits (publicSlot P domain) := by
  have h : derivationOf (publicParameter P)
      (keygenHashInput (if domain = .keys then keyTag else publicParameter P) domain seed) =
      some domain := by
    rw [derivationOf_keygenHashInput]
    by_cases hdomain : domain = .keys
    · subst hdomain
      rw [ite_eq_left rfl, derivationOfFields_keys]
    · rw [ite_eq_right hdomain, derivationOfFields_keygenDomainFields _ _ hdomain]
  rw [publicAnswer, h, Option.elim_some]

/-- The public answer to an input that names no derivation is the sponge over the public
view. -/
theorem publicAnswer_of_derivationOf_eq_none (P : PublicTable) (first : UInt8) (bits : ℕ)
    (hbits : bits ≤ rateBits) {input : HashInput}
    (h : derivationOf (publicParameter P) input = none) :
    publicAnswer P first bits hbits input =
      rateOutput bits hbits (spongeOutput (publicView P) (blocks first input)) := by
  rw [publicAnswer, h, Option.elim_none]

/-! ## The good calls and the transfer -/

/-- **A good call** of a table with slots, by the padding byte `first` and the input: an input
that names a derivation (at the table's parameter) is the honest derivation input at the table's
seed, hashed with the derivation's padding, so that its value is the slot; every other call
reads `rateKey` at no hidden position. -/
def GoodCall (θ : SlottedTable) (first : UInt8) (input : HashInput) : Prop :=
  match derivationOf (decomposedTable θ.1).parameter input with
  | some domain =>
    input = keygenHashInput ((decomposedTable θ.1).keygenParameter domain) domain θ.1.2.2 ∧
      slotPadding (.keygen domain) = first
  | none =>
    ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0 (blocks first input),
      ∀ domain, hiddenPositions θ domain ≠ capacity

/-- **The honest derivation calls are good.** -/
theorem goodCall_derivation (θ : SlottedTable) (domain : KeygenDomain) :
    GoodCall θ (slotPadding (.keygen domain))
      (keygenHashInput ((decomposedTable θ.1).keygenParameter domain) domain θ.1.2.2) := by
  simp only [GoodCall, derivationOf_honest]
  exact ⟨trivial, trivial⟩

/-- **A call of another length is good when its rounds avoid the hidden positions.** Every
honest call but the derivations has another length. -/
theorem goodCall_of_length_ne (θ : SlottedTable) (first : UInt8) {input : HashInput}
    (hlength : input.length ≠ hashBytes + 64)
    (h : ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0 (blocks first input),
      ∀ domain, hiddenPositions θ domain ≠ capacity) :
    GoodCall θ first input := by
  simp only [GoodCall, derivationOf_of_length_ne _ hlength]
  exact h

/-- **A good query** of the two oracles: a good Keccak-256 call, or a good SHAKE256 call. -/
def GoodQuery (θ : SlottedTable) : HashesSpec.Domain → Prop
  | .inl input => GoodCall θ padFirst input
  | .inr input => GoodCall θ shakePadFirst input

section transfer

variable {θ : SlottedTable} (hgood : GoodSeedStage θ)
include hgood

/-- On the good set, the public parameter is the table's. -/
theorem publicParameter_seedReparam :
    publicParameter (seedReparam θ).1 = (decomposedTable θ.1).parameter := by
  rw [publicParameter, seedReparam_fst, slotParameter, ← keysOutput_eq_keySlot hgood]
  rfl

/-- On the good set, every slot of the public part holds its derivation's output: the inner rate
of the derivation's cell plus `rateKey` at its hidden position. -/
theorem publicSlot_seedReparam (domain : KeygenDomain) :
    publicSlot (seedReparam θ).1 domain =
      innerRate θ.1.1 θ.1.2.1 ((decomposedTable θ.1).seedCell domain) +
        θ.1.1.rateKey (hiddenPositions θ domain) := by
  rw [seedReparam_fst]
  by_cases hdomain : domain = .keys
  · subst hdomain
    rw [publicSlot_keys, seedStage_keySlot hgood, HonestTable.seedCell_keys]
    rfl
  · rw [publicSlot_of_ne _ hdomain, seedStage_otherSlot hgood ⟨domain, hdomain⟩]

/-- **The public answer to a good call is the table's.** -/
theorem publicAnswer_eq (first : UInt8) (bits : ℕ) (hbits : bits ≤ rateBits) (input : HashInput)
    (hcall : GoodCall θ first input) :
    publicAnswer (seedReparam θ).1 first bits hbits input =
      rateOutput bits hbits (spongeOutput (decomposedTable θ.1).view (blocks first input)) := by
  unfold GoodCall at hcall
  rw [publicAnswer, publicParameter_seedReparam hgood]
  cases h : derivationOf (decomposedTable θ.1).parameter input with
  | none =>
    simp only [h] at hcall
    rw [Option.elim_none, decomposedTable_view, seedReparam_fst]
    exact congrArg (rateOutput bits hbits) (spongeOutput_eq_of_rateKey_eq
      (seedStage_capacityKeyIn θ) (seedStage_capacityKeyOut θ) θ.1.2.1 _
      fun capacity hcapacity ↦ seedStage_rateKey_of_notMem hgood (hcall capacity hcapacity))
  | some domain =>
    simp only [h] at hcall
    obtain ⟨hinput, hpadding⟩ := hcall
    rw [Option.elim_some, hinput,
      blocks_of_lt _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide), decomposedTable_view,
      spongeOutput_spongePerm_singleton, publicSlot_seedReparam hgood, HonestTable.seedCell,
      ← hpadding, hiddenPositions, HonestTable.seedCell]
    rfl

/-- **The public implementation agrees with the table's hashes on good queries.** -/
theorem publicHashes_eq_hashes (t : HashesSpec.Domain) (ht : GoodQuery θ t) :
    publicHashes (seedReparam θ).1 t = (decomposedTable θ.1).hashes t := by
  cases t with
  | inl input => exact congrArg pure (publicAnswer_eq hgood padFirst _ _ input ht)
  | inr input => exact congrArg pure (publicAnswer_eq hgood shakePadFirst _ _ input ht)

/-- **The transfer theorem.** On the good set, a computation all of whose queries against the
table are good evaluates publicly to the table's value. -/
theorem publicRun_eq_run {α : Type} (computation : OracleComp HashesSpec α)
    (hqueries : ∀ t ∈ queries (decomposedTable θ.1).hashes computation, GoodQuery θ t) :
    publicRun (seedReparam θ).1 computation = (decomposedTable θ.1).run computation :=
  congrArg Id.run (simulateQ_eq_of_forall_mem_queries _ _ computation fun t ht ↦
    publicHashes_eq_hashes hgood t (hqueries t ht))

/-- **Key generation evaluates publicly** to the table's keys when its queries are good. -/
theorem publicRun_keygenFromSeed
    (hqueries : ∀ t ∈ queries (decomposedTable θ.1).hashes
      (Seeded.keygenFromSeed θ.1.2.2 : OracleComp HashesSpec _), GoodQuery θ t) :
    publicRun (seedReparam θ).1 (Seeded.keygenFromSeed θ.1.2.2 : OracleComp HashesSpec _) =
      ((decomposedTable θ.1).publicKey, (decomposedTable θ.1).secretKey) := by
  rw [publicRun_eq_run hgood _ hqueries]
  exact (decomposedTable θ.1).run_keygenFromSeed

/-- **Signing evaluates publicly** to the table's signature when its queries are good. -/
theorem publicRun_sign (message : Message)
    (hqueries : ∀ t ∈ queries (decomposedTable θ.1).hashes
      (Seeded.sign (decomposedTable θ.1).secretKey message : OracleComp HashesSpec _),
      GoodQuery θ t) :
    publicRun (seedReparam θ).1
        (Seeded.sign (decomposedTable θ.1).secretKey message : OracleComp HashesSpec _) =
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
    (computation : OracleComp HashesSpec α) :
    (publicTable P seed).run computation = publicRun P computation :=
  rfl

/-- The key derivation of the public table is the key slot. -/
theorem publicTable_keysOutput (P : PublicTable) (seed : MasterSeed) :
    (publicTable P seed).keysOutput =
      rateOutput shakeOutputBits shakeOutputBits_le_rateBits P.2.2.1 := by
  have h := publicAnswer_keygenHashInput P .keys shakePadFirst shakeOutputBits
    shakeOutputBits_le_rateBits seed
  rw [ite_eq_left rfl] at h
  exact h

/-- The parameter of the public table is the public parameter. -/
theorem publicTable_parameter (P : PublicTable) (seed : MasterSeed) :
    (publicTable P seed).parameter = publicParameter P := by
  rw [SeededHashes.parameter, publicTable_keysOutput]
  rfl

/-- A SHAKE256 derivation of the public table is its slot. -/
theorem publicTable_secrets (P : PublicTable) (seed : MasterSeed) {domain : KeygenDomain}
    (hdomain : domain ≠ .keys) :
    (publicTable P seed).secrets domain =
      rateOutput shakeOutputBits shakeOutputBits_le_rateBits (publicSlot P domain) := by
  have h := publicAnswer_keygenHashInput P domain shakePadFirst shakeOutputBits
    shakeOutputBits_le_rateBits seed
  rw [ite_eq_right hdomain] at h
  rw [SeededHashes.secrets, publicTable_parameter]
  exact h

/-- A Keccak-256 derivation of the public table is its slot. -/
theorem publicTable_derived (P : PublicTable) (seed : MasterSeed) {domain : KeygenDomain}
    (hdomain : domain ≠ .keys) :
    (publicTable P seed).derived domain =
      truncateHash (rateOutput hashOutputBits (by decide) (publicSlot P domain)) := by
  have h := publicAnswer_keygenHashInput P domain padFirst hashOutputBits (by decide) seed
  rw [ite_eq_right hdomain] at h
  rw [SeededHashes.derived, publicTable_parameter]
  exact congrArg truncateHash h

/-- **The public table agrees with itself at every seed**: its values are functions of the public
part. -/
theorem publicTable_agree (P : PublicTable) (seed seed' : MasterSeed) :
    (publicTable P seed).Agree (publicTable P seed') where
  hashes := rfl
  keysOutput := by rw [publicTable_keysOutput, publicTable_keysOutput]
  secrets _ hdomain := by
    rw [publicTable_secrets P seed hdomain, publicTable_secrets P seed' hdomain]
  derived _ hdomain := by
    rw [publicTable_derived P seed hdomain, publicTable_derived P seed' hdomain]

section values

variable {θ : SlottedTable} (hgood : GoodSeedStage θ)
  (hkeygen : ∀ t ∈ queries (decomposedTable θ.1).hashes
    (Seeded.keygenFromSeed θ.1.2.2 : OracleComp HashesSpec _), GoodQuery θ t)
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
      (Seeded.sign (decomposedTable θ.1).secretKey message : OracleComp HashesSpec _),
      GoodQuery θ t) (seed : MasterSeed) :
    (decomposedTable θ.1).signature message =
      (publicTable (seedReparam θ).1 seed).signature message := by
  have hrun : (publicTable (seedReparam θ).1 θ.1.2.2).run
      (Seeded.sign (publicTable (seedReparam θ).1 θ.1.2.2).secretKey message :
        OracleComp HashesSpec _) = (decomposedTable θ.1).signature message := by
    rw [← secretKey_eq_publicTable hgood hkeygen]
    exact publicRun_sign hgood message hsign
  rw [(publicTable _ _).run_sign] at hrun
  rw [← hrun]
  exact (publicTable_agree _ _ _).signature message

end values

end leanSphincs.Quantum

end
