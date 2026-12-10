module

public import Quantum.CapacityExchange

@[expose] public section

/-!
# The lazy challenger with digest slots

Slice S6 of `quantum-security/qrpm-design.md` (§3.4, §3.8), part 1: the lazy challenger of
`Quantum/LazyRandomizers.lean` extended by the digest slots of `Quantum/DigestExchange.lean`.
The randomizer-lazy implementation answers the randomizer input of a message by the message's
slot; the digest-lazy implementation also answers the digest input of every attempt of every
signed message (the attempt's randomness `R_0 + i`, with `R_0` read off the message's randomizer
slot, at the public parameter and a root) by the attempt's digest slot, and everything else as
before. On a table good for the digest exchange, at the doubly exchanged state (the randomizer
exchange, then the digest exchange), the digest-lazy implementation agrees with the honest table
on every lazily good query, so the lazy keys and signatures are the honest ones. This is the
comparison the game-level hop of §3.8 makes per transcript: the lazy challenger computes nothing
from `SK.prf` and reads no table cell at a digest position, so the view lemma applies to it.

* **The attempt inputs.** `attemptInput parameter root rslots messages label`: the digest input
  of a labelled attempt; `attemptInput_injective` (by the slot parser, for an injective list of
  messages); `attemptOf`, the label an input is the attempt input of, if any
  (`attemptOf_attemptInput`, `attemptOf_eq_none`).
* **The implementation.** `digestLazyHashesOf P rslots dslots root messages`: an attempt input
  is answered by its digest slot, every other query by `lazyHashesOf P rslots`;
  `digestLazyHashes`, `digestLazyTable` over the public part of the `SK.prf` stage, with its
  parameter, its zero `SK.prf`, its randomizers (`digestLazyTable_walkOutput`) and its answers
  at the attempt inputs (`digestLazyTable_keccakValue_of_attemptOf`).
* **The lazily good queries with digest slots.** `honestAttemptInput θ messages label`, the
  honest digest input of an attempt (its padded block is `honestDigestCell`);
  `DigestLazyGoodQuery θ m messages`: a Keccak-256 input is the honest input of an attempt, the
  randomizer input of a message of `m`, or names no message, no derivation and no attempt, its
  tail's rates hold not `SK.prf`, and its rounds read `rateKey` at no hidden position, no
  randomizer position of `m` and no digest position of an attempt; a SHAKE256 input is an
  honest derivation. `digestLazyGoodQuery_of_queryShape`: a shaped query is lazily good when its
  rounds avoid those positions.
* **The transfer.** `digestLazyHashes_exchanged_eq_hashes`: at the doubly exchanged state of a
  good table, the digest-lazy implementation agrees with the honest table on lazily good
  queries; `digestLazyTable_exchanged_keys_eq`, `digestLazyTable_exchanged_signature_eq`: when
  the queries of the rest of key generation, respectively of a signature, are lazily good, the
  lazy keys at the exchanged state are the honest ones (with `SK.prf` zeroed in the secret key)
  and the lazy signature is the honest one.

**What is not here.** The fraction of tables at which some honest query is not lazily good with
digest slots (the digest positions against the rounds of the lazy run, the hidden positions and
the randomizer positions, through `Quantum/CapacityExchange.lean`), and the game-level
comparison of the challengers.

**Status.** This file states no security bound: it is an implementation and its transfer. No
theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open OracleComp OracleSpec
open leanSphincs.Keccak (rate padFirst padBlock)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The attempt inputs -/

/-- **The digest input of a labelled attempt** at a parameter and a root, with `R_0` read off the
message's randomizer slot. -/
def attemptInput (parameter : PublicParameter) (root : Digest) (rslots : RandomizerSlots)
    (messages : Fin signatureLimit → Message) (label : AttemptLabel) : HashInput :=
  messageDigestInput parameter root (messages label.1)
    (attemptRandomness
      (truncateHashBE (rateOutput hashOutputBits (by decide) (rslots (messages label.1))))
      label.2)

/-- The cell of a labelled attempt at a state is the padded block of its attempt input. -/
theorem labelCell_eq_blockBits (d : DigestState) (root : Digest)
    (messages : Fin signatureLimit → Message) (label : AttemptLabel) :
    labelCell d root messages label =
      blockBits (padBlock padFirst
        (attemptInput (PrfState.parameter d.1) root d.2 messages label)) :=
  rfl

/-- **Distinct labels have distinct attempt inputs**, for an injective list of messages: the slot
parser reads the randomness and the message off a digest input. -/
theorem attemptInput_injective (parameter : PublicParameter) (root : Digest)
    (rslots : RandomizerSlots) (messages : Fin signatureLimit → Message)
    (hmessages : Function.Injective messages) :
    Function.Injective (attemptInput parameter root rslots messages) := by
  intro label label' h
  have hslot : ∀ label : AttemptLabel, slotOf ⟨root, parameter⟩
      (spongeTail (Equiv.refl SpongeState)
        (blocks padFirst (attemptInput parameter root rslots messages label))) =
      some (.digest (attemptRandomness
        (truncateHashBE (rateOutput hashOutputBits (by decide) (rslots (messages label.1))))
        label.2) (messages label.1)) :=
    fun label ↦ slotOf_messageDigestInput (Equiv.refl SpongeState) ⟨root, parameter⟩ _ _
  have h3 := (hslot label).symm.trans ((congrArg (fun input ↦ slotOf ⟨root, parameter⟩
    (spongeTail (Equiv.refl SpongeState) (blocks padFirst input))) h).trans
    (hslot label'))
  rw [Option.some.injEq, Slot.digest.injEq] at h3
  obtain ⟨hR, hM⟩ := h3
  have hj : label.1 = label'.1 := hmessages hM
  refine Prod.ext hj ?_
  rw [hj] at hR
  exact attemptRandomness_injective _ hR

open scoped Classical in
/-- **The attempt an input is the digest input of**, if any. -/
noncomputable def attemptOf (parameter : PublicParameter) (root : Digest)
    (rslots : RandomizerSlots) (messages : Fin signatureLimit → Message) (input : HashInput) :
    Option AttemptLabel :=
  if h : ∃ label, input = attemptInput parameter root rslots messages label then
    some (Classical.choose h)
  else none

theorem attemptOf_attemptInput (parameter : PublicParameter) (root : Digest)
    (rslots : RandomizerSlots) (messages : Fin signatureLimit → Message)
    (hmessages : Function.Injective messages) (label : AttemptLabel) :
    attemptOf parameter root rslots messages (attemptInput parameter root rslots messages label) =
      some label := by
  have h : ∃ label', attemptInput parameter root rslots messages label =
      attemptInput parameter root rslots messages label' := ⟨label, rfl⟩
  rw [attemptOf, dite_eq_left h]
  exact congrArg some
    (attemptInput_injective parameter root rslots messages hmessages (Classical.choose_spec h)).symm

theorem attemptOf_eq_none (parameter : PublicParameter) (root : Digest)
    (rslots : RandomizerSlots) (messages : Fin signatureLimit → Message) {input : HashInput}
    (hnot : ∀ label, input ≠ attemptInput parameter root rslots messages label) :
    attemptOf parameter root rslots messages input = none := by
  rw [attemptOf, dite_eq_right fun h ↦ h.elim fun label hlabel ↦ hnot label hlabel]

/-- A randomizer input is no attempt input: its length differs. -/
theorem randomizerHashInput_ne_attemptInput (prf : HashOutput)
    (parameter' parameter : PublicParameter) (message : Message) (root : Digest)
    (rslots : RandomizerSlots) (messages : Fin signatureLimit → Message) (label : AttemptLabel) :
    randomizerHashInput prf parameter' message ≠
      attemptInput parameter root rslots messages label := by
  intro h
  have hlength := congrArg List.length h
  rw [length_randomizerHashInput, attemptInput, length_messageDigestInput, hashBytes_eq] at hlength
  omega

/-! ## The implementation -/

/-- **The digest-lazy implementation over a public table**: a Keccak-256 input that is the attempt
input of a labelled attempt (at the public parameter, the root and `R_0` off the randomizer
slots) is answered by the attempt's digest slot; every other query by the randomizer-lazy
implementation. -/
noncomputable def digestLazyHashesOf (P : PublicTable) (rslots : RandomizerSlots)
    (dslots : DigestSlots) (root : Digest) (messages : Fin signatureLimit → Message) :
    QueryImpl SchemeHashSpec Id
  | .inl input =>
    (attemptOf (publicParameter P) root rslots messages input).elim
      (lazyHashesOf P rslots (.inl input))
      fun label ↦ pure (rateOutput hashOutputBits (by decide) (dslots label))
  | .inr pair => lazyHashesOf P rslots (.inr pair)

theorem digestLazyHashesOf_inl_of_attemptOf_eq_some (P : PublicTable) (rslots : RandomizerSlots)
    (dslots : DigestSlots) (root : Digest) (messages : Fin signatureLimit → Message)
    {input : HashInput} {label : AttemptLabel}
    (h : attemptOf (publicParameter P) root rslots messages input = some label) :
    digestLazyHashesOf P rslots dslots root messages (.inl input) =
      pure (rateOutput hashOutputBits (by decide) (dslots label)) := by
  simp only [digestLazyHashesOf, h, Option.elim_some]

theorem digestLazyHashesOf_inl_of_attemptOf_eq_none (P : PublicTable) (rslots : RandomizerSlots)
    (dslots : DigestSlots) (root : Digest) (messages : Fin signatureLimit → Message)
    {input : HashInput} (h : attemptOf (publicParameter P) root rslots messages input = none) :
    digestLazyHashesOf P rslots dslots root messages (.inl input) =
      lazyHashesOf P rslots (.inl input) := by
  simp only [digestLazyHashesOf, h, Option.elim_none]

theorem digestLazyHashesOf_inr (P : PublicTable) (rslots : RandomizerSlots) (dslots : DigestSlots)
    (root : Digest) (messages : Fin signatureLimit → Message) (pair : HashInput × ShakeRead) :
    digestLazyHashesOf P rslots dslots root messages (.inr pair) =
      lazyHashesOf P rslots (.inr pair) :=
  rfl

/-- **The digest-lazy implementation of the `SK.prf` stage**: over the public table with zero
`SK.prf` bytes. -/
noncomputable def digestLazyHashes (p : PrfPublic) (rslots : RandomizerSlots) (dslots : DigestSlots)
    (root : Digest) (messages : Fin signatureLimit → Message) : QueryImpl SchemeHashSpec Id :=
  fun t ↦ digestLazyHashesOf (toPublicTable p 0) rslots dslots root messages t

/-- **The digest-lazy table**: the digest-lazy implementation as a seeded answering. -/
noncomputable def digestLazyTable (p : PrfPublic) (rslots : RandomizerSlots) (dslots : DigestSlots)
    (root : Digest) (messages : Fin signatureLimit → Message) (seed : MasterSeed) :
    SeededHashes :=
  ⟨digestLazyHashes p rslots dslots root messages, seed⟩

section table

variable (p : PrfPublic) (rslots : RandomizerSlots) (dslots : DigestSlots) (root : Digest)
  (messages : Fin signatureLimit → Message) (seed : MasterSeed)

/-- The SHAKE256 answers of the digest-lazy table are the randomizer-lazy table's. -/
theorem digestLazyTable_shakeValue (input : HashInput) (read : ShakeRead) :
    (digestLazyTable p rslots dslots root messages seed).shakeValue input read =
      (lazyTable p rslots seed).shakeValue input read := by
  rw [SeededHashes.shakeValue, SeededHashes.shakeValue]
  change (digestLazyHashesOf (toPublicTable p 0) rslots dslots root messages
    (.inr (input, read))).run = (lazyHashesOf (toPublicTable p 0) rslots (.inr (input, read))).run
  rw [digestLazyHashesOf_inr]

theorem digestLazyTable_keysOutput :
    (digestLazyTable p rslots dslots root messages seed).keysOutput =
      (lazyTable p rslots seed).keysOutput := by
  rw [SeededHashes.keysOutput, SeededHashes.keysOutput, digestLazyTable_shakeValue]
  rfl

theorem digestLazyTable_parameter :
    (digestLazyTable p rslots dslots root messages seed).parameter =
      publicParameter (toPublicTable p 0) := by
  rw [SeededHashes.parameter, digestLazyTable_keysOutput, ← SeededHashes.parameter,
    lazyTable_parameter]

/-- The digest-lazy table's `SK.prf` is zero. -/
theorem digestLazyTable_prf : (digestLazyTable p rslots dslots root messages seed).prf = 0 := by
  rw [SeededHashes.prf, digestLazyTable_keysOutput, ← SeededHashes.prf, lazyTable_prf]

/-- **An attempt input is answered by its digest slot.** -/
theorem digestLazyTable_keccakValue_of_attemptOf {input : HashInput} {label : AttemptLabel}
    (h : attemptOf (publicParameter (toPublicTable p 0)) root rslots messages input = some label) :
    (digestLazyTable p rslots dslots root messages seed).keccakValue input =
      rateOutput hashOutputBits (by decide) (dslots label) := by
  rw [SeededHashes.keccakValue]
  change (digestLazyHashes p rslots dslots root messages (.inl input)).run = _
  rw [digestLazyHashes, digestLazyHashesOf_inl_of_attemptOf_eq_some _ _ _ _ _ h]
  rfl

/-- **An input that is no attempt input is answered as by the randomizer-lazy table.** -/
theorem digestLazyTable_keccakValue_of_attemptOf_eq_none {input : HashInput}
    (h : attemptOf (publicParameter (toPublicTable p 0)) root rslots messages input = none) :
    (digestLazyTable p rslots dslots root messages seed).keccakValue input =
      (lazyTable p rslots seed).keccakValue input := by
  rw [SeededHashes.keccakValue, SeededHashes.keccakValue]
  change (digestLazyHashes p rslots dslots root messages (.inl input)).run = _
  rw [digestLazyHashes, digestLazyHashesOf_inl_of_attemptOf_eq_none _ _ _ _ _ h]
  rfl

/-- **A randomizer-shaped input is answered by the slot of its message.** -/
theorem digestLazyTable_keccakValue_of_randomizerOf {input : HashInput} {message : Message}
    (h : randomizerOf (publicParameter (toPublicTable p 0)) input = some message) :
    (digestLazyTable p rslots dslots root messages seed).keccakValue input =
      rateOutput hashOutputBits (by decide) (rslots message) := by
  have hnone :
      attemptOf (publicParameter (toPublicTable p 0)) root rslots messages input = none := by
    refine attemptOf_eq_none _ _ _ _ fun label hlabel ↦ ?_
    have hlength := congrArg List.length hlabel
    rw [attemptInput, length_messageDigestInput] at hlength
    rw [randomizerOf_of_length_ne _ (by rw [hlength, randomizerLength, hashBytes_eq]; omega)] at h
    exact (Option.some_ne_none message h.symm).elim
  rw [digestLazyTable_keccakValue_of_attemptOf_eq_none _ _ _ _ _ _ hnone,
    lazyTable_keccakValue_of_randomizerOf _ _ _ h]

/-- **The randomizer of the digest-lazy table is its slot.** -/
theorem digestLazyTable_walkOutput (message : Message) :
    (digestLazyTable p rslots dslots root messages seed).walkOutput message =
      rateOutput hashOutputBits (by decide) (rslots message) := by
  rw [SeededHashes.walkOutput, digestLazyTable_parameter,
    digestLazyTable_keccakValue_of_randomizerOf _ _ _ _ _ _
      (randomizerOf_randomizerHashInput _ _ _)]

end table

/-! ## The lazily good queries with digest slots -/

/-- **The honest digest input of a labelled attempt**: at the table's parameter and root, from
the message's honest `R_0`. -/
def honestAttemptInput (θ : PrfTable) (messages : Fin signatureLimit → Message)
    (label : AttemptLabel) : HashInput :=
  messageDigestInput (decomposedTable θ.1.1).parameter (decomposedTable θ.1.1).root
    (messages label.1)
    (attemptRandomness ((decomposedTable θ.1.1).walkStart (messages label.1)) label.2)

theorem honestDigestCell_eq_blockBits (θ : PrfTable) (messages : Fin signatureLimit → Message)
    (label : AttemptLabel) :
    honestDigestCell θ messages label =
      blockBits (padBlock padFirst (honestAttemptInput θ messages label)) :=
  rfl

/-- The honest digest output of an attempt is the hash of its honest input. -/
theorem keccakValue_honestAttemptInput (θ : PrfTable) (messages : Fin signatureLimit → Message)
    (label : AttemptLabel) :
    (decomposedTable θ.1.1).keccakValue (honestAttemptInput θ messages label) =
      (decomposedTable θ.1.1).digestOutput (messages label.1)
        (attemptRandomness ((decomposedTable θ.1.1).walkStart (messages label.1)) label.2) :=
  rfl

/-- **A lazily good query with digest slots** of a table with κ-slots, relative to the messages
of `m` and the signed messages `messages`. A Keccak-256 input is the honest input of an attempt
of a signed message, or the randomizer input of a message of `m`, or names no message, no
derivation and no attempt, its tail's rates hold not `SK.prf` and its rounds read `rateKey` at no
hidden position of the seed stage, at no position of a message of `m` and at no digest position
of an attempt. A SHAKE256 input is the honest input of a derivation other than the key
derivation. -/
def DigestLazyGoodQuery (θ : PrfTable) (m : Finset Message)
    (messages : Fin signatureLimit → Message) : SchemeHashSpec.Domain → Prop
  | .inl input =>
    (∃ label, input = honestAttemptInput θ messages label) ∨
    (∃ message ∈ m, input = randomizerHashInput (decomposedTable θ.1.1).prf
      (decomposedTable θ.1.1).parameter message) ∨
    (randomizerOf (decomposedTable θ.1.1).parameter input = none ∧
      derivationOf (decomposedTable θ.1.1).parameter input = none ∧
      (∀ label, input ≠ honestAttemptInput θ messages label) ∧
      (∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
        rate ∉ prfKeyCells (decomposedTable θ.1.1).prf) ∧
      ∀ capacity ∈ roundCapacities θ.1.1.1 θ.1.1.2.1 0 (blocks padFirst input),
        NotHidden θ.1 capacity ∧ (∀ message ∈ m, randomizerPosition θ message ≠ capacity) ∧
          ∀ label, honestDigestPosition θ messages label ≠ capacity)
  | .inr (input, read) =>
    ∃ domain : KeygenDomain, domain ≠ .keys ∧ Reachable domain ∧
      derivationOf (decomposedTable θ.1.1).parameter input = some domain ∧
      input = keygenHashInput (decomposedTable θ.1.1).parameter domain θ.1.1.2.2 ∧
      read = read

/-- **A shaped query is lazily good with digest slots** when its Keccak-256 rounds, other than
the randomizer calls of the messages and the attempts of the signed messages, avoid the hidden
positions, the randomizer positions of the messages and the digest positions of the attempts,
and their tails avoid the `SK.prf`-keyed cells; a shaped derivation is an honest one. -/
theorem digestLazyGoodQuery_of_queryShape (θ : PrfTable) {m : Finset Message}
    (messages : Fin signatureLimit → Message) {t : SchemeHashSpec.Domain}
    (ht : QueryShape (decomposedTable θ.1.1).parameter θ.1.1.2.2 (decomposedTable θ.1.1).prf m t)
    (hrounds : ∀ input, t = .inl input →
      randomizerOf (decomposedTable θ.1.1).parameter input = none →
        (∀ label, input ≠ honestAttemptInput θ messages label) →
        (∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
          rate ∉ prfKeyCells (decomposedTable θ.1.1).prf) ∧
        ∀ capacity ∈ roundCapacities θ.1.1.1 θ.1.1.2.1 0 (blocks padFirst input),
          NotHidden θ.1 capacity ∧ (∀ message ∈ m, randomizerPosition θ message ≠ capacity) ∧
            ∀ label, honestDigestPosition θ messages label ≠ capacity) :
    DigestLazyGoodQuery θ m messages t := by
  cases t with
  | inl input =>
    by_cases hattempt : ∃ label, input = honestAttemptInput θ messages label
    · exact Or.inl hattempt
    by_cases hrandomizer : ∃ message ∈ m, input = randomizerHashInput (decomposedTable θ.1.1).prf
      (decomposedTable θ.1.1).parameter message
    · exact Or.inr (Or.inl hrandomizer)
    have hnone : randomizerOf (decomposedTable θ.1.1).parameter input = none :=
      ht.randomizerOf_eq_none (fun message hmessage h ↦ hrandomizer ⟨message, hmessage, h⟩) _
    have hnot : ∀ label, input ≠ honestAttemptInput θ messages label :=
      fun label h ↦ hattempt ⟨label, h⟩
    exact Or.inr (Or.inr ⟨hnone, ht.derivationOf_eq_none _, hnot, hrounds input rfl hnone hnot⟩)
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    obtain ⟨domain, hdomain, hreach, hderivation, hinput⟩ := ht.derivation_cases
    exact ⟨domain, hdomain, hreach, hderivation, hinput, rfl⟩

/-! ## The transfer at the doubly exchanged state -/

/-- **The public part of the doubly exchanged state** of a table with randomizer slots and
digest slots. -/
noncomputable def exchangedPublic (θ : PrfTable) (rslots : RandomizerSlots) (m : Finset Message)
    (dslots : DigestSlots) (root : Digest) (messages : Fin signatureLimit → Message) :
    PrfPublic :=
  (exchangedDigestState θ rslots m dslots root messages).1.1

section transfer

variable (θ : PrfTable) (rslots : RandomizerSlots) (m : Finset Message) (dslots : DigestSlots)
  (root : Digest) (messages : Fin signatureLimit → Message)

local notation "exP" => exchangedPublic θ rslots m dslots root messages
local notation "exR" => exchangedSlots θ rslots m
local notation "exD" => exchangedDigestSlots θ rslots m dslots root messages

/-- The parameter of the doubly exchanged state's public table is the table's. -/
theorem publicParameter_exchangedPublic :
    publicParameter (toPublicTable exP 0) = (decomposedTable θ.1.1).parameter := by
  rw [publicParameter_toPublicTable, ← PrfState.parameter_prfReparam]
  rfl

theorem exchangedPublic_capacityKeyIn :
    exP.1.capacityKeyIn = (prfReparam θ).1.1.capacityKeyIn :=
  rfl

theorem exchangedPublic_capacityKeyOut :
    exP.1.capacityKeyOut = (prfReparam θ).1.1.capacityKeyOut :=
  rfl

theorem exchangedPublic_inner : exP.2.1 = θ.1.1.2.1 :=
  exchangedState_inner θ rslots m

theorem exchangedPublic_otherSlots : exP.2.2.2.2 = (seedStage θ.1).2.2 :=
  exchangedState_otherSlots θ rslots m

variable {θ m root messages} (hθ : GoodDigestTable m root messages θ)
include hθ

/-- **The attempt inputs at the exchanged slots are the honest ones.** -/
theorem attemptInput_exchangedSlots (label : AttemptLabel) :
    attemptInput (decomposedTable θ.1.1).parameter root exR messages label =
      honestAttemptInput θ messages label := by
  have hw : truncateHashBE (rateOutput hashOutputBits (by decide)
      (exchangedSlots θ rslots m (messages label.1))) =
      (decomposedTable θ.1.1).walkStart (messages label.1) :=
    randomizedState_walkStart θ rslots m root messages hθ.toGoodRandomizerTable (hθ.mem label.1)
  rw [attemptInput, honestAttemptInput, hw, hθ.root_eq]

variable (hmessages : Function.Injective messages)
include hmessages

/-- **The digest-lazy implementation at the doubly exchanged state agrees with the honest table
on lazily good queries.** -/
theorem digestLazyHashes_exchanged_eq_hashes (t : SchemeHashSpec.Domain)
    (ht : DigestLazyGoodQuery θ m messages t) :
    digestLazyHashes exP exR exD root messages t = (decomposedTable θ.1.1).hashes t := by
  cases t with
  | inl input =>
    rcases ht with ⟨label, rfl⟩ | ⟨message, hmessage, rfl⟩ |
      ⟨hrandomizer, hderivation, hattempt, hin, hrounds⟩
    · rw [digestLazyHashes, digestLazyHashesOf_inl_of_attemptOf_eq_some _ _ _ _ _
          (by rw [publicParameter_exchangedPublic, ← attemptInput_exchangedSlots rslots hθ]
              exact attemptOf_attemptInput _ _ _ _ hmessages label),
        rateOutput_exchangedDigestSlots θ rslots m dslots root messages hθ label]
      rfl
    · rw [digestLazyHashes, digestLazyHashesOf_inl_of_attemptOf_eq_none _ _ _ _ _
          (attemptOf_eq_none _ _ _ _ fun label ↦
            randomizerHashInput_ne_attemptInput _ _ _ _ _ _ _ _),
        lazyHashesOf_inl_of_randomizerOf_eq_some _ _
          (by rw [publicParameter_exchangedPublic]; exact randomizerOf_randomizerHashInput _ _ _),
        rateOutput_exchangedSlots_of_mem θ rslots m hθ.randomizer_injective hθ.seedStage hmessage
          (hθ.randomizer_notHidden message hmessage)]
      rfl
    · rw [digestLazyHashes, digestLazyHashesOf_inl_of_attemptOf_eq_none _ _ _ _ _
          (attemptOf_eq_none _ _ _ _ fun label h ↦ hattempt label
            (by rw [publicParameter_exchangedPublic, attemptInput_exchangedSlots rslots hθ]
                  at h
                exact h)),
        lazyHashesOf_inl_of_randomizerOf_eq_none _ _ (by rwa [publicParameter_exchangedPublic]),
        publicHashes_inl_of_derivationOf_eq_none _ (by rwa [publicParameter_exchangedPublic])]
      change _ = pure ((decomposedTable θ.1.1).keccakValue input)
      rw [HonestTable.keccakValue_eq, decomposedTable_view]
      congr 2
      rw [publicView, toPublicTable_keys, toPublicTable_inner, exchangedPublic_inner]
      refine spongeOutput_eq_of_keys_eq_on θ.1.1.2.1 ?_ _ ?_ ?_
      · rw [exchangedPublic_capacityKeyOut, prfReparam_capacityKeyOut]
      · intro rate hrate
        rw [exchangedPublic_capacityKeyIn, prfReparam_capacityKeyIn_of_notMem _
          (by rw [tablePrf_eq]; exact hin rate hrate)]
      · intro capacity hcapacity
        change (exchangedDigestState θ rslots m dslots root messages).1.1.1.rateKey capacity = _
        rw [exchangedDigestState_rateKey_of_notMem θ rslots m dslots root messages hθ
            (hrounds capacity hcapacity).2.2,
          exchangedState_rateKey_of_notMem θ rslots m hθ.randomizer_injective
            (hrounds capacity hcapacity).2.1,
          prfReparam_rateKey,
          seedStage_rateKey_of_notMem hθ.seedStage (hrounds capacity hcapacity).1]
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    obtain ⟨domain, hdomain, hreach, hderivation, hinput, -⟩ := ht
    rw [digestLazyHashes, digestLazyHashesOf_inr, lazyHashesOf_inr]
    have hanswer := publicHashes_keygenHashInput (toPublicTable exP 0) domain θ.1.1.2.2 read
    rw [publicParameter_exchangedPublic, ite_eq_right hdomain, ← hinput] at hanswer
    rw [hanswer]
    change _ = pure ((decomposedTable θ.1.1).shakeValue input read)
    congr 1
    rw [hinput]
    change _ = (decomposedTable θ.1.1).secrets read domain
    rw [secrets_eq_slots hθ.seedStage ⟨domain, hdomain, hreach⟩ read,
      slotsReading_eq_blocksReading]
    congr 1
    funext k
    rw [publicSlots_of_ne _ hdomain hreach, toPublicTable_otherSlots, exchangedPublic_otherSlots]

/-- **The lazy keys at the doubly exchanged state are the honest ones** (with `SK.prf` zeroed in
the secret key), when the queries of the rest of key generation are lazily good. -/
theorem digestLazyTable_exchanged_keys_eq
    (hkeygen : ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0),
      DigestLazyGoodQuery θ m messages t) :
    (digestLazyTable exP exR exD root messages θ.1.1.2.2).publicKey =
        (decomposedTable θ.1.1).publicKey ∧
      (digestLazyTable exP exR exD root messages θ.1.1.2.2).secretKey =
        updatePrf (decomposedTable θ.1.1).secretKey 0 := by
  have hparameter : (decomposedTable θ.1.1).parameter = publicParameter (toPublicTable exP 0) :=
    (publicParameter_exchangedPublic θ rslots m dslots root messages).symm
  have hrest : (digestLazyTable exP exR exD root messages θ.1.1.2.2).run
      (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0) =
      (decomposedTable θ.1.1).run (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0) :=
    congrArg Id.run (simulateQ_eq_of_forall_mem_queries _ _ _ fun t ht ↦
      digestLazyHashes_exchanged_eq_hashes rslots dslots hθ hmessages t (hkeygen t ht))
  have hlazy : (digestLazyTable exP exR exD root messages θ.1.1.2.2).run
      (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0) =
      ((digestLazyTable exP exR exD root messages θ.1.1.2.2).publicKey,
        (digestLazyTable exP exR exD root messages θ.1.1.2.2).secretKey) := by
    rw [← SeededHashes.run_keygenFromSeed, run_keygenFromSeed_eq_keygenRest,
      digestLazyTable_parameter, digestLazyTable_prf, ← hparameter]
    rfl
  have hhonest : (decomposedTable θ.1.1).run
      (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0) =
      ((decomposedTable θ.1.1).publicKey, updatePrf (decomposedTable θ.1.1).secretKey 0) := by
    have h := (decomposedTable θ.1.1).run_keygenFromSeed
    rw [run_keygenFromSeed_eq_keygenRest,
      run_keygenRest_updatePrf (decomposedTable θ.1.1).toSeededHashes _ _
        (decomposedTable θ.1.1).prf 0] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← h1, ← h2]
    change (decomposedTable θ.1.1).run
        (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0) =
      (((decomposedTable θ.1.1).run
        (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)).1,
        updatePrf ((decomposedTable θ.1.1).run
          (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)).2 0)
    exact run_keygenRest_updatePrf (decomposedTable θ.1.1).toSeededHashes _ _ 0 0
  rw [hrest, hhonest] at hlazy
  exact ⟨(Prod.mk.inj hlazy).1.symm, (Prod.mk.inj hlazy).2.symm⟩

/-- **The lazy signature at the doubly exchanged state is the honest one**, when the queries of
the rest of key generation and of the signature are lazily good. -/
theorem digestLazyTable_exchanged_signature_eq
    (hkeygen : ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0),
      DigestLazyGoodQuery θ m messages t)
    (message : Message)
    (hsign : ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (Seeded.sign (decomposedTable θ.1.1).secretKey message : OracleComp SchemeHashSpec _),
      DigestLazyGoodQuery θ m messages t) :
    (digestLazyTable exP exR exD root messages θ.1.1.2.2).signature message =
      (decomposedTable θ.1.1).signature message := by
  have hkey := (digestLazyTable_exchanged_keys_eq rslots dslots hθ hmessages hkeygen).2
  have hparameter : (decomposedTable θ.1.1).parameter = publicParameter (toPublicTable exP 0) :=
    (publicParameter_exchangedPublic θ rslots m dslots root messages).symm
  have hrun : (digestLazyTable exP exR exD root messages θ.1.1.2.2).run
      (Seeded.sign (decomposedTable θ.1.1).secretKey message : OracleComp SchemeHashSpec _) =
      (decomposedTable θ.1.1).run (Seeded.sign (decomposedTable θ.1.1).secretKey message) :=
    congrArg Id.run (simulateQ_eq_of_forall_mem_queries _ _ _ fun t ht ↦
      digestLazyHashes_exchanged_eq_hashes rslots dslots hθ hmessages t (hsign t ht))
  have hprf : (digestLazyTable exP exR exD root messages θ.1.1.2.2).run
      (Seeded.sign (updatePrf (decomposedTable θ.1.1).secretKey 0) message :
        OracleComp SchemeHashSpec _) =
      (digestLazyTable exP exR exD root messages θ.1.1.2.2).run
        (Seeded.sign (decomposedTable θ.1.1).secretKey message) := by
    refine run_sign_updatePrf _ _ _ _ ?_
    rw [SeededHashes.secretKey_parameter, SeededHashes.secretKey_prf, hparameter,
      digestLazyTable_keccakValue_of_randomizerOf _ _ _ _ _ _
        (randomizerOf_randomizerHashInput _ _ _),
      digestLazyTable_keccakValue_of_randomizerOf _ _ _ _ _ _
        (randomizerOf_randomizerHashInput _ _ _)]
  calc (digestLazyTable exP exR exD root messages θ.1.1.2.2).signature message
      = (digestLazyTable exP exR exD root messages θ.1.1.2.2).run
          (Seeded.sign (digestLazyTable exP exR exD root messages θ.1.1.2.2).secretKey message :
            OracleComp SchemeHashSpec _) :=
        (SeededHashes.run_sign _ _).symm
    _ = (digestLazyTable exP exR exD root messages θ.1.1.2.2).run
          (Seeded.sign (updatePrf (decomposedTable θ.1.1).secretKey 0) message :
            OracleComp SchemeHashSpec _) := by
        rw [hkey]
    _ = (digestLazyTable exP exR exD root messages θ.1.1.2.2).run
          (Seeded.sign (decomposedTable θ.1.1).secretKey message :
            OracleComp SchemeHashSpec _) := hprf
    _ = (decomposedTable θ.1.1).run
          (Seeded.sign (decomposedTable θ.1.1).secretKey message :
            OracleComp SchemeHashSpec _) := hrun
    _ = (decomposedTable θ.1.1).signature message := SeededHashes.run_sign _ _

end transfer

end leanSphincs.Quantum

end
