module

public import Quantum.LazyDigests

@[expose] public section

/-!
# The bad events of the lazy challenger with digest slots

Slice S6 of `quantum-security/qrpm-design.md` (§3.4, §3.8), part 2: what can go wrong for the
digest-lazy challenger of `Quantum/LazyDigests.lean`, beyond what goes wrong for the randomizer-lazy
one of slice S3. A lazily good query with digest slots is a lazily good query (S3's
`LazyGoodQuery`) whose rounds, when the query is no attempt input, read `rateKey` at no digest
position (`digestLazyGoodQuery_of_lazyGoodQuery`). So on a table that is bad neither for the
family's computation nor for the `SK.prf` stage (where S3 makes every honest query lazily good),
the one new event is a **digest position hit**: an honest round of a call other than an attempt
reads `rateKey` at the digest position of an attempt of a signed message (`DigestPositionHit`).

The hit is counted in the coordinates of the capacity exchange of `Quantum/CapacityExchange.lean`,
where the digest positions are `positionOf` at fresh slots and the set they must avoid is a
function of the rest. That set is the capacities the digest-lazy run reads at a public part
agreeing with the table off the digest cells and positions (`AgreesOffDigest`,
`digestPublicRounds`), by a lazy replay: the honest run and the digest-lazy run make the same
queries and rounds up to the first round that reads a digest position or enters a
digest-shaped cell (`DigestShaped`), so the first honest round reading a digest position is a
public round of the same capacity (`exists_digestPublicRound_of_hit`), unless some honest round
enters a digest-shaped cell first (`DigestEntry`, the event slice S6 counts by the exploration of
the permutation).

* **From lazily good to lazily good with digest slots.** `digestLazyGoodQuery_of_lazyGoodQuery`;
  `digestLazyGoodQuery_of_not_bad`: on a table bad neither for the family nor for the stage,
  with no digest position hit, every query of the family's computation is lazily good with
  digest slots.
* **The events.** `DigestShaped` (a digest-shaped block, `digestShaped_honestDigestCell`),
  `DigestEntry θ computation`, `DigestPositionHit θ messages computation`.
* **The digest-lazy run at a public part.** `digestPublicQueries`, `digestPublicRounds`,
  `length_digestPublicRounds_le` (at most the family's bound), `AgreesOffDigest θ m messages p`
  (the public part's keys agree with the table's off the `SK.prf` cells, the digest-shaped
  cells, the hidden, randomizer and digest positions), `digestLazyHashes_eq_hashes_of_agree`
  (the digest-lazy implementation at such a public part, with slots holding the honest
  randomizers and digest outputs, agrees with the honest table on lazily good queries whose
  rounds enter no digest-shaped cell).
* **The replay.** `stopAtDigest`, `exists_digestPublicRound_of_hit`: on a table bad neither for
  the family nor for the stage, with no digest entry, a digest position hit gives a public
  round, at the public part, whose capacity is the honest digest position hit.

**What is not here.** The count of the hits over the capacity slots (the next part), and the
count of the digest entries by the exploration of the permutation.

**Status.** This file states no security bound: it names events and replays runs. No theorem
concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open OracleComp OracleSpec
open leanSphincs.Keccak (rate padFirst padBlock)

namespace leanSphincs.Quantum

variable [Params]

/-! ## From lazily good to lazily good with digest slots -/

/-- **A lazily good query whose rounds avoid the digest positions is lazily good with digest
slots.** -/
theorem digestLazyGoodQuery_of_lazyGoodQuery (θ : PrfTable) (m : Finset Message)
    (messages : Fin signatureLimit → Message) {t : SchemeHashSpec.Domain}
    (hlazy : LazyGoodQuery θ m t)
    (hdigest : ∀ input, t = .inl input → (∀ label, input ≠ honestAttemptInput θ messages label) →
      ∀ capacity ∈ roundCapacities θ.1.1.1 θ.1.1.2.1 0 (blocks padFirst input),
        ∀ label, honestDigestPosition θ messages label ≠ capacity) :
    DigestLazyGoodQuery θ m messages t := by
  cases t with
  | inl input =>
    by_cases hattempt : ∃ label, input = honestAttemptInput θ messages label
    · exact Or.inl hattempt
    have hnot : ∀ label, input ≠ honestAttemptInput θ messages label :=
      fun label h ↦ hattempt ⟨label, h⟩
    rcases hlazy with hrandomizer | ⟨hr, hd, hin, hrounds⟩
    · exact Or.inr (Or.inl hrandomizer)
    · exact Or.inr (Or.inr ⟨hr, hd, hnot, hin, fun capacity hc ↦
        ⟨(hrounds capacity hc).1, (hrounds capacity hc).2, hdigest input rfl hnot capacity hc⟩⟩)
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    exact hlazy

/-! ## The events -/

/-- **A digest-shaped block**: the padded block of a digest input at some parameter, root,
message and randomness. -/
def DigestShaped (block : RateBits) : Prop :=
  ∃ (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness),
    block = blockBits (padBlock padFirst (messageDigestInput parameter root message randomness))

theorem digestShaped_honestDigestCell (θ : PrfTable) (messages : Fin signatureLimit → Message)
    (label : AttemptLabel) : DigestShaped (honestDigestCell θ messages label) :=
  ⟨_, _, _, _, rfl⟩

theorem digestShaped_labelCell (d : DigestState) (root : Digest)
    (messages : Fin signatureLimit → Message) (label : AttemptLabel) :
    DigestShaped (labelCell d root messages label) :=
  ⟨_, _, _, _, rfl⟩

/-- **A digest entry**: a Keccak-256 call of the computation, under the honest table, has a round
whose rate is a digest-shaped block. -/
def DigestEntry (θ : PrfTable) {α : Type} (computation : OracleComp SchemeHashSpec α) : Prop :=
  ∃ input, .inl input ∈ queries (decomposedTable θ.1.1).hashes computation ∧
    ∃ x ∈ absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input), DigestShaped x.1

/-- **A digest position hit**: a Keccak-256 call of the computation other than an attempt input,
under the honest table, has a round reading `rateKey` at the digest position of an attempt of a
signed message. -/
def DigestPositionHit (θ : PrfTable) (messages : Fin signatureLimit → Message) {α : Type}
    (computation : OracleComp SchemeHashSpec α) : Prop :=
  ∃ input, .inl input ∈ queries (decomposedTable θ.1.1).hashes computation ∧
    (∀ label, input ≠ honestAttemptInput θ messages label) ∧
    ∃ capacity ∈ roundCapacities θ.1.1.1 θ.1.1.2.1 0 (blocks padFirst input),
      ∃ label, honestDigestPosition θ messages label = capacity

/-- **On a table bad neither for the family nor for the stage, with no digest position hit,
every query of the family's computation is lazily good with digest slots.** -/
theorem digestLazyGoodQuery_of_not_bad (F : LazyFamily) {θ : PrfTable}
    (hθ : ¬ BadTable F.full θ.1) {m : Finset Message} (hprf : ¬ PrfBad F θ m)
    (messages : Fin signatureLimit → Message)
    (hhit : ¬ DigestPositionHit θ messages
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)) :
    ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0),
      DigestLazyGoodQuery θ m messages t :=
  fun t ht ↦ digestLazyGoodQuery_of_lazyGoodQuery θ m messages (lazyGoodQuery F hθ hprf t ht)
    fun input hinput hnot capacity hc label heq ↦
      hhit ⟨input, hinput ▸ ht, hnot, capacity, hc, label, heq⟩

/-! ## The digest-lazy run at a public part -/

variable (F : LazyFamily)

/-- **The public queries of a family under the digest-lazy implementation** at a public part,
randomizer slots and digest slots. -/
noncomputable def digestPublicQueries (p : PrfPublic) (rslots : RandomizerSlots)
    (dslots : DigestSlots) (root : Digest) (messages : Fin signatureLimit → Message) :
    List SchemeHashSpec.Domain :=
  queries (digestLazyHashes p rslots dslots root messages)
    (F.rest (publicParameter (toPublicTable p 0)) p.2.2.1 0)

/-- **The public rounds**: the rounds of the Keccak-256 queries under the public part's
permutation. -/
noncomputable def digestPublicRounds (p : PrfPublic) (rslots : RandomizerSlots)
    (dslots : DigestSlots) (root : Digest) (messages : Fin signatureLimit → Message) :
    List SpongeState :=
  (digestPublicQueries F p rslots dslots root messages).flatMap
    (keccakRoundsOf (spongePerm p.1 p.2.1))

theorem mem_digestPublicRounds {p : PrfPublic} {rslots : RandomizerSlots} {dslots : DigestSlots}
    {root : Digest} {messages : Fin signatureLimit → Message} {input : HashInput}
    (hquery : .inl input ∈ digestPublicQueries F p rslots dslots root messages) {x : SpongeState}
    (hx : x ∈ absorbInputs (spongePerm p.1 p.2.1) 0 (blocks padFirst input)) :
    x ∈ digestPublicRounds F p rslots dslots root messages :=
  List.mem_flatMap.2 ⟨_, hquery, hx⟩

/-- **The public rounds of a family are at most its bound.** -/
theorem length_digestPublicRounds_le (p : PrfPublic) (rslots : RandomizerSlots)
    (dslots : DigestSlots) (root : Digest) (messages : Fin signatureLimit → Message) :
    (digestPublicRounds F p rslots dslots root messages).length ≤ F.roundBound :=
  (length_flatMap_le_of_le _ _ (length_keccakRoundsOf_le (spongePerm p.1 p.2.1)) _).trans
    (F.rounds (spongePerm p.1 p.2.1) (digestLazyHashes p rslots dslots root messages)
      (publicParameter (toPublicTable p 0)) p.2.2.1 0)

/-- **A public part agreeing with a table off the digest cells and positions**: its parameter,
inner permutation, derivation slots and `capacityKeyOut` are the table's; its `capacityKeyIn`
agrees at every cell holding not `SK.prf` that is not digest-shaped; its `rateKey` agrees at
every capacity that is no hidden position, no randomizer position of `m` and no digest position
of an attempt of the signed messages. -/
structure AgreesOffDigest (θ : PrfTable) (m : Finset Message)
    (messages : Fin signatureLimit → Message) (p : PrfPublic) : Prop where
  parameter : publicParameter (toPublicTable p 0) = (decomposedTable θ.1.1).parameter
  seed : p.2.2.1 = θ.1.1.2.2
  inner : p.2.1 = θ.1.1.2.1
  otherSlots : p.2.2.2.2 = (seedStage θ.1).2.2
  capacityKeyOut : p.1.capacityKeyOut = θ.1.1.1.capacityKeyOut
  capacityKeyIn : ∀ cell, cell ∉ prfKeyCells (tablePrf θ) → ¬ DigestShaped cell →
    p.1.capacityKeyIn cell = θ.1.1.1.capacityKeyIn cell
  rateKey : ∀ capacity, NotHidden θ.1 capacity →
    (∀ message ∈ m, randomizerPosition θ message ≠ capacity) →
    (∀ label, honestDigestPosition θ messages label ≠ capacity) →
    p.1.rateKey capacity = θ.1.1.1.rateKey capacity

section agree

variable {θ : PrfTable} {m : Finset Message} {root : Digest}
  {messages : Fin signatureLimit → Message} {p : PrfPublic}
  (hagree : AgreesOffDigest θ m messages p) (hgood : GoodSeedStage θ.1)
  (hmessages : Function.Injective messages)
  {rslots : RandomizerSlots}
  (hrand : ∀ message ∈ m, rateOutput hashOutputBits hashOutputBits_le_rateBits (rslots message) =
    (decomposedTable θ.1.1).walkOutput message)
  (hmem : ∀ j, messages j ∈ m) (hroot : (decomposedTable θ.1.1).root = root)
  {dslots : DigestSlots}
  (hdig : ∀ label, rateOutput hashOutputBits hashOutputBits_le_rateBits (dslots label) =
    (decomposedTable θ.1.1).digestOutput (messages label.1)
      (attemptRandomness ((decomposedTable θ.1.1).walkStart (messages label.1)) label.2))
include hagree

/-- A round of a call under the public part is the table's round, when the call's rounds enter
no `SK.prf` cell and no digest-shaped cell and read `rateKey` off the hidden, randomizer and
digest positions. -/
theorem spongePerm_agree_at {x : SpongeState} (hprf : x.1 ∉ prfKeyCells (tablePrf θ))
    (hshape : ¬ DigestShaped x.1) (hhidden : NotHidden θ.1 (roundCapacity θ.1.1.1 θ.1.1.2.1 x))
    (hrandomizer : ∀ message ∈ m, randomizerPosition θ message ≠ roundCapacity θ.1.1.1 θ.1.1.2.1 x)
    (hdigest : ∀ label, honestDigestPosition θ messages label ≠ roundCapacity θ.1.1.1 θ.1.1.2.1 x) :
    spongePerm p.1 θ.1.1.2.1 x = spongePerm θ.1.1.1 θ.1.1.2.1 x :=
  spongePerm_eq_of_keys_eq_at _ _ (hagree.capacityKeyIn _ hprf hshape) hagree.capacityKeyOut
    (hagree.rateKey _ hhidden hrandomizer hdigest)

include hrand hmem hroot

/-- The attempt inputs at the slots holding the honest randomizers are the honest ones. -/
theorem attemptInput_eq_honest_of (label : AttemptLabel) :
    attemptInput (decomposedTable θ.1.1).parameter root rslots messages label =
      honestAttemptInput θ messages label := by
  rw [attemptInput, honestAttemptInput, ← hroot, hrand _ (hmem label.1)]
  rfl

include hgood hmessages hdig

/-- **The digest-lazy implementation at an agreeing public part agrees with the honest table**
on a lazily good query with digest slots whose rounds, when it is no attempt input, enter no
digest-shaped cell. -/
theorem digestLazyHashes_eq_hashes_of_agree (t : SchemeHashSpec.Domain)
    (ht : DigestLazyGoodQuery θ m messages t)
    (hcells : ∀ input, t = .inl input → (∀ label, input ≠ honestAttemptInput θ messages label) →
      ∀ x ∈ absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input),
        ¬ DigestShaped x.1) :
    digestLazyHashes p rslots dslots root messages t = (decomposedTable θ.1.1).hashes t := by
  cases t with
  | inl input =>
    rcases ht with ⟨label, rfl⟩ | ⟨message, hmessage, rfl⟩ |
      ⟨hrandomizer, hderivation, hattempt, hin, hrounds⟩
    · rw [digestLazyHashes, digestLazyHashesOf_inl_of_attemptOf_eq_some _ _ _ _ _
          (by rw [hagree.parameter, ← attemptInput_eq_honest_of hagree hrand hmem hroot label]
              exact attemptOf_attemptInput _ _ _ _ hmessages label),
        hdig label]
      rfl
    · rw [digestLazyHashes, digestLazyHashesOf_inl_of_attemptOf_eq_none _ _ _ _ _
          (attemptOf_eq_none _ _ _ _ fun label ↦
            randomizerHashInput_ne_attemptInput _ _ _ _ _ _ _ _),
        lazyHashesOf_inl_of_randomizerOf_eq_some _ _
          (by rw [hagree.parameter]; exact randomizerOf_randomizerHashInput _ _ _),
        hrand message hmessage]
      rfl
    · rw [digestLazyHashes, digestLazyHashesOf_inl_of_attemptOf_eq_none _ _ _ _ _
          (attemptOf_eq_none _ _ _ _ fun label h ↦ hattempt label
            (by rw [hagree.parameter, attemptInput_eq_honest_of hagree hrand hmem hroot] at h
                exact h)),
        lazyHashesOf_inl_of_randomizerOf_eq_none _ _ (by rwa [hagree.parameter]),
        publicHashes_inl_of_derivationOf_eq_none _ (by rwa [hagree.parameter])]
      change _ = pure ((decomposedTable θ.1.1).keccakValue input)
      rw [HonestTable.keccakValue_eq, decomposedTable_view]
      congr 2
      rw [publicView, toPublicTable_keys, toPublicTable_inner, hagree.inner]
      refine spongeOutput_eq_of_keys_eq_on θ.1.1.2.1 hagree.capacityKeyOut _ ?_ ?_
      · intro rate hrate
        have hx := hrate
        rw [spongeTail, spongeTailFrom_eq_map, List.mem_map] at hx
        obtain ⟨x, hx, rfl⟩ := hx
        exact hagree.capacityKeyIn _ (by rw [tablePrf_eq]; exact hin _ hrate)
          (hcells input rfl hattempt x hx)
      · intro capacity hcapacity
        exact hagree.rateKey _ (hrounds _ hcapacity).1 (hrounds _ hcapacity).2.1
          (hrounds _ hcapacity).2.2
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    obtain ⟨domain, hdomain, hreach, hderivation, hinput, -⟩ := ht
    rw [digestLazyHashes, digestLazyHashesOf_inr, lazyHashesOf_inr]
    have hanswer := publicHashes_keygenHashInput (toPublicTable p 0) domain θ.1.1.2.2 read
    rw [hagree.parameter, ite_eq_right hdomain, ← hinput] at hanswer
    rw [hanswer]
    change _ = pure ((decomposedTable θ.1.1).shakeValue input read)
    congr 1
    rw [hinput]
    change _ = (decomposedTable θ.1.1).secrets read domain
    rw [secrets_eq_slots hgood ⟨domain, hdomain, hreach⟩ read, slotsReading_eq_blocksReading]
    congr 1
    funext k
    rw [publicSlots_of_ne _ hdomain hreach, toPublicTable_otherSlots, hagree.otherSlots]

end agree

/-! ## The replay -/

open scoped Classical in
/-- **The stop predicate of the replay**: a query that is not lazily good with digest slots, or
a Keccak-256 query other than an attempt input with a round reading at a digest position or
entering a digest-shaped cell. -/
noncomputable def stopAtDigest (θ : PrfTable) (m : Finset Message)
    (messages : Fin signatureLimit → Message) (t : SchemeHashSpec.Domain) : Bool :=
  @decide (¬ (DigestLazyGoodQuery θ m messages t ∧
    ∀ input, t = .inl input → (∀ label, input ≠ honestAttemptInput θ messages label) →
      ∀ x ∈ absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input),
        ¬ DigestShaped x.1 ∧
          ∀ label, honestDigestPosition θ messages label ≠ roundCapacity θ.1.1.1 θ.1.1.2.1 x))
    (Classical.propDecidable _)

open scoped Classical in
theorem stopAtDigest_eq_false_iff (θ : PrfTable) (m : Finset Message)
    (messages : Fin signatureLimit → Message) (t : SchemeHashSpec.Domain) :
    stopAtDigest θ m messages t = false ↔
      DigestLazyGoodQuery θ m messages t ∧
        ∀ input, t = .inl input → (∀ label, input ≠ honestAttemptInput θ messages label) →
          ∀ x ∈ absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input),
            ¬ DigestShaped x.1 ∧
              ∀ label, honestDigestPosition θ messages label ≠
                roundCapacity θ.1.1.1 θ.1.1.2.1 x := by
  rw [stopAtDigest, @decide_eq_false_iff_not _ (Classical.propDecidable _), not_not]

open scoped Classical in
theorem stopAtDigest_eq_true_iff (θ : PrfTable) (m : Finset Message)
    (messages : Fin signatureLimit → Message) (t : SchemeHashSpec.Domain) :
    stopAtDigest θ m messages t = true ↔
      ¬ (DigestLazyGoodQuery θ m messages t ∧
        ∀ input, t = .inl input → (∀ label, input ≠ honestAttemptInput θ messages label) →
          ∀ x ∈ absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input),
            ¬ DigestShaped x.1 ∧
              ∀ label, honestDigestPosition θ messages label ≠
                roundCapacity θ.1.1.1 θ.1.1.2.1 x) := by
  rw [stopAtDigest]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

open scoped Classical in
/-- **The round stop predicate**: a round entering a digest-shaped cell or reading at a digest
position of the table. -/
noncomputable def stopRound (θ : PrfTable) (messages : Fin signatureLimit → Message)
    (x : SpongeState) : Bool :=
  @decide (DigestShaped x.1 ∨
    ∃ label, honestDigestPosition θ messages label = roundCapacity θ.1.1.1 θ.1.1.2.1 x)
    (Classical.propDecidable _)

open scoped Classical in
theorem stopRound_eq_true_iff (θ : PrfTable) (messages : Fin signatureLimit → Message)
    (x : SpongeState) :
    stopRound θ messages x = true ↔
      DigestShaped x.1 ∨
        ∃ label, honestDigestPosition θ messages label = roundCapacity θ.1.1.1 θ.1.1.2.1 x := by
  rw [stopRound]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

open scoped Classical in
theorem stopRound_eq_false_iff (θ : PrfTable) (messages : Fin signatureLimit → Message)
    (x : SpongeState) :
    stopRound θ messages x = false ↔
      ¬ DigestShaped x.1 ∧
        ∀ label, honestDigestPosition θ messages label ≠ roundCapacity θ.1.1.1 θ.1.1.2.1 x := by
  rw [stopRound, @decide_eq_false_iff_not _ (Classical.propDecidable _), not_or]
  exact and_congr_right fun _ ↦ not_exists

/-- A randomizer cell is not digest-shaped: the input lengths differ. -/
theorem not_digestShaped_randomizerCell (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    ¬ DigestShaped (blockBits (padBlock padFirst (randomizerHashInput prf parameter message))) := by
  rintro ⟨parameter', root', message', randomness', h⟩
  have hbytes := hashBytes_eq
  have hrate : rate = 136 := rfl
  refine blockBits_padBlock_ne_of_length_lt padFirst_ne_zero ?_ ?_ ?_ h.symm
  · rw [length_randomizerHashInput, length_messageDigestInput]
    omega
  · rw [length_messageDigestInput]
    omega
  · rw [length_messageDigestInput]
    omega

section replay

variable {θ : PrfTable} (hθ : ¬ BadTable F.full θ.1) {m : Finset Message} (hprf : ¬ PrfBad F θ m)
  {root : Digest} {messages : Fin signatureLimit → Message} {p : PrfPublic}
  (hagree : AgreesOffDigest θ m messages p) (hmessages : Function.Injective messages)
  {rslots : RandomizerSlots}
  (hrand : ∀ message ∈ m, rateOutput hashOutputBits hashOutputBits_le_rateBits (rslots message) =
    (decomposedTable θ.1.1).walkOutput message)
  (hmem : ∀ j, messages j ∈ m) (hroot : (decomposedTable θ.1.1).root = root)
  {dslots : DigestSlots}
  (hdig : ∀ label, rateOutput hashOutputBits hashOutputBits_le_rateBits (dslots label) =
    (decomposedTable θ.1.1).digestOutput (messages label.1)
      (attemptRandomness ((decomposedTable θ.1.1).walkStart (messages label.1)) label.2))
include hθ hprf hagree hmessages hrand hmem hroot hdig

/-- The honest and the public queries agree up to the first stopped one. -/
theorem find?_digestPublicQueries :
    (digestPublicQueries F p rslots dslots root messages).find? (stopAtDigest θ m messages) =
        (queries (decomposedTable θ.1.1).hashes
          (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)).find?
          (stopAtDigest θ m messages) ∧
      ((queries (decomposedTable θ.1.1).hashes
          (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)).find?
          (stopAtDigest θ m messages) = none →
        digestPublicQueries F p rslots dslots root messages =
          queries (decomposedTable θ.1.1).hashes
            (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)) := by
  have hgood := goodSeedStage_of_not_badTable F hθ
  have h := find?_queries_eq_of_agree (decomposedTable θ.1.1).hashes
    (digestLazyHashes p rslots dslots root messages) (stopAtDigest θ m messages)
    (fun t ht ↦ by
      obtain ⟨hlazy, hcells⟩ := (stopAtDigest_eq_false_iff θ m messages t).1 ht
      exact digestLazyHashes_eq_hashes_of_agree hagree hgood hmessages hrand hmem hroot hdig t
        hlazy fun input hinput hnot x hx ↦ (hcells input hinput hnot x hx).1)
    (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)
  rw [digestPublicQueries, hagree.parameter, hagree.seed]
  exact h

/-- **A digest position hit gives a public round at the honest digest position**, or a
randomizer position of a message of `m` at it, when no honest round enters a digest-shaped
cell: the honest and the public runs agree up to the first stopped round, which is the hit. -/
theorem exists_digestPublicRound_of_hit
    (hentry : ¬ DigestEntry θ (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0))
    (hhit : DigestPositionHit θ messages (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)) :
    (∃ x ∈ digestPublicRounds F p rslots dslots root messages, ∃ label,
        roundCapacity p.1 p.2.1 x = honestDigestPosition θ messages label) ∨
      ∃ message ∈ m, ∃ label,
        randomizerPosition θ message = honestDigestPosition θ messages label := by
  classical
  obtain ⟨input, hquery, hnot, capacity, hcapacity, label, hlabel⟩ := hhit
  rw [roundCapacities_eq_map_absorbInputs, List.mem_map] at hcapacity
  obtain ⟨x, hx, rfl⟩ := hcapacity
  have hlabel' : honestDigestPosition θ messages label = roundCapacity θ.1.1.1 θ.1.1.2.1 x :=
    hlabel.trans (congrArg Prod.snd (spongePerm_apply_round _ _ _))
  -- The honest list has a stopped query: the hit's.
  have hstop : stopAtDigest θ m messages (.inl input) = true :=
    (stopAtDigest_eq_true_iff θ m messages _).2 fun h ↦ (h.2 input rfl hnot x hx).2 label hlabel'
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, (queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)).find? (stopAtDigest θ m messages) =
        some t₀ := by
    cases hfind : (queries (decomposedTable θ.1.1).hashes
        (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)).find?
        (stopAtDigest θ m messages) with
    | none => exact absurd hstop (List.find?_eq_none.1 hfind _ hquery)
    | some t₀ => exact ⟨t₀, rfl⟩
  have hpublic :=
    (find?_digestPublicQueries F hθ hprf hagree hmessages hrand hmem hroot hdig).1.trans ht₀
  have hmem₀ : t₀ ∈ queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0) := List.mem_of_find?_eq_some ht₀
  have hstop₀ := (stopAtDigest_eq_true_iff θ m messages t₀).1 (List.find?_some ht₀)
  have hlazy₀ : LazyGoodQuery θ m t₀ := lazyGoodQuery F hθ hprf t₀ hmem₀
  -- `t₀` is a Keccak-256 query other than an attempt input with a stopped round.
  obtain ⟨input₀, rfl, hnot₀, x₀, hx₀, hstopx₀⟩ : ∃ input₀, t₀ = .inl input₀ ∧
      (∀ label, input₀ ≠ honestAttemptInput θ messages label) ∧
      ∃ x₀ ∈ absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input₀),
        DigestShaped x₀.1 ∨
          ∃ label, honestDigestPosition θ messages label = roundCapacity θ.1.1.1 θ.1.1.2.1 x₀ := by
    by_contra hex
    have hcontra : ∀ input₀, t₀ = .inl input₀ →
        (∀ label, input₀ ≠ honestAttemptInput θ messages label) →
        ∀ x₀ ∈ absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input₀),
          ¬ (DigestShaped x₀.1 ∨ ∃ label, honestDigestPosition θ messages label =
            roundCapacity θ.1.1.1 θ.1.1.2.1 x₀) :=
      fun input₀ h1 h2 x₀ hx₀ h3 ↦ hex ⟨input₀, h1, h2, x₀, hx₀, h3⟩
    refine hstop₀ ⟨?_, ?_⟩
    · refine digestLazyGoodQuery_of_lazyGoodQuery θ m messages hlazy₀
        fun input hinput hnot capacity hc label heq ↦ ?_
      rw [roundCapacities_eq_map_absorbInputs, List.mem_map] at hc
      obtain ⟨x, hx, rfl⟩ := hc
      exact hcontra input hinput hnot x hx
        (Or.inr ⟨label, heq.trans (congrArg Prod.snd (spongePerm_apply_round _ _ _))⟩)
    · intro input hinput hnot x hx
      exact ⟨fun hs ↦ hcontra input hinput hnot x hx (Or.inl hs),
        fun label heq ↦ hcontra input hinput hnot x hx (Or.inr ⟨label, heq⟩)⟩
  -- A randomizer input of `m`: its one round reads at the randomizer position.
  rcases hlazy₀ with ⟨message, hmessage, rfl⟩ | ⟨-, -, hin, hrounds⟩
  · refine Or.inr ⟨message, hmessage, ?_⟩
    have hone : absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst
        (randomizerHashInput (decomposedTable θ.1.1).prf (decomposedTable θ.1.1).parameter
          message)) =
        [(blockBits (padBlock padFirst (randomizerHashInput (decomposedTable θ.1.1).prf
          (decomposedTable θ.1.1).parameter message)), 0)] := by
      rw [blocks_of_lt _ _ (by rw [length_randomizerHashInput, hashBytes_eq]; decide),
        absorbInputs_cons, absorbInputs_nil, Prod.fst_zero, Prod.snd_zero, zero_add]
    rw [hone, List.mem_singleton] at hx₀
    subst hx₀
    rcases hstopx₀ with hshape | ⟨label, hlabel⟩
    · exact absurd hshape (not_digestShaped_randomizerCell _ _ _)
    · exact ⟨label, hlabel.symm⟩
  -- Otherwise the first stopped round is the same under the public permutation.
  refine Or.inl ?_
  have hstopx : stopRound θ messages x₀ = true := (stopRound_eq_true_iff θ messages x₀).2 hstopx₀
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, (absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0
      (blocks padFirst input₀)).find? (stopRound θ messages) = some x₁ := by
    cases hfind : (absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input₀)).find?
        (stopRound θ messages) with
    | none => exact absurd hstopx (List.find?_eq_none.1 hfind x₀ hx₀)
    | some x₁ => exact ⟨x₁, rfl⟩
  have hx₁mem : x₁ ∈ absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input₀) :=
    List.mem_of_find?_eq_some hx₁
  have hstop₁ := (stopRound_eq_true_iff θ messages x₁).1 (List.find?_some hx₁)
  have hrate₁ : x₁.1 ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input₀) := by
    rw [spongeTail, spongeTailFrom_eq_map, List.mem_map]
    exact ⟨x₁, hx₁mem, rfl⟩
  have hcapacity : ∀ x ∈ absorbInputs (spongePerm θ.1.1.1 θ.1.1.2.1) 0 (blocks padFirst input₀),
      roundCapacity θ.1.1.1 θ.1.1.2.1 x ∈
        roundCapacities θ.1.1.1 θ.1.1.2.1 0 (blocks padFirst input₀) := fun x hx ↦ by
    rw [roundCapacities_eq_map_absorbInputs, List.mem_map]
    exact ⟨x, hx, (congrArg Prod.snd (spongePerm_apply_round _ _ _)).symm⟩
  have hpublicx : (absorbInputs (spongePerm p.1 p.2.1) 0 (blocks padFirst input₀)).find?
      (stopRound θ messages) = some x₁ := by
    rw [hagree.inner]
    refine (find?_absorbInputs_eq_of_mem _ _ _ 0 _ fun x hx hp ↦ ?_).trans hx₁
    obtain ⟨hshape, hpos⟩ := (stopRound_eq_false_iff θ messages x).1 hp
    have hrate : x.1 ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input₀) := by
      rw [spongeTail, spongeTailFrom_eq_map, List.mem_map]
      exact ⟨x, hx, rfl⟩
    exact spongePerm_agree_at hagree (by rw [tablePrf_eq]; exact hin x.1 hrate) hshape
      (hrounds _ (hcapacity x hx)).1 (hrounds _ (hcapacity x hx)).2 hpos
  have hshape₁ : ¬ DigestShaped x₁.1 := fun h ↦ hentry ⟨input₀, hmem₀, x₁, hx₁mem, h⟩
  rcases hstop₁ with hshape | ⟨label₁, hlabel₁⟩
  · exact absurd hshape hshape₁
  refine ⟨x₁, mem_digestPublicRounds F (List.mem_of_find?_eq_some hpublic)
    (List.mem_of_find?_eq_some hpublicx), label₁, ?_⟩
  rw [hlabel₁, hagree.inner]
  exact roundCapacity_eq_of_keys_at _ _
    (hagree.capacityKeyIn _ (by rw [tablePrf_eq]; exact hin x₁.1 hrate₁) hshape₁)
    hagree.capacityKeyOut

end replay

end leanSphincs.Quantum

end
