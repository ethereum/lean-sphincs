module

public import Quantum.DigestEntryRounds
public import Quantum.HitPairs
public import Quantum.DigestGoodFraction

@[expose] public section

/-!
# Counting the digest entries

Slice S6 of `quantum-security/qrpm-design.md` (§3.4, §7.5), part 9. The assembly of
`Quantum/DigestGoodFraction.lean` leaves one event uncounted: a **digest entry**, a round of a
Keccak-256 call of the honest calls whose rate is a digest-shaped block (`DigestEntry`). This file
counts the tables with a digest entry by the exploration of `Quantum/ComputationFraction.lean`
(the chains first, then the rounds of the honest calls), with two new kinds of hit.

* **The first round of a call.** Its rate is the call's first block. A short honest input is
  padded elsewhere than a digest input, so its block is never digest-shaped
  (`not_digestShaped_padBlock_short`). A long honest input is the public key hash of a one-time
  key or the FORS roots hash, and its first block is digest-shaped only when its second and
  third payload digests are two fixed segments of the message context
  (`digests_of_digestShaped_take`); both are answers of earlier Keccak-256 calls of the honest
  calls (`Quantum/HonestSources.lean`), that is, the first `n` bytes of the images of two distinct
  explored rounds. So the first round gives **two hits in two constant targets**
  (`contextTarget`, `card_contextTarget_le`), counted by `card_hitsTwiceBefore_mul_le`.
* **A later round of a call.** Its rate is the image of the previous round plus the call's next
  block. When the previous round is a chain input, it is a bad round of `hitsBefore_of_bad_round`.
  Otherwise it was the first fresh round of some step, and the call it belongs to is a query of
  the honest calls under the permutation extending that step's history (the prefix agreement
  `exists_query_of_find?_roundsList_eq_some`): unless the call shares the round with another
  call, which gives a capacity collision (`collides_or_prefix_of_roundFrom_eq`,
  `hitsBefore_of_collides`) or two equal calls. So the image of the previous round lies in the
  **tail target** of the history (`tailTarget`): the states whose rate plus a block of a
  Keccak-256 query of the honest calls under the extending permutation is digest-shaped, at most
  `honestRounds · 2^720 · 2^512` states (`card_tailTarget_le`).
* **The count.** `entrySteps = chainSteps + honestRounds`, the steps explored;
  `hitsBefore_or_hitsTwiceBefore_of_entry`: a digest entry hits the entry target or twice the
  context targets before `entrySteps` steps, at any answering of the table's permutation and
  seed; `DigestEntryTable θ`, a digest entry of the honest calls at a slotted table;
  **`fraction_digestEntryTable_le`**: the tables with a digest entry of the honest calls are at
  most a `n' (n' + 1) / 2^511 + n' · honestRounds / 2^367 + n'² / 2^286` fraction,
  `n' = entrySteps`, lifted to the tables with randomizer and digest slots
  (`fraction_digestEntry_slots_le`), and **`fraction_notDigestGood_numeric`** instantiates the
  assembly with it.

**Status.** This file states no security bound: it counts tables. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The prefix agreement -/

/-- **The query holding the first round satisfying a predicate is made under both permutations**
when they agree off the predicate: the rounds before it are in the agreement. -/
theorem exists_query_of_find?_roundsList_eq_some (φ φ' : Equiv.Perm SpongeState)
    (p : SpongeState → Bool) (hp : ∀ x, p x = false → φ' x = φ x) {α : Type}
    (computation : OracleComp SchemeHashSpec α) {x : SpongeState}
    (h : (roundsList φ computation).find? p = some x) :
    ∃ t ∈ queries (viewHashes φ) computation,
      t ∈ queries (viewHashes φ') computation ∧ x ∈ roundsOf φ t := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
    rw [roundsList_pure, List.find?_nil] at h
    exact absurd h (Option.some_ne_none _).symm
  | query_bind t next ih =>
    rw [roundsList_query_bind, List.find?_append] at h
    cases hfind : (roundsOf φ t).find? p with
    | some y =>
      rw [hfind, Option.some_or, Option.some_inj] at h
      subst h
      exact ⟨t, by rw [queries_query_bind]; exact List.mem_cons_self .., by
        rw [queries_query_bind]; exact List.mem_cons_self .., List.mem_of_find?_eq_some hfind⟩
    | none =>
      rw [hfind, Option.none_or] at h
      have hall : ∀ x ∈ roundsOf φ t, φ' x = φ x := fun x hx ↦
        hp x (Bool.eq_false_iff.2 (List.find?_eq_none.1 hfind x hx))
      have hanswer := viewHashes_eq_of_agree φ φ' t hall
      obtain ⟨t', ht', ht'', hx⟩ := ih _ h
      refine ⟨t', ?_, ?_, hx⟩
      · rw [queries_query_bind]
        exact List.mem_cons_of_mem _ ht'
      · rw [queries_query_bind, hanswer]
        exact List.mem_cons_of_mem _ ht''

/-- **The steps of the exploration**: the chain steps, then at most `honestRounds` rounds of the
honest calls. (A constant: no unification ever evaluates `honestRounds`.) -/
noncomputable def entrySteps : ℕ := chainSteps + honestRounds

/-! ## The targets -/

/-- **A context target**: the states whose image's hash value (the first `n` rate bytes) has a
given byte string. -/
noncomputable def contextTarget (bytes : List UInt8) : Finset SpongeState :=
  univ.filter fun z ↦ bytesLE hashBytes (rateDigest z.1) = bytes

/-- The bound on a context target, `2^944 · 2^512`. -/
def contextBound : ℕ := 2 ^ 944 * 2 ^ capacityBits

/-- **A context target holds at most `2^944 · 2^512` states**: at most one digest has the bytes,
and each digest is the hash value of `2^944` rates. -/
theorem card_contextTarget_le (bytes : List UInt8) : #(contextTarget bytes) ≤ contextBound := by
  by_cases h : ∃ digest : Digest, bytesLE hashBytes digest = bytes
  · obtain ⟨digest, rfl⟩ := h
    have hfilter : contextTarget (bytesLE hashBytes digest) =
        univ.filter fun z : SpongeState ↦ rateDigest z.1 = digest :=
      filter_congr fun z _ ↦ ⟨fun h ↦ bytesLE_injective h, fun h ↦ by rw [h]⟩
    rw [hfilter, card_filter_fst_pair_eq (fun z : SpongeState ↦ rateDigest z.1 = digest)
      (fun rate ↦ rateDigest rate = digest) fun _ ↦ Iff.rfl, card_fiber_rateDigest digest,
      card_capacityBits, contextBound]
  · have hempty : contextTarget bytes = ∅ := by
      rw [contextTarget, filter_eq_empty_iff]
      intro z _ hz
      exact h ⟨_, hz⟩
    rw [hempty, card_empty]
    exact Nat.zero_le _

/-- The number of digest inputs, `2^720`. -/
def digestInputCount : ℕ := 2 ^ 720

theorem card_digestInputs :
    Fintype.card (PublicParameter × Digest × Message × Randomness) = digestInputCount := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_bitVec,
    Fintype.card_bitVec, Fintype.card_bitVec, ← pow_add, ← pow_add, ← pow_add, digestInputCount]
  congr 1
  rw [publicParameterBits, messageBits, digestBits, hashBytes_eq]

/-- The bound on the states whose rate plus a block is digest-shaped, `2^720 · 2^512`. -/
def tailBound : ℕ := digestInputCount * 2 ^ capacityBits

/-- The blocks of a query: those of a Keccak-256 input, none for a SHAKE256 call. -/
def keccakBlocks : SchemeHashSpec.Domain → List RateBits
  | .inl input => blocks padFirst input
  | .inr _ => []

/-- **The tail target of a history**: the states whose rate plus a block of a Keccak-256 query of
the honest calls, under the permutation extending the history, is digest-shaped. -/
noncomputable def tailTarget (seed : MasterSeed) (history : List (SpongeState × SpongeState)) :
    Finset SpongeState :=
  open scoped Classical in
  (queries (viewHashes (extending history)) (honestCallsOf seed)).toFinset.biUnion fun t ↦
    (keccakBlocks t).toFinset.biUnion fun block ↦ univ.filter fun z ↦ DigestShaped (z.1 + block)

/-- **The entry target**: the chain target with the tail target. (Made irreducible below:
unfolding it in a unification would unfold the honest calls.) -/
noncomputable def entryTarget (seed : MasterSeed) (history : List (SpongeState × SpongeState)) :
    Finset SpongeState :=
  chainTarget history ∪ tailTarget seed history

theorem entryTarget_eq (seed : MasterSeed) (history : List (SpongeState × SpongeState)) :
    entryTarget seed history = chainTarget history ∪ tailTarget seed history :=
  rfl

attribute [irreducible] entryTarget

open scoped Classical in
/-- A state whose rate plus a block of a Keccak-256 query of the honest calls under the extending
permutation is digest-shaped is in the tail target. -/
theorem mem_tailTarget (seed : MasterSeed) (history : List (SpongeState × SpongeState))
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (viewHashes (extending history)) (honestCallsOf seed)) {block : RateBits}
    (hblock : block ∈ keccakBlocks t) {z : SpongeState} (hz : DigestShaped (z.1 + block)) :
    z ∈ tailTarget seed history := by
  rw [tailTarget, mem_biUnion]
  refine ⟨t, List.mem_toFinset.2 ht, ?_⟩
  rw [mem_biUnion]
  refine ⟨block, List.mem_toFinset.2 hblock, ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  exact hz

theorem chainTarget_subset_entryTarget (seed : MasterSeed)
    (history : List (SpongeState × SpongeState)) :
    chainTarget history ⊆ entryTarget seed history := by
  rw [entryTarget_eq]
  exact subset_union_left

/-- The digest input of a parameter, root, message and randomness, as a sponge state with a
capacity, minus a block. -/
def digestWitness (block : RateBits)
    (q : (PublicParameter × Digest × Message × Randomness) × CapacityBits) : SpongeState :=
  (blockBits (padBlock padFirst (messageDigestInput q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)) - block,
    q.2)

theorem digestWitness_apply (block : RateBits) (parameter : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) (capacity : CapacityBits) :
    digestWitness block ((parameter, root, message, randomness), capacity) =
      (blockBits (padBlock padFirst (messageDigestInput parameter root message randomness)) - block,
        capacity) :=
  rfl

open scoped Classical in
/-- The states whose rate plus a block is digest-shaped are at most the digest inputs times the
capacities: every one is the image of a digest input and its capacity. -/
theorem card_filter_digestShaped_add_le (block : RateBits) :
    #(univ.filter fun z : SpongeState ↦ DigestShaped (z.1 + block)) ≤ tailBound := by
  have hcard : Fintype.card ((PublicParameter × Digest × Message × Randomness) × CapacityBits) =
      tailBound := by
    rw [Fintype.card_prod, card_digestInputs, card_capacityBits, tailBound]
  have hsub : (univ.filter fun z : SpongeState ↦ DigestShaped (z.1 + block)) ⊆
      univ.image (digestWitness block) := by
    rw [subset_iff]
    simp only [mem_filter, mem_univ, true_and, mem_image]
    rintro ⟨stateRate, stateCapacity⟩ ⟨parameter, root, message, randomness, hshape⟩
    dsimp only at hshape
    have hrate : stateRate =
        blockBits (padBlock padFirst (messageDigestInput parameter root message randomness)) -
          block :=
      eq_sub_of_add_eq hshape
    subst hrate
    exact ⟨((parameter, root, message, randomness), stateCapacity),
      digestWitness_apply block parameter root message randomness stateCapacity⟩
  refine (card_le_card hsub).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ, hcard]

/-- A sum over the distinct members of a list is at most the sum over the list. -/
theorem sum_toFinset_le_sum_map {α : Type} [DecidableEq α] (f : α → ℕ) :
    ∀ l : List α, ∑ a ∈ l.toFinset, f a ≤ (l.map f).sum
  | [] => le_rfl
  | a :: l => by
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      exact (sum_toFinset_le_sum_map f l).trans (Nat.le_add_left _ _)
    · rw [sum_insert h]
      exact Nat.add_le_add_left (sum_toFinset_le_sum_map f l) _

/-- The blocks of the Keccak-256 queries of the honest calls under any permutation number at
most the rounds, hence at most `honestRounds`. -/
theorem sum_length_keccakBlocks_le (ψ : Equiv.Perm SpongeState) (seed : MasterSeed) :
    ((queries (viewHashes ψ) (honestCallsOf seed)).map fun t ↦ (keccakBlocks t).length).sum ≤
      honestRounds := by
  have hle : ((queries (viewHashes ψ) (honestCallsOf seed)).map
      fun t ↦ (keccakBlocks t).length).sum ≤
      ((queries (viewHashes ψ) (honestCallsOf seed)).map fun t ↦ (roundsOf ψ t).length).sum := by
    refine List.sum_le_sum fun t _ ↦ ?_
    cases t with
    | inl input =>
      rw [keccakBlocks, roundsOf_inl, absorbInputs_length]
    | inr pair => exact Nat.zero_le _
  refine hle.trans ?_
  rw [← List.length_flatMap]
  -- Any permutation is the decomposed permutation of some table at any keys.
  obtain ⟨keys⟩ : Nonempty (SpongeKeys RateBits CapacityBits) := inferInstance
  obtain ⟨slots⟩ : Nonempty DerivationSlots := inferInstance
  have hψ : ψ = spongePerm keys ((spongePermEquivOfKeys keys).symm ψ) := by
    rw [← spongePermEquivOfKeys_apply, Equiv.apply_symm_apply]
  have h := boundedComputations_honest.rounds ((keys, (spongePermEquivOfKeys keys).symm ψ, seed),
    slots)
  rw [← hψ] at h
  exact h

open scoped Classical in
/-- **The tail target holds at most `honestRounds · 2^720 · 2^512` states.** -/
theorem card_tailTarget_le (seed : MasterSeed) (history : List (SpongeState × SpongeState)) :
    #(tailTarget seed history) ≤ honestRounds * tailBound := by
  rw [tailTarget]
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum fun t _ ↦ card_biUnion_le.trans
    (sum_le_sum fun block _ ↦ card_filter_digestShaped_add_le block)).trans ?_
  rw [sum_congr rfl fun t _ ↦ (sum_const _).trans (smul_eq_mul _ _), ← sum_mul]
  refine Nat.mul_le_mul_right _ ?_
  refine (sum_le_sum fun t _ ↦ List.toFinset_card_le (keccakBlocks t)).trans ?_
  exact (sum_toFinset_le_sum_map _ _).trans (sum_length_keccakBlocks_le _ seed)

/-- The bound on the entry targets of the histories shorter than `entrySteps`. -/
noncomputable def entryBound : ℕ := (entrySteps + 1) * 2 ^ rateBits + honestRounds * tailBound

open scoped Classical in
/-- **The entry target of a history shorter than `entrySteps` holds at most `entryBound`
states.** -/
theorem card_entryTarget_le (seed : MasterSeed) (history : List (SpongeState × SpongeState))
    (hlength : history.length < entrySteps) : #(entryTarget seed history) ≤ entryBound := by
  rw [entryTarget_eq]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_tailTarget_le seed history))
  have h := card_chainTarget_le history
  rw [card_rateBits] at h
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

/-! ## The hits -/

theorem hitsBefore_mono {next : List (SpongeState × SpongeState) → SpongeState}
    {target target' : List (SpongeState × SpongeState) → Finset SpongeState}
    (htarget : ∀ history, target history ⊆ target' history) (n n' : ℕ) (hn : n ≤ n')
    {π : Equiv.Perm SpongeState} (h : HitsBefore next target n π) :
    HitsBefore next target' n' π := by
  obtain ⟨t, ht, hfresh, hmem⟩ := h
  exact ⟨t, lt_of_lt_of_le ht hn, hfresh, htarget _ hmem⟩

section exploration

variable (seed : MasterSeed) (φ : Equiv.Perm SpongeState)

/-- Every round of the honest calls is explored before `entrySteps` steps. -/
theorem mem_inputs_explore_of_mem_roundsList {x : SpongeState}
    (hx : x ∈ roundsList φ (honestCallsOf seed))
    (hN : (roundsList φ (honestCallsOf seed)).length ≤ honestRounds) :
    x ∈ inputs (explore (honestNext seed (honestCallsOf seed)) φ entrySteps) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hx
  refine mem_inputs_explore_of_le (honestNext seed (honestCallsOf seed)) φ
    (s := chainSteps + (roundsList φ (honestCallsOf seed)).length) (t := entrySteps)
    (Nat.add_le_add_left hN _) ?_
  exact getElem_roundsList_mem_inputs seed (honestCallsOf seed) φ _ r hr hr

/-- **A collision among rounds of the honest calls hits** the entry target. -/
theorem hitsBefore_of_collides {R : SpongeState → Prop}
    (hR : ∀ u, R u → u ∈ roundsList φ (honestCallsOf seed))
    (hN : (roundsList φ (honestCallsOf seed)).length ≤ honestRounds) (h : Collides φ R) :
    HitsBefore (honestNext seed (honestCallsOf seed)) (entryTarget seed) entrySteps φ := by
  rcases h with ⟨u, hu, hzero⟩ | ⟨u, v, hu, hv, hne, heq⟩
  · have hu' := mem_inputs_explore_of_mem_roundsList seed φ (hR u hu) hN
    exact hitsBefore_of_capacity_zero (honestNext seed (honestCallsOf seed)) φ (entryTarget seed)
      (chainTarget_subset_entryTarget seed) hu' hzero
  · have hu' := mem_inputs_explore_of_mem_roundsList seed φ (hR u hu) hN
    have hv' := mem_inputs_explore_of_mem_roundsList seed φ (hR v hv) hN
    exact hitsBefore_of_capacity_eq (honestNext seed (honestCallsOf seed)) φ (entryTarget seed)
      (chainTarget_subset_entryTarget seed) hne hu' hv' heq

/-- A round of a Keccak-256 query of the honest calls that is a chain input hits: its image's
capacity is a chain output's. -/
theorem hitsBefore_of_mem_chainInputs {input : HashInput}
    (hquery : .inl input ∈ queries (viewHashes φ) (honestCallsOf seed))
    (hfirst : ∀ domain, (blocks padFirst input).getD 0 0 ≠
      stagedCell (chainParameter φ seed) domain seed)
    (hN : (roundsList φ (honestCallsOf seed)).length ≤ honestRounds) {y : SpongeState}
    (hy : y ∈ absorbInputs φ 0 (blocks padFirst input))
    (hchain : y ∈ inputs (explore (chainNext seed) φ chainSteps)) :
    HitsBefore (honestNext seed (honestCallsOf seed)) (entryTarget seed) entrySteps φ := by
  obtain ⟨s, hs, rfl⟩ := (mem_inputs_explore_chainNext φ seed chainSteps).1 hchain
  refine hitsBefore_mono (chainTarget_subset_entryTarget seed)
    (chainSteps + (roundsList φ (honestCallsOf seed)).length) entrySteps
    (Nat.add_le_add_left hN _) ?_
  exact hitsBefore_of_bad_round seed (honestCallsOf seed) φ hquery hfirst _ 0 (Or.inl ⟨rfl, rfl⟩)
    (fun x hx ↦ mem_roundsList_of_mem _ hquery hx) _ hy (Or.inr ⟨s, hs, rfl⟩)

/-- The permutation extending a history agrees with the explored permutation on its inputs. -/
theorem extending_explore_eq (next : List (SpongeState × SpongeState) → SpongeState) (t : ℕ)
    {x : SpongeState} (hx : x ∈ inputs (explore next φ t)) :
    extending (explore next φ t) x = φ x := by
  have hex : ∃ π : Equiv.Perm SpongeState, ∀ pair ∈ explore next φ t, π pair.1 = pair.2 :=
    ⟨φ, fun pair h ↦ (snd_eq_of_mem_explore next φ t pair h).symm⟩
  obtain ⟨pair, hpair, rfl⟩ := mem_inputs.1 hx
  rw [extending_spec hex pair hpair, snd_eq_of_mem_explore next φ t pair hpair]

/-- **A fresh round of the honest calls, explored at a computation step, is the first fresh
round of its history**, and the query holding it is made under the extending permutation. -/
theorem exists_query_of_fresh {s : ℕ} (hs : chainSteps ≤ s) {y : SpongeState}
    (hy : y ∈ roundsList φ (honestCallsOf seed))
    (hfresh : y ∉ inputs (explore (honestNext seed (honestCallsOf seed)) φ s))
    (hnext : honestNext seed (honestCallsOf seed)
      (explore (honestNext seed (honestCallsOf seed)) φ s) = y) :
    ∃ t ∈ queries (viewHashes φ) (honestCallsOf seed),
      t ∈ queries (viewHashes (extending (explore (honestNext seed (honestCallsOf seed)) φ s)))
        (honestCallsOf seed) ∧ y ∈ roundsOf φ t := by
  set history := explore (honestNext seed (honestCallsOf seed)) φ s with hhistory
  rw [honestNext_explore_of_ge seed (honestCallsOf seed) φ hs] at hnext
  have hfind : (roundsList φ (honestCallsOf seed)).find? (notInputOf history) = some y := by
    cases hf : firstFresh φ (honestCallsOf seed) history with
    | none =>
      exfalso
      rw [firstFresh] at hf
      exact hfresh ((notInputOf_eq_false_iff _ _).1
        (Bool.eq_false_iff.2 (List.find?_eq_none.1 hf y hy)))
    | some y' =>
      rw [← hhistory, hf, Option.getD_some] at hnext
      rw [firstFresh] at hf
      rw [hf, hnext]
  exact exists_query_of_find?_roundsList_eq_some φ _ (notInputOf history)
    (fun x hx ↦ extending_explore_eq φ _ s ((notInputOf_eq_false_iff _ _).1 hx)) _ hfind

end exploration

/-! ## The digest entries of the honest calls -/

/-- A long honest input that shares its first block with the honest input of a long domain is
that input. -/
theorem eq_of_long_first_block_eq' (L : SeededHashes) {parameter parameter' : PublicParameter}
    {domain domain' : HashDomain} (hdomain : LongDomain domain) (hdomain' : LongDomain domain')
    (hlong : rate ≤ (tweakableHashInput parameter domain (L.longPayload domain)).length)
    (h : (blocks padFirst (tweakableHashInput parameter domain (L.longPayload domain))).getD 0 0 =
      (blocks padFirst (tweakableHashInput parameter' domain' (L.longPayload domain'))).getD 0 0) :
    tweakableHashInput parameter domain (L.longPayload domain) =
      tweakableHashInput parameter' domain' (L.longPayload domain') := by
  by_cases hlong' : rate ≤ (tweakableHashInput parameter' domain' (L.longPayload domain')).length
  · exact eq_of_long_first_block_eq L hdomain hdomain' hlong hlong' h
  · exfalso
    have hshort := not_le.1 hlong'
    obtain ⟨block, rest, hblocks⟩ := blocks_of_le padFirst _ hlong
    rw [hblocks, blocks_of_lt padFirst _ hshort, List.getD_cons_zero, List.getD_cons_zero] at h
    have htake := blockBits_injective_of_length
      (by rw [List.length_take]; exact Nat.min_eq_left hlong) (length_padBlock _ _ hshort) h
    have h40 := congrArg (List.take 40) htake
    rw [List.take_take, Nat.min_eq_left (by decide), take_tweakableHashInput,
      padBlock_eq_append _ _ hshort, List.take_append_of_le_length (by
        rw [length_tweakableHashInput, hashBytes_eq]; omega),
      take_tweakableHashInput] at h40
    obtain ⟨hparameter, htweak⟩ := List.append_inj h40 (by
      rw [length_bytesLE_parameter, length_bytesLE_parameter])
    obtain rfl := bytesLE_injective hparameter
    obtain rfl := hdomain.eq_of_tweakBytes_eq hdomain' htweak
    exact absurd hlong hlong'

/-- A short honest input has not the length of a digest input. -/
theorem SeededHashes.ShortInput.length_ne {parameter : PublicParameter} {input : HashInput}
    (h : SeededHashes.ShortInput parameter input) : input.length ≠ 132 := by
  obtain ⟨domain, payload, -, hpayload, -, rfl⟩ := h
  rw [length_tweakableHashInput, hashBytes_eq]
  rw [hashBytes_eq] at hpayload
  omega

theorem three_le_of_long (len : ℕ) (h : 136 ≤ 18 + 22 + len * 18) : 3 ≤ len := by omega

theorem length_ne_of_long_payload (len : ℕ) : 18 + 22 + len * 18 ≠ 132 := by omega

/-- The honest payload at a long domain holds at least three digests when its input is long. -/
theorem three_le_length_longDigests (L : SeededHashes) {parameter : PublicParameter}
    {domain : HashDomain}
    (hlong : rate ≤ (tweakableHashInput parameter domain (L.longPayload domain)).length) :
    3 ≤ (L.longDigests domain).length := by
  rw [length_tweakableHashInput, SeededHashes.length_longPayload, hashBytes_eq] at hlong
  have hrate : rate = 136 := rfl
  rw [hrate] at hlong
  exact three_le_of_long _ hlong

/-- The honest input of a long domain has not the length of a digest input. -/
theorem length_long_ne (L : SeededHashes) (parameter : PublicParameter) (domain : HashDomain) :
    (tweakableHashInput parameter domain (L.longPayload domain)).length ≠ 132 := by
  rw [length_tweakableHashInput, SeededHashes.length_longPayload, hashBytes_eq]
  exact length_ne_of_long_payload _

section entry

variable (seed : MasterSeed) (φ : Equiv.Perm SpongeState) (L : SeededHashes)
  (hL : L.hashes = viewHashes φ) (hseed : L.seed = seed)
  (hparameter : L.parameter = chainParameter φ seed)
  (hN : (roundsList φ (honestCallsOf seed)).length ≤ honestRounds)
  (hfirst : ∀ input, .inl input ∈ queries (viewHashes φ) (honestCallsOf seed) →
    ∀ domain, (blocks padFirst input).getD 0 0 ≠ stagedCell (chainParameter φ seed) domain seed)
include hL hseed hparameter hN hfirst

/-- **A digest entry hits**: the entry target once, or the two context targets. -/
theorem hitsBefore_or_hitsTwiceBefore_of_entry {input : HashInput}
    (hquery : .inl input ∈ queries (viewHashes φ) (honestCallsOf seed)) {x : SpongeState}
    (hx : x ∈ absorbInputs φ 0 (blocks padFirst input)) (hshape : DigestShaped x.1) :
    HitsBefore (honestNext seed (honestCallsOf seed)) (entryTarget seed) entrySteps φ ∨
      HitsTwiceBefore (honestNext seed (honestCallsOf seed))
        (fun _ ↦ contextTarget contextBytes₁) (fun _ ↦ contextTarget contextBytes₂)
        entrySteps φ := by
  have hquery' : .inl input ∈ queries L.hashes (honestCallsOf L.seed) := by
    rw [hL, hseed]
    exact hquery
  have hcases := L.keccak_cases_honestCallsOf hquery'
  -- The round is the `k`-th of the call.
  obtain ⟨k, hk, rfl⟩ := (mem_absorbInputs_iff φ 0 _).1 hx
  -- A short input: its one block is not digest-shaped.
  have hshort_case : ∀ {input' : HashInput}, input'.length < rate → input'.length ≠ 132 →
      ∀ x ∈ absorbInputs φ 0 (blocks padFirst input'), ¬ DigestShaped x.1 := by
    intro input' hlength hne x hx
    rw [blocks_of_lt padFirst _ hlength, absorbInputs_cons, absorbInputs_nil,
      List.mem_singleton] at hx
    rw [hx]
    simp only [Prod.fst_zero, zero_add]
    exact not_digestShaped_padBlock_short hlength hne
  rcases hcases with hshort | ⟨domain, hdomain, hinput, hdigests⟩
  · exfalso
    obtain ⟨-, -, -, -, hlength, -⟩ := id hshort
    exact hshort_case hlength hshort.length_ne _ hx hshape
  by_cases hlong : rate ≤ input.length
  swap
  · exfalso
    refine hshort_case (not_le.1 hlong) ?_ _ hx hshape
    rw [hinput]
    exact length_long_ne L _ _
  rw [hinput] at hlong
  obtain ⟨block, rest, hblocks⟩ := blocks_of_le padFirst _ hlong
  cases k with
  | zero =>
    -- The first round: its rate is the first block, so two payload digests are context segments.
    right
    have hrate : (roundFrom φ 0 (blocks padFirst input) 0).1 = blockBits (input.take rate) := by
      rw [hinput, hblocks]
      simp only [roundFrom, Prod.fst_zero, zero_add, List.getD_cons_zero]
    rw [hrate, hinput] at hshape
    obtain ⟨g₁, hg₁, g₂, hg₂, hbytes₁, hbytes₂⟩ := digests_of_digestShaped_take L.parameter domain
      (three_le_length_longDigests L hlong) hlong hshape
    -- Each digest is the image of the last round of an earlier call.
    have hproducer : ∀ g ∈ L.longDigests domain, ∃ y ∈ roundsList φ (honestCallsOf seed),
        bytesLE hashBytes (rateDigest (φ y).1) = bytesLE hashBytes g := by
      intro g hg
      obtain ⟨input', hquery'', hg'⟩ := L.exists_of_mem_answers (hdigests g hg)
      rw [hL, hseed] at hquery''
      have hvalue : L.keccakValue input' =
          rateOutput hashOutputBits (by decide) (spongeOutput φ (blocks padFirst input')) := by
        rw [SeededHashes.keccakValue, hL]
        rfl
      have hne : blocks padFirst input' ≠ [] := by
        intro hnil
        have := length_blocks padFirst input'
        rw [hnil] at this
        exact absurd this.symm (Nat.succ_ne_zero _)
      refine ⟨roundFrom φ 0 (blocks padFirst input') ((blocks padFirst input').length - 1),
        mem_roundsList_of_mem φ hquery'' (roundFrom_mem_absorbInputs φ 0 _ (by
          have := List.length_pos_iff.2 hne
          omega)), ?_⟩
      rw [hg', hvalue, truncateHash_rateOutput]
      congr 2
      rw [spongeOutput, absorbBlocks, absorbFrom_eq_apply_roundFrom φ 0 _ hne]
    obtain ⟨y₁, hy₁, hbytes₁'⟩ := hproducer g₁ hg₁
    obtain ⟨y₂, hy₂, hbytes₂'⟩ := hproducer g₂ hg₂
    rw [hbytes₁] at hbytes₁'
    rw [hbytes₂] at hbytes₂'
    have hne : y₁ ≠ y₂ := by
      rintro rfl
      exact contextBytes_ne (hbytes₁'.symm.trans hbytes₂')
    have hy₁' := mem_inputs_explore_of_mem_roundsList seed φ hy₁ hN
    have hy₂' := mem_inputs_explore_of_mem_roundsList seed φ hy₂ hN
    obtain ⟨s₁, hs₁, hfresh₁, hnext₁⟩ := exists_fresh_step_of_mem_inputs
      (honestNext seed (honestCallsOf seed)) φ hy₁'
    obtain ⟨s₂, hs₂, hfresh₂, hnext₂⟩ := exists_fresh_step_of_mem_inputs
      (honestNext seed (honestCallsOf seed)) φ hy₂'
    refine ⟨s₁, hs₁, s₂, hs₂, fun h ↦ hne (hnext₁.symm.trans (h ▸ hnext₂)), ?_, ?_⟩
    · rw [HitsAt, hnext₁]
      refine ⟨hfresh₁, ?_⟩
      simp only [contextTarget, mem_filter, mem_univ, true_and]
      exact hbytes₁'
    · rw [HitsAt, hnext₂]
      refine ⟨hfresh₂, ?_⟩
      simp only [contextTarget, mem_filter, mem_univ, true_and]
      exact hbytes₂'
  | succ j =>
    -- A later round: the image of the previous round plus the next block.
    left
    set y := roundFrom φ 0 (blocks padFirst input) j with hy
    have hj : j < (blocks padFirst input).length := Nat.lt_of_succ_lt hk
    have hymem : y ∈ absorbInputs φ 0 (blocks padFirst input) :=
      roundFrom_mem_absorbInputs φ 0 _ hj
    have hyround : y ∈ roundsList φ (honestCallsOf seed) := mem_roundsList_of_mem φ hquery hymem
    have hshape' : DigestShaped ((φ y).1 + (blocks padFirst input).getD (j + 1) 0) := hshape
    by_cases hchain : y ∈ inputs (explore (chainNext seed) φ chainSteps)
    · exact hitsBefore_of_mem_chainInputs seed φ hquery (hfirst input hquery) hN hymem hchain
    -- The previous round was fresh at a computation step.
    have hyround' := mem_inputs_explore_of_mem_roundsList seed φ hyround hN
    obtain ⟨s, hs, hfresh, hnext⟩ := exists_fresh_step_of_mem_inputs
      (honestNext seed (honestCallsOf seed)) φ hyround'
    have hs' : chainSteps ≤ s := by
      by_contra hlt
      have hlt' := not_le.1 hlt
      refine hchain ?_
      rw [← explore_honestNext_le seed (honestCallsOf seed) φ chainSteps le_rfl]
      refine mem_inputs_explore_of_le (honestNext seed (honestCallsOf seed)) φ
        (s := s + 1) (t := chainSteps) hlt' ?_
      rw [mem_inputs_explore_succ]
      exact Or.inr hnext.symm
    obtain ⟨t, ht, ht', hyt⟩ := exists_query_of_fresh seed φ hs' hyround hfresh hnext
    -- The call holding the fresh round is the call, or shares the round with it.
    have hblock_mem : (blocks padFirst input).getD (j + 1) 0 ∈ blocks padFirst input := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem _
    have htail : ∀ t' ∈ queries (viewHashes (extending (explore (honestNext seed
        (honestCallsOf seed)) φ s))) (honestCallsOf seed),
        (blocks padFirst input).getD (j + 1) 0 ∈ keccakBlocks t' →
        HitsBefore (honestNext seed (honestCallsOf seed)) (entryTarget seed) entrySteps φ := by
      intro t' ht'' hblock
      refine ⟨s, hs, ?_⟩
      rw [HitsAt, hnext]
      refine ⟨hfresh, ?_⟩
      rw [entryTarget_eq, mem_union]
      exact Or.inr (mem_tailTarget seed _ ht'' hblock hshape')
    cases t with
    | inl input' =>
      rw [roundsOf_inl] at hyt
      obtain ⟨j', hj', hyj'⟩ := (mem_absorbInputs_iff φ 0 _).1 hyt
      rcases collides_or_prefix_of_roundFrom_eq φ (blocks padFirst input) (blocks padFirst input')
          j j' hj hj' (hy.symm.trans hyj') with hcollides | ⟨-, hprefix⟩
      · refine hitsBefore_of_collides seed φ ?_ hN hcollides
        intro u hu
        rcases hu with hu | hu
        · exact mem_roundsList_of_mem φ hquery hu
        · exact mem_roundsList_of_mem φ ht hu
      · have hfirst' := hprefix 0 (Nat.zero_le _)
        have hquery'' : .inl input' ∈ queries L.hashes (honestCallsOf L.seed) := by
          rw [hL, hseed]
          exact ht
        rcases L.keccak_cases_honestCallsOf hquery'' with hshort' | ⟨domain', hdomain', rfl, -⟩
        · exfalso
          obtain ⟨domain', payload', hdomain', -, hlength', rfl⟩ := hshort'
          rw [hinput] at hfirst'
          exact not_long_short_first_block_eq hdomain hdomain' hlong hlength' hfirst'
        · have heq : input = tweakableHashInput L.parameter domain' (L.longPayload domain') := by
            rw [hinput]
            rw [hinput] at hfirst'
            exact eq_of_long_first_block_eq' L hdomain hdomain' hlong hfirst'
          refine htail (.inl input) ?_ hblock_mem
          rw [heq]
          exact ht'
    | inr pair =>
      obtain ⟨input'', read⟩ := pair
      rw [roundsOf_inr] at hyt
      obtain ⟨j', hj', hyj'⟩ := (mem_absorbInputs_iff φ 0 _).1 hyt
      rcases collides_or_prefix_of_roundFrom_eq φ (blocks padFirst input) _ j j' hj hj'
          (hy.symm.trans hyj') with hcollides | ⟨-, hprefix⟩
      · refine hitsBefore_of_collides seed φ ?_ hN hcollides
        intro u hu
        rcases hu with hu | hu
        · exact mem_roundsList_of_mem φ hquery hu
        · exact mem_roundsList_of_mem φ ht hu
      · exfalso
        have hfirst' := hprefix 0 (Nat.zero_le _)
        have hquery'' : .inr (input'', read) ∈ queries L.hashes (honestCallsOf L.seed) := by
          rw [hL, hseed]
          exact ht
        obtain ⟨domain'', hstaged⟩ := L.shake_first_block_honestCallsOf hquery''
        rw [hparameter, hseed] at hstaged
        exact hfirst input hquery domain'' (hfirst'.trans hstaged)

end entry

/-- **A digest entry of the honest calls at a slotted table**: a Keccak-256 call of the honest
calls, under the table's permutation, has a round whose rate is a digest-shaped block. -/
def DigestEntryTable (θ : SlottedTable) : Prop :=
  ∃ input, .inl input ∈ queries (viewHashes (spongePerm θ.1.1 θ.1.2.1)) (honestCallsOf θ.1.2.2) ∧
    ∃ x ∈ absorbInputs (spongePerm θ.1.1 θ.1.2.1) 0 (blocks padFirst input), DigestShaped x.1

/-- **The honest table of a slotted table, as an answering.** -/
def honestAnswering (θ : SlottedTable) : SeededHashes := (decomposedTable θ.1).toSeededHashes

theorem honestAnswering_hashes (θ : SlottedTable) :
    (honestAnswering θ).hashes = viewHashes (spongePerm θ.1.1 θ.1.2.1) :=
  hashes_decomposedTable θ

/-- **A digest entry at a slotted table hits**: the entry target once, or the two context
targets. -/
theorem hitsBefore_or_hitsTwiceBefore_of_digestEntryTable (θ : SlottedTable)
    (h : DigestEntryTable θ) :
    HitsBefore (honestNext θ.1.2.2 (honestCallsOf θ.1.2.2)) (entryTarget θ.1.2.2) entrySteps
        (spongePerm θ.1.1 θ.1.2.1) ∨
      HitsTwiceBefore (honestNext θ.1.2.2 (honestCallsOf θ.1.2.2))
        (fun _ ↦ contextTarget contextBytes₁) (fun _ ↦ contextTarget contextBytes₂) entrySteps
        (spongePerm θ.1.1 θ.1.2.1) := by
  obtain ⟨input, hquery, x, hx, hshape⟩ := h
  exact hitsBefore_or_hitsTwiceBefore_of_entry θ.1.2.2 (spongePerm θ.1.1 θ.1.2.1)
    (honestAnswering θ) (honestAnswering_hashes θ) rfl (chainParameter_decomposedTable θ).symm
    (boundedComputations_honest.rounds θ)
    (fun input hq domain ↦ by
      rw [chainParameter_decomposedTable]
      exact noStagedFirstBlockAt_honest θ input hq domain)
    hquery hx hshape

/-! ## The count -/

open scoped Classical in
/-- **Bad tables are counted by bad permutations at a seed**, for any predicate on the seed and
the permutation (`card_filter_le_sum_card_hitsBefore` for an arbitrary predicate). -/
theorem card_filter_le_sum_card_perm (Bad : SlottedTable → Prop) [DecidablePred Bad]
    (Bad' : MasterSeed → Equiv.Perm SpongeState → Prop)
    (h : ∀ θ, Bad θ → Bad' θ.1.2.2 (spongePerm θ.1.1 θ.1.2.1)) :
    #(univ.filter Bad) ≤
      Fintype.card DerivationSlots *
        (Fintype.card (SpongeKeys RateBits CapacityBits) *
          ∑ seed, #(univ.filter fun φ : Equiv.Perm SpongeState ↦ Bad' seed φ)) := by
  have hsub : #(univ.filter Bad) ≤
      #(univ.filter fun θ : SlottedTable ↦ Bad' θ.1.2.2 (spongePerm θ.1.1 θ.1.2.1)) :=
    card_filter_le_card_filter_of_imp _ _ h
  have hprod : (univ.filter fun θ : SlottedTable ↦ Bad' θ.1.2.2 (spongePerm θ.1.1 θ.1.2.1)) =
      (univ.filter fun table : DecomposedTable ↦ Bad' table.2.2 (spongePerm table.1 table.2.1)) ×ˢ
        (univ : Finset DerivationSlots) := by
    rw [← univ_product_univ]
    exact filter_product_left (s := univ) (t := univ) fun table : DecomposedTable ↦
      Bad' table.2.2 (spongePerm table.1 table.2.1)
  refine hsub.trans (le_of_eq ?_)
  rw [hprod]
  have hinner : ∀ keys : SpongeKeys RateBits CapacityBits,
      (∑ pair : Equiv.Perm SpongeState × MasterSeed,
        if Bad' pair.2 (spongePerm keys pair.1) then 1 else 0) =
      ∑ seed, #(univ.filter fun φ : Equiv.Perm SpongeState ↦ Bad' seed φ) := by
    intro keys
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun seed _ ↦ ?_
    rw [Fintype.sum_equiv (spongePermEquivOfKeys keys)
      (fun inner ↦ if Bad' seed (spongePerm keys inner) then 1 else 0)
      (fun φ ↦ if Bad' seed φ then 1 else 0) (fun _ ↦ rfl), card_filter]
  rw [card_product, card_univ, card_filter, Fintype.sum_prod_type,
    sum_congr rfl fun keys _ ↦ hinner keys, sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_comm _ _

theorem count_arith (bad slots keys seeds perms gap n bound total : ℕ)
    (hbad : bad ≤ slots * (keys * total))
    (htotal : total * gap ≤ seeds * (n * (perms * bound))) :
    bad * gap ≤ keys * (perms * seeds) * slots * (n * bound) := by
  calc bad * gap ≤ slots * (keys * total) * gap := Nat.mul_le_mul_right _ hbad
    _ = slots * keys * (total * gap) := by ring
    _ ≤ slots * keys * (seeds * (n * (perms * bound))) := Nat.mul_le_mul_left _ htotal
    _ = keys * (perms * seeds) * slots * (n * bound) := by ring

theorem card_slottedTable_eq :
    Fintype.card SlottedTable =
      Fintype.card (SpongeKeys RateBits CapacityBits) *
        (Fintype.card (Equiv.Perm SpongeState) * Fintype.card MasterSeed) *
          Fintype.card DerivationSlots := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]

open scoped Classical in
/-- **The tables hitting the entry target**, as a count: `#hit · (N' - n') ≤ |SlottedTable| ·
n' · entryBound`. -/
theorem card_hitsBefore_entryTarget_mul_le :
    #(univ.filter fun θ : SlottedTable ↦
        HitsBefore (honestNext θ.1.2.2 (honestCallsOf θ.1.2.2)) (entryTarget θ.1.2.2) entrySteps
          (spongePerm θ.1.1 θ.1.2.1)) *
        (Fintype.card SpongeState - entrySteps) ≤
      Fintype.card SlottedTable * (entrySteps * entryBound) := by
  have hbad := card_filter_le_sum_card_perm _ (fun seed φ ↦
    HitsBefore (honestNext seed (honestCallsOf seed)) (entryTarget seed) entrySteps φ) fun _ h ↦ h
  have htotal : (∑ seed, #(univ.filter fun φ : Equiv.Perm SpongeState ↦
      HitsBefore (honestNext seed (honestCallsOf seed)) (entryTarget seed) entrySteps φ)) *
      (Fintype.card SpongeState - entrySteps) ≤
      Fintype.card MasterSeed *
        (entrySteps * (Fintype.card (Equiv.Perm SpongeState) * entryBound)) := by
    rw [sum_mul]
    refine (sum_le_sum fun seed _ ↦ card_hitsBefore_mul_le (honestNext seed (honestCallsOf seed))
      (entryTarget seed) entrySteps entryBound fun t ht history hlength ↦
        card_entryTarget_le seed history (hlength ▸ ht)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, smul_eq_mul]
  rw [card_slottedTable_eq]
  exact count_arith _ _ _ _ _ _ _ _ _ hbad htotal

open scoped Classical in
/-- **The tables hitting the two context targets**, as a count:
`#hit · (N' - n')² ≤ |SlottedTable| · n'² · contextBound²`. -/
theorem card_hitsTwiceBefore_context_mul_le :
    #(univ.filter fun θ : SlottedTable ↦
        HitsTwiceBefore (honestNext θ.1.2.2 (honestCallsOf θ.1.2.2))
          (fun _ ↦ contextTarget contextBytes₁) (fun _ ↦ contextTarget contextBytes₂) entrySteps
          (spongePerm θ.1.1 θ.1.2.1)) *
        ((Fintype.card SpongeState - entrySteps) * (Fintype.card SpongeState - entrySteps)) ≤
      Fintype.card SlottedTable * (entrySteps * entrySteps * (contextBound * contextBound)) := by
  have hbad := card_filter_le_sum_card_perm _ (fun seed φ ↦
    HitsTwiceBefore (honestNext seed (honestCallsOf seed))
      (fun _ ↦ contextTarget contextBytes₁) (fun _ ↦ contextTarget contextBytes₂) entrySteps φ)
    fun _ h ↦ h
  have htotal : (∑ seed, #(univ.filter fun φ : Equiv.Perm SpongeState ↦
      HitsTwiceBefore (honestNext seed (honestCallsOf seed))
        (fun _ ↦ contextTarget contextBytes₁) (fun _ ↦ contextTarget contextBytes₂)
        entrySteps φ)) *
      ((Fintype.card SpongeState - entrySteps) * (Fintype.card SpongeState - entrySteps)) ≤
      Fintype.card MasterSeed * (entrySteps * entrySteps *
        (Fintype.card (Equiv.Perm SpongeState) * (contextBound * contextBound))) := by
    rw [sum_mul]
    refine (sum_le_sum fun seed _ ↦ card_hitsTwiceBefore_mul_le
      (honestNext seed (honestCallsOf seed)) (fun _ ↦ contextTarget contextBytes₁)
      (fun _ ↦ contextTarget contextBytes₂) entrySteps contextBound contextBound
      (fun _ _ _ _ ↦ card_contextTarget_le _) fun _ _ _ _ ↦ card_contextTarget_le _).trans
      (le_of_eq ?_)
    rw [sum_const, card_univ, smul_eq_mul]
  rw [card_slottedTable_eq]
  exact count_arith _ _ _ _ _ _ _ _ _ hbad htotal

/-- `entrySteps` is far below `2^1599`. -/
theorem two_pow_le_gap : 2 ^ 1599 ≤ Fintype.card SpongeState - entrySteps := by
  have hcard : Fintype.card SpongeState = 2 ^ 1599 * 2 := by
    rw [card_spongeState, show (1600 : ℕ) = 1599 + 1 from rfl, pow_succ]
  have h3 : entrySteps ≤ 2 ^ 1599 := by
    rw [entrySteps]
    exact chainSteps_add_honestRounds_le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [hcard]
  refine Nat.le_sub_of_add_le ?_
  rw [Nat.mul_two]
  exact Nat.add_le_add_left h3 _

theorem contextBound_eq : contextBound = 2 ^ 1456 := by
  rw [contextBound, ← pow_add, show 944 + capacityBits = 1456 from rfl]

theorem tailBound_eq : tailBound = 2 ^ 1232 := by
  rw [tailBound, digestInputCount, ← pow_add, show 720 + capacityBits = 1232 from rfl]

/-- The entry bound, in powers of two. -/
theorem entryBound_eq : entryBound = (entrySteps + 1) * 2 ^ 1088 + honestRounds * 2 ^ 1232 := by
  rw [entryBound, tailBound_eq, show rateBits = 1088 from rfl]

theorem fraction_arith_entry (n a b p q c d gap : ℕ) (hc : c ≠ 0) (hd : d ≠ 0)
    (hp : p * c ≤ gap) (hq : q * d ≤ gap) :
    ((n * ((a + 1) * p + b * q) : ℕ) : ℝ≥0∞) / (gap : ℕ) ≤
      ((n * (a + 1) : ℕ) : ℝ≥0∞) / (c : ℕ) + ((n * b : ℕ) : ℝ≥0∞) / (d : ℕ) := by
  rw [show n * ((a + 1) * p + b * q) = n * (a + 1) * p + n * b * q by ring, Nat.cast_add,
    ENNReal.add_div]
  refine add_le_add ?_ ?_
  · refine natCast_div_le_natCast_div hc ?_
    calc n * (a + 1) * p * c = n * (a + 1) * (p * c) := by ring
      _ ≤ n * (a + 1) * gap := Nat.mul_le_mul_left _ hp
      _ = gap * (n * (a + 1)) := Nat.mul_comm _ _
  · refine natCast_div_le_natCast_div hd ?_
    calc n * b * q * d = n * b * (q * d) := by ring
      _ ≤ n * b * gap := Nat.mul_le_mul_left _ hq
      _ = gap * (n * b) := Nat.mul_comm _ _

theorem fraction_arith_context (n e c gap : ℕ) (hc : c ≠ 0) (he : e * e * c ≤ gap * gap) :
    ((n * n * (e * e) : ℕ) : ℝ≥0∞) / ((gap * gap : ℕ) : ℝ≥0∞) ≤
      ((n * n : ℕ) : ℝ≥0∞) / (c : ℕ) := by
  refine natCast_div_le_natCast_div hc ?_
  calc n * n * (e * e) * c = n * n * (e * e * c) := by ring
    _ ≤ n * n * (gap * gap) := Nat.mul_le_mul_left _ he
    _ = gap * gap * (n * n) := Nat.mul_comm _ _

theorem two_pow_mul_le_gap {k l : ℕ} (hkl : k + l = 1599) {gap : ℕ} (hgap : 2 ^ 1599 ≤ gap) :
    2 ^ k * 2 ^ l ≤ gap := by
  rw [← pow_add, hkl]
  exact hgap

theorem two_pow_context_le_gap {gap : ℕ} (hgap : 2 ^ 1599 ≤ gap) :
    2 ^ 1456 * 2 ^ 1456 * 2 ^ 286 ≤ gap * gap := by
  have h : (2 : ℕ) ^ 1456 * 2 ^ 1456 * 2 ^ 286 = 2 ^ 1599 * 2 ^ 1599 := by
    rw [← pow_add, ← pow_add, ← pow_add]
  rw [h]
  exact Nat.mul_le_mul hgap hgap

open scoped Classical in
/-- **The tables with a digest entry of the honest calls** are at most a
`n' (n' + 1) / 2^511 + n' · honestRounds / 2^367 + n'² / 2^286` fraction, `n' = entrySteps`. -/
theorem fraction_digestEntryTable_le :
    (#(univ.filter DigestEntryTable) : ℝ≥0∞) / Fintype.card SlottedTable ≤
      ((entrySteps * (entrySteps + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 511 : ℕ) : ℝ≥0∞) +
        ((entrySteps * honestRounds : ℕ) : ℝ≥0∞) / ((2 ^ 367 : ℕ) : ℝ≥0∞) +
        ((entrySteps * entrySteps : ℕ) : ℝ≥0∞) / ((2 ^ 286 : ℕ) : ℝ≥0∞) := by
  have hgap := two_pow_le_gap
  have hgap' : Fintype.card SpongeState - entrySteps ≠ 0 := by
    have := Nat.one_le_two_pow (n := 1599)
    omega
  have hsplit : #(univ.filter DigestEntryTable) ≤
      #(univ.filter fun θ : SlottedTable ↦
        HitsBefore (honestNext θ.1.2.2 (honestCallsOf θ.1.2.2)) (entryTarget θ.1.2.2) entrySteps
          (spongePerm θ.1.1 θ.1.2.1)) +
      #(univ.filter fun θ : SlottedTable ↦
        HitsTwiceBefore (honestNext θ.1.2.2 (honestCallsOf θ.1.2.2))
          (fun _ ↦ contextTarget contextBytes₁) (fun _ ↦ contextTarget contextBytes₂) entrySteps
          (spongePerm θ.1.1 θ.1.2.1)) := by
    refine (card_filter_le_card_filter_of_imp _ _ fun θ h ↦
      hitsBefore_or_hitsTwiceBefore_of_digestEntryTable θ h).trans ?_
    rw [filter_or]
    exact card_union_le _ _
  have h₁ := natCast_div_le_natCast_div hgap' card_hitsBefore_entryTarget_mul_le
  have h₂ := natCast_div_le_natCast_div (Nat.mul_ne_zero hgap' hgap')
    card_hitsTwiceBefore_context_mul_le
  rw [entryBound_eq] at h₁
  rw [contextBound_eq] at h₂
  have hsum : (#(univ.filter DigestEntryTable) : ℝ≥0∞) / Fintype.card SlottedTable ≤
      (#(univ.filter fun θ : SlottedTable ↦
        HitsBefore (honestNext θ.1.2.2 (honestCallsOf θ.1.2.2)) (entryTarget θ.1.2.2) entrySteps
          (spongePerm θ.1.1 θ.1.2.1)) : ℝ≥0∞) / Fintype.card SlottedTable +
        (#(univ.filter fun θ : SlottedTable ↦
          HitsTwiceBefore (honestNext θ.1.2.2 (honestCallsOf θ.1.2.2))
            (fun _ ↦ contextTarget contextBytes₁) (fun _ ↦ contextTarget contextBytes₂)
            entrySteps (spongePerm θ.1.1 θ.1.2.1)) : ℝ≥0∞) / Fintype.card SlottedTable := by
    rw [← ENNReal.add_div, ← Nat.cast_add]
    exact ENNReal.div_le_div_right (Nat.cast_le.2 hsplit) _
  refine hsum.trans (add_le_add (h₁.trans ?_) (h₂.trans ?_))
  · exact fraction_arith_entry _ _ _ _ _ _ _ _ (pow_ne_zero _ two_ne_zero)
      (pow_ne_zero _ two_ne_zero) (two_pow_mul_le_gap rfl hgap) (two_pow_mul_le_gap rfl hgap)
  · exact fraction_arith_context _ _ _ _ (pow_ne_zero _ two_ne_zero) (two_pow_context_le_gap hgap)

/-! ## The lift to the tables with slots -/

/-- A digest entry of the rest of the honest calls at the table's parameter is a digest entry of
the honest calls. -/
theorem digestEntryTable_of_digestEntry (θ : PrfTable)
    (h : DigestEntry θ (honestRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0)) :
    DigestEntryTable θ.1 := by
  obtain ⟨input, hquery, x, hx, hshape⟩ := h
  refine ⟨input, ?_, x, hx, hshape⟩
  rw [← hashes_decomposedTable θ.1, queries_honestCallsOf_eq]
  refine List.mem_cons_of_mem _ ?_
  rw [queries_honestRest_prf _ _ _ _ 0]
  exact hquery

open scoped Classical in
/-- The fraction of a product whose event depends on the first factor's first factor's first
factor alone is the fraction on that factor. -/
theorem fraction_fst_fst_fst {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty B] [Nonempty C] [Nonempty D] (F : ((A × B) × C) × D → Prop) (f : A → Prop)
    (hF : ∀ z, F z ↔ f z.1.1.1) :
    (#(univ.filter F) : ℝ≥0∞) / Fintype.card (((A × B) × C) × D) =
      #(univ.filter f) / Fintype.card A := by
  rw [card_filter_fst_pair_eq F (fun z : (A × B) × C ↦ f z.1.1) hF,
    card_filter_fst_pair_eq (fun z : (A × B) × C ↦ f z.1.1) (fun z : A × B ↦ f z.1)
      fun _ ↦ Iff.rfl,
    card_filter_fst_pair_eq (fun z : A × B ↦ f z.1) f fun _ ↦ Iff.rfl,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _),
    ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _),
    ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]

open scoped Classical in
/-- **The tables with randomizer and digest slots whose honest calls have a digest entry** are at
most the fraction of `fraction_digestEntryTable_le`. -/
theorem fraction_digestEntry_slots_le :
    (#(univ.filter fun z : (PrfTable × RandomizerSlots) × DigestSlots ↦
      DigestEntry z.1.1 (honestRest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0)) :
        ℝ≥0∞) / Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤
      ((entrySteps * (entrySteps + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 511 : ℕ) : ℝ≥0∞) +
        ((entrySteps * honestRounds : ℕ) : ℝ≥0∞) / ((2 ^ 367 : ℕ) : ℝ≥0∞) +
        ((entrySteps * entrySteps : ℕ) : ℝ≥0∞) / ((2 ^ 286 : ℕ) : ℝ≥0∞) := by
  have hle : (#(univ.filter fun z : (PrfTable × RandomizerSlots) × DigestSlots ↦
      DigestEntry z.1.1 (honestRest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0)) :
        ℝ≥0∞) / Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤
      (#(univ.filter fun z : (PrfTable × RandomizerSlots) × DigestSlots ↦
        DigestEntryTable z.1.1.1) : ℝ≥0∞) /
        Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) :=
    ENNReal.div_le_div_right (Nat.cast_le.2 (card_filter_le_card_filter_of_imp _ _
      fun z h ↦ digestEntryTable_of_digestEntry z.1.1 h)) _
  refine hle.trans ?_
  rw [fraction_fst_fst_fst (A := SlottedTable) (B := KappaSlots) (C := RandomizerSlots)
    (D := DigestSlots) (fun z ↦ DigestEntryTable z.1.1.1) DigestEntryTable fun _ ↦ Iff.rfl]
  exact fraction_digestEntryTable_le

open scoped Classical in
/-- **The assembly with the digest entries counted**: on S3's good set at the signed messages,
the tables where the lazy challenger with digest slots fails to compute the honest signatures are
at most the sum of the `SK.prf` term, the hidden-position terms, the digest-entry terms and the
collision and hit term. -/
theorem fraction_notDigestGood_numeric (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (hmessages : Function.Injective messages) :
    (#(univ.filter (NotDigestGood m root messages)) : ℝ≥0∞) /
        Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤
      ((Fintype.card AttemptLabel : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Fintype.card AttemptLabel : ℕ) *
            ((#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) : ℝ≥0∞) /
              Fintype.card SlottedTable) +
          ((Fintype.card AttemptLabel * (2 * chainSteps) : ℕ) : ℝ≥0∞) /
            ((2 ^ 256 : ℕ) : ℝ≥0∞) +
          (#(univ.filter fun P : PublicTable ↦ ¬ GoodPublicFibers P 2) : ℝ≥0∞) /
            Fintype.card PublicTable) +
        (((entrySteps * (entrySteps + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 511 : ℕ) : ℝ≥0∞) +
          ((entrySteps * honestRounds : ℕ) : ℝ≥0∞) / ((2 ^ 367 : ℕ) : ℝ≥0∞) +
          ((entrySteps * entrySteps : ℕ) : ℝ≥0∞) / ((2 ^ 286 : ℕ) : ℝ≥0∞)) +
        (((Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
            Fintype.card AttemptLabel * ((honestRoundBound + #m) * 320) : ℕ) : ℝ≥0∞) /
            ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
          ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞)) :=
  fraction_notDigestGood_le m root messages hmessages fraction_digestEntry_slots_le

end leanSphincs.Quantum
