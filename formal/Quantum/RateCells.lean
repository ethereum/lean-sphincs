module

public import Quantum.CellCollisions

@[expose] public section

/-!
# The rates entering the honest rounds

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)), towards the collisions of
the rates entering (`RateCollision`, `Quantum/CellCollisions.lean`). The rate entering round
`0` of an honest query is its head cell (`rateEntering_zero`), the rate entering a later round
is the rate coin of the round before shifted by the round's block (`rateEntering_succ`). The
head cell of a seed derivation has the derivation's address fields and carries its parameter
(`cellFields_shakeHead`, `carriesParameter_shakeHead`); the later blocks of a derivation are
zero (`blocksOf_inr_getD_succ`). **Under distinct indices, two honest queries with one head
cell are at one slot** (`slot_eq_of_head_eq`): two tweakable hashes with one head block have
one address and one occurrence, two derivations with one head block are one input, and a
tweakable hash and a derivation differ in the type of their address. The rate coin of a later
round of a Keccak-256 query is read by no answer (`unread_of_succ_lt`), that of a later round
of a derivation is fresh at the derivation's query and no base coin (`freshAt_of_succ_lt`).

Status: no security theorem is proved here.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal
open leanSphincs.Keccak (padFirst shakePadFirst rate padBlock)
open leanSphincs.Concrete (rootTree)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The rates entering, explicit -/

theorem rateEntering_zero (coins : Coins) (t : SchemeHashSpec.Domain) :
    rateEntering coins (t, 0) = (blocksOf t).getD 0 0 := by
  unfold rateEntering
  simp only [stateBefore_zero, ↓reduceIte, Prod.fst_zero, zero_add]

theorem rateEntering_succ (coins : Coins) (t : SchemeHashSpec.Domain) (i : ℕ)
    (h : i < maxRounds) :
    rateEntering coins (t, i + 1) =
      coins ⟨.rateKey, coinIndexOf (inputOf' t) i h⟩ + (blocksOf t).getD (i + 1) 0 := by
  unfold rateEntering
  simp only [stateBefore_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    idealState_fst_of_lt coins _ h]

/-! ## The head cells of the seed derivations -/

/-- The blocks of a derivation call: its one input block, then zero blocks. -/
theorem blocksOf_inr_eq (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) (read : ShakeRead) :
    blocksOf (.inr (keygenHashInput parameter domain seed, read)) =
      blockBits (padBlock shakePadFirst (keygenHashInput parameter domain seed)) ::
        List.replicate (read.blocks - 1) 0 := by
  show blocks shakePadFirst _ ++ List.replicate _ 0 = _
  rw [blocks_of_lt _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide)]
  rfl

theorem blocksOf_inr_getD_zero (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) (read : ShakeRead) :
    (blocksOf (.inr (keygenHashInput parameter domain seed, read))).getD 0 0 =
      blockBits (padBlock shakePadFirst (keygenHashInput parameter domain seed)) := by
  rw [blocksOf_inr_eq, List.getD_cons_zero]

theorem blocksOf_inr_getD_succ (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) (read : ShakeRead) (i : ℕ) :
    (blocksOf (.inr (keygenHashInput parameter domain seed, read))).getD (i + 1) 0 = 0 := by
  rw [blocksOf_inr_eq, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

/-- The bytes of the head cell of a derivation: the input and its padding. -/
theorem blockBytes_shakeHead (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    blockBytes (blockBits (padBlock shakePadFirst (keygenHashInput parameter domain seed))) =
      keygenHashInput parameter domain seed ++
        padTail shakePadFirst (keygenHashInput parameter domain seed).length := by
  have hlt : (keygenHashInput parameter domain seed).length < rate := by
    rw [length_keygenHashInput, hashBytes_eq]; decide
  rw [blockBytes_blockBits _ (length_padBlock _ _ hlt), padBlock_eq_append _ _ hlt]

/-- The head cell of a derivation has the derivation's address fields. -/
theorem cellFields_shakeHead (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    cellFields (blockBits (padBlock shakePadFirst (keygenHashInput parameter domain seed))) =
      keygenDomainFields domain := by
  unfold cellFields
  rw [blockBytes_shakeHead, slotFields, keygenHashInput, List.append_assoc, List.append_assoc,
    List.drop_left' (length_bytesLE_parameter parameter), fieldsOfBytes_fieldBytes]

/-- The head cell of a derivation carries its parameter. -/
theorem carriesParameter_shakeHead (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    CarriesParameter parameter
      (blockBits (padBlock shakePadFirst (keygenHashInput parameter domain seed))) := by
  unfold CarriesParameter
  rw [blockBytes_shakeHead, keygenHashInput, List.append_assoc, List.append_assoc]
  exact List.take_left' (length_bytesLE_parameter parameter)

/-! ## Two queries with one head cell -/

/-- The occurrence of a pool input is read off its head block. -/
theorem cellOccurrence_headBlock_of_mem_honestPool (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) : cellOccurrence (headBlock input) = occurrenceOf input := by
  obtain ⟨domain, payload, _, hlen, rfl⟩ := exists_tweakable_of_mem_honestPool L hin
  by_cases hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf
  · exact cellOccurrence_headBlock_of_ne _ hd _
  · push Not at hd
    obtain ⟨lay, tree, leaf, rfl⟩ := hd
    exact cellOccurrence_headBlock_encoding _ lay tree leaf hlen

/-- The address fields of a pool input are read off its head block. -/
theorem cellFields_headBlock_of_mem_honestPool (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) : cellFields (headBlock input) = slotFields input := by
  obtain ⟨domain, payload, _, _, rfl⟩ := exists_tweakable_of_mem_honestPool L hin
  rw [cellFields_headBlock, slotFields_tweakableHashInput]

/-- **Two honest queries with one head cell are at one slot**, under distinct indices. -/
theorem slot_eq_of_head_eq {seed : MasterSeed} {coins : Coins} {t t' : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed))
    (ht' : t' ∈ queries (coinHashes coins) (honestCallsOf seed))
    (h : (blocksOf t).getD 0 0 = (blocksOf t').getD 0 0) :
    coinIndexOf (inputOf' t) 0 zero_lt_maxRounds =
      coinIndexOf (inputOf' t') 0 zero_lt_maxRounds := by
  have hpool : ∀ {input : HashInput}, (.inl input : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) →
        input ∈ honestPool (coinSeeded seed coins) :=
    fun hin ↦ List.mem_filterMap.2 ⟨_, hin, rfl⟩
  have hhead : ∀ input : HashInput, (blocksOf (.inl input)).getD 0 0 = headBlock input := by
    intro input
    obtain ⟨rest, hrest⟩ := blocks_eq_headBlock_cons input
    show (blocks padFirst input).getD 0 0 = _
    rw [hrest, List.getD_cons_zero]
  rcases t with input | ⟨input, read⟩ <;> rcases t' with input' | ⟨input', read'⟩
  · rw [hhead, hhead] at h
    have hf := congrArg cellFields h
    have ho := congrArg cellOccurrence h
    rw [cellFields_headBlock_of_mem_honestPool _ (hpool ht),
      cellFields_headBlock_of_mem_honestPool _ (hpool ht')] at hf
    rw [cellOccurrence_headBlock_of_mem_honestPool _ (hpool ht),
      cellOccurrence_headBlock_of_mem_honestPool _ (hpool ht')] at ho
    show (slotFields input, _, occurrenceOf input) = (slotFields input', _, occurrenceOf input')
    rw [hf, ho]
  · exfalso
    obtain ⟨parameter, domain, rfl, _⟩ :=
      exists_keygenHashInput_read_of_mem_queries coins seed ht'
    rw [hhead, blocksOf_inr_getD_zero] at h
    have hf := congrArg cellFields h
    rw [cellFields_headBlock_of_mem_honestPool _ (hpool ht), cellFields_shakeHead] at hf
    obtain ⟨domain', payload, hrange, _, rfl⟩ :=
      exists_tweakable_of_mem_honestPool (coinSeeded seed coins) (hpool ht)
    rw [slotFields_tweakableHashInput] at hf
    have := domainOfFields_hashDomainFields domain' hrange
    rw [hf, domainOfFields_keygenDomainFields] at this
    cases this
  · exfalso
    obtain ⟨parameter, domain, rfl, _⟩ :=
      exists_keygenHashInput_read_of_mem_queries coins seed ht
    rw [hhead, blocksOf_inr_getD_zero] at h
    have hf := congrArg cellFields h
    rw [cellFields_headBlock_of_mem_honestPool _ (hpool ht'), cellFields_shakeHead] at hf
    obtain ⟨domain', payload, hrange, _, rfl⟩ :=
      exists_tweakable_of_mem_honestPool (coinSeeded seed coins) (hpool ht')
    rw [slotFields_tweakableHashInput] at hf
    have := domainOfFields_hashDomainFields domain' hrange
    rw [← hf, domainOfFields_keygenDomainFields] at this
    cases this
  · obtain ⟨parameter, domain, rfl, _⟩ :=
      exists_keygenHashInput_read_of_mem_queries coins seed ht
    obtain ⟨parameter', domain', rfl, _⟩ :=
      exists_keygenHashInput_read_of_mem_queries coins seed ht'
    rw [blocksOf_inr_getD_zero, blocksOf_inr_getD_zero] at h
    have hlt : ∀ (p : PublicParameter) (d : KeygenDomain),
        (keygenHashInput p d seed).length < rate := fun p d ↦ by
      rw [length_keygenHashInput, hashBytes_eq]; decide
    have hblocks : blocks shakePadFirst (keygenHashInput parameter domain seed) =
        blocks shakePadFirst (keygenHashInput parameter' domain' seed) := by
      rw [blocks_of_lt _ _ (hlt _ _), blocks_of_lt _ _ (hlt _ _), h]
    have hinput := (blocks_injective shakePadFirst_ne_zero shakePadFirst_ne_zero hblocks).2
    show (slotFields _, _, occurrenceOf _) = (slotFields _, _, occurrenceOf _)
    rw [hinput]
    rfl

/-! ## The coins of the later rounds -/

/-- **The rate coin of a later round of a Keccak-256 honest query is read by no answer**,
under distinct indices. -/
theorem unread_of_succ_lt {seed : MasterSeed} {coins : Coins} (hnodup : IndicesNodup seed coins)
    {input : HashInput} (ht : (.inl input : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed)) {i : ℕ}
    (hi : i + 1 < idealRoundCount (.inl input)) (hmax : i < maxRounds) :
    Unread seed coins (coinIndexOf input i hmax) := by
  refine unread_of_lt_readStart hnodup ht ?_ hmax
  show i < (blocks padFirst input).length - 1
  have : idealRoundCount (.inl input) = (blocks padFirst input).length := rfl
  omega

/-- **The rate coin of a later round of a derivation is fresh at the derivation's query and no
base coin**, under distinct indices. -/
theorem freshAt_of_succ_lt {seed : MasterSeed} {coins : Coins} (hnodup : IndicesNodup seed coins)
    {input : HashInput} {read : ShakeRead} (ht : (.inr (input, read) : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed)) {i : ℕ}
    (hi : i + 1 < idealRoundCount (.inr (input, read))) (hmax : i < maxRounds) :
    FreshAt seed coins (coinIndexOf input i hmax) ∧
      (⟨.rateKey, coinIndexOf input i hmax⟩ : CoinName) ∉ base := by
  obtain ⟨parameter, domain, rfl, hkeys⟩ :=
    exists_keygenHashInput_read_of_mem_queries coins seed ht
  have hcount : idealRoundCount (.inr (keygenHashInput parameter domain seed, read)) =
      1 + (read.blocks - 1) := by
    show (blocks shakePadFirst _).length + _ = _
    rw [length_blocks_keygenHashInput]
  rw [hcount] at hi
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 ht
  constructor
  · refine ⟨j, hj, ?_, ?_⟩
    · rw [hget]
      refine (mem_querySlots_iff _ _).2 ⟨i, ?_, hmax, rfl⟩
      rw [hcount]
      omega
    · intro t ht'
      by_contra hcontra
      push Not at hcontra
      obtain ⟨hfields, hocc⟩ := hcontra
      have ht'' := List.mem_of_mem_take ht'
      have heq := query_eq_of_fields_eq hnodup ht'' ht hfields hocc
      obtain ⟨j', hj', hgetj⟩ := List.mem_take_iff_getElem.1 ht'
      have hnodup' := queries_nodup_of_indicesNodup hnodup
      have hij : j' = j := hnodup'.getElem_inj_iff.1 (hgetj.trans (heq.trans hget.symm))
      omega
  · intro hbase
    unfold base at hbase
    rcases Finset.mem_union.1 hbase with hbase | hbase
    · simp only [derivationCoins, Finset.mem_image, Finset.mem_filter] at hbase
      obtain ⟨round, _, hname⟩ := hbase
      have hfields : keygenDomainFields .keys = keygenDomainFields domain := by
        have := congrArg (fun name : CoinName ↦ name.2.1) hname
        simpa [coinIndexOf, slotFields_keygenHashInput] using this
      have hdomain : domain = .keys := by
        have := keygenDomainOfFields_keygenDomainFields domain
        rw [← hfields, keygenDomainOfFields_keygenDomainFields, Option.some.injEq] at this
        exact this.symm
      rw [hkeys hdomain, keys_blocks] at hi
      omega
    · obtain ⟨domain', hrange', htree⟩ := treeCoins_eq topLayer rootTree (layerHeight topLayer) 0
        ((layerHeight_le _).trans maxLayerHeight_le_32) (Nat.two_pow_pos _)
      rw [htree, Finset.mem_singleton] at hbase
      have hfields : keygenDomainFields domain = hashDomainFields domain' := by
        have := congrArg (fun name : CoinName ↦ name.2.1) hbase
        simpa [coinIndexOf, slotFields_keygenHashInput, outputCoin] using this
      have := domainOfFields_hashDomainFields domain' hrange'
      rw [← hfields, domainOfFields_keygenDomainFields] at this
      cases this

end leanSphincs.Quantum

end
