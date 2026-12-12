module

public import Quantum.HeadDigests
public import Quantum.PoolShape
public import Quantum.IdealPublic
public import Quantum.SeedHeads

@[expose] public section

/-!
# The hidden sources of the head cells

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), the payload-keyed head cells. At an ideal
public state (`IdealPublic`, `Quantum/IdealPublic.lean`), the programmed `capacityKeyIn` cells
are the cells of the ideal records of the public pool inputs. A head cell of the pool
(`keccakHeads`, `Quantum/SeedHeads.lean`) that is not programmed is the head block of a pool
input that is not public: a slot of the table whose payload is not computable from the
disclosed positions, or a trial of a key whose message is not disclosed. This file proves

* **such a head cell carries the digest of a position in range that is not computable**
  (`exists_payload_of_free_head`): the slot's first or second payload position, the key
  message of the trial (`Quantum/HeadDigests.lean`, `Quantum/DisclosureStructure.lean`), one
  of the at most two candidate positions the block's fields spell (`headPositions`);
* **the digest slots of a position that is not computable lie outside the bit label of the
  programmed cells** (`disjoint_positionSlots_coinBitsAt`), under the non-head condition
  (`GoodNonHeads`: no cell of a pool input other than its head block carries the parameter):
  the bits of the base belong to the root, the bits of a public slot's head block to the slot's
  output and its computable payload positions, the bits of a trial's head block to its
  disclosed key message (`Quantum/PositionOwner.lean`);
* hence **the sources**: an unprogrammed head cell at an ideal public state is keyed by a
  position in range, not computable, whose `digestBits` digest slots lie outside the label and
  spell a digest the head block carries (`exists_hidden_source`).

Status: no security theorem is proved here.
-/

open Finset
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The payload bits of a slot -/

/-- **A payload bit of a slot of the table belongs to a payload position in range**, satisfying
whatever the slot's payload positions satisfy. -/
theorem exists_of_mem_payloadBits {K : ValuePosition → Prop} {domain : HashDomain}
    (hs : InTable (.hash domain)) (hpayload : PayloadIn K (.hash domain)) {slot : BitSlot}
    (hslot : slot ∈ payloadBits domain) :
    ∃ p, K p ∧ PositionInRange p ∧ slot ∈ positionBits p := by
  cases domain with
  | chain lay tree leaf chain step => exact ⟨_, hpayload, trivial, hslot⟩
  | leaf lay tree leaf =>
    obtain ⟨chain, -, hslot⟩ := Finset.mem_biUnion.1 hslot
    exact ⟨_, hpayload chain, trivial, hslot⟩
  | node lay tree level nodeIdx =>
    have h1 := firstPayload_inRange hs
    have h2 := secondPayload_inRange hs
    simp only [payloadBits, PayloadIn, firstPayload, secondPayload] at hslot hpayload h1 h2
    split_ifs at hslot hpayload h1 h2 with hlevel
    · rcases Finset.mem_union.1 hslot with hslot | hslot
      · exact ⟨_, hpayload.1, h1, hslot⟩
      · exact ⟨_, hpayload.2, h2, hslot⟩
    · rcases Finset.mem_union.1 hslot with hslot | hslot
      · exact ⟨_, hpayload.1, h1, hslot⟩
      · exact ⟨_, hpayload.2, h2, hslot⟩
  | encoding => exact hs.elim
  | forsLeaf index κ leaf => exact ⟨_, hpayload, trivial, hslot⟩
  | forsNode index κ level node =>
    have h1 := firstPayload_inRange hs
    have h2 := secondPayload_inRange hs
    simp only [firstPayload, secondPayload] at h1 h2
    rcases Finset.mem_union.1 hslot with hslot | hslot
    · exact ⟨_, hpayload.1, h1, hslot⟩
    · exact ⟨_, hpayload.2, h2, hslot⟩
  | forsRoots index =>
    obtain ⟨κ, -, hslot⟩ := Finset.mem_biUnion.1 hslot
    exact ⟨_, hpayload κ, forsPosition_inRange index κ le_rfl (by simp), hslot⟩

/-! ## The non-head condition -/

section coins

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- **The non-head condition**: no `capacityKeyIn` cell of a port of a pool input other than
the input's head block carries the parameter. The other cells are a rate coin away from the
input's blocks, so each carries the parameter with probability `2^-digestBits`. -/
def GoodNonHeads : Prop :=
  ∀ input ∈ honestPool (coinSeeded 0 coins), ∀ port ∈ idealPorts π coins input, ∀ block,
    port.cell = .capacityKeyIn block →
      CarriesParameter (coinSeeded 0 coins).parameter block → block = headBlock input

/-- The head block of a pool input is a Keccak-256 head cell. -/
theorem headBlock_mem_keccakHeads {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded 0 coins)) : headBlock input ∈ keccakHeads coins := by
  refine ⟨input, hin, ?_⟩
  obtain ⟨rest, hrest⟩ := blocks_eq_headBlock_cons input
  simp only [blocksOf, hrest, List.getD_cons_zero]

/-- A Keccak-256 head cell is the head block of a pool input. -/
theorem exists_of_mem_keccakHeads {block : RateBits} (hb : block ∈ keccakHeads coins) :
    ∃ input ∈ honestPool (coinSeeded 0 coins), block = headBlock input := by
  obtain ⟨input, hin, hblock⟩ := hb
  obtain ⟨rest, hrest⟩ := blocks_eq_headBlock_cons input
  simp only [blocksOf, hrest, List.getD_cons_zero] at hblock
  exact ⟨input, hin, hblock⟩

/-- The first port of a pool input programs its head block. -/
theorem exists_port_headBlock (input : HashInput) :
    ∃ port ∈ idealPorts π coins input, port.cell = .capacityKeyIn (headBlock input) := by
  obtain ⟨rest, hrest⟩ := idealPorts_eq_cons π coins input
  exact ⟨_, by rw [hrest]; exact List.mem_cons_self, rfl⟩

/-! ## The candidate positions of a head cell -/

/-- **The candidate positions of a head cell**: the first and second payload positions of the
domain its fields spell (`Quantum/HeadDigests.lean`); none when the fields spell no domain. -/
def headPositions (block : RateBits) : Finset ValuePosition :=
  match domainOfFields (cellFields block) with
  | some domain => {firstPayload domain, secondPayload domain}
  | none => ∅

/-- The candidate positions of the head block of a tweakable-hash input of a domain in range. -/
theorem headPositions_headBlock (parameter : PublicParameter) {domain : HashDomain}
    (hrange : domain.InRange) (payload : HashInput) :
    headPositions (headBlock (tweakableHashInput parameter domain payload)) =
      {firstPayload domain, secondPayload domain} := by
  unfold headPositions
  rw [cellFields_headBlock, domainOfFields_hashDomainFields domain hrange]

/-- The candidate positions of a head cell hold at most two positions. -/
theorem card_headPositions_le (block : RateBits) : (headPositions block).card ≤ 2 := by
  unfold headPositions
  split
  · exact Finset.card_le_two
  · exact Nat.zero_le _

/-! ## An unprogrammed head cell carries a position that is not computable -/

/-- **An unprogrammed head cell of the pool at an ideal public state carries the digest of a
position in range that is not computable.** -/
theorem exists_payload_of_free_head (log : SigningLog Message SigningAnswer)
    {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealPublic π 0 coins (disclosedLog (coinSeeded 0 coins) log) W) {block : RateBits}
    (hb : block ∈ keccakHeads coins) (hfree : W.cell (.capacityKeyIn block) = none) :
    ∃ i, ∃ hi : i < 5, ∃ q ∈ headPositions block, PositionInRange q ∧
      ¬ Known (disclosedLog (coinSeeded 0 coins) log) q ∧
        headDigest block i hi = (coinSeeded 0 coins).valueAt q := by
  obtain ⟨input, hin, rfl⟩ := exists_of_mem_keccakHeads coins hb
  have hnot : ¬ (coinSeeded 0 coins).PublicInput (disclosedLog (coinSeeded 0 coins) log) input := by
    intro hpublic
    refine absurd ((hW _).2 ⟨input, hin, hpublic, exists_port_headBlock π coins input⟩) ?_
    rw [hfree]
    exact fun h ↦ h rfl
  rcases SeededHashes.poolInput_of_mem_honestPool (coinSeeded 0 coins) hin with
    ⟨domain, hs, rfl⟩ | ⟨lay, tree, leaf, counter, htree, hkept, hcounter, rfl⟩
  · have hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := fun lay tree leaf h ↦ by
      subst h
      exact hs
    have hpayload : ¬ PayloadIn (Known (disclosedLog (coinSeeded 0 coins) log)) (.hash domain) :=
      fun h ↦ hnot (Or.inl ⟨.hash domain, ⟨hs, h⟩, by
        simp only [SeededHashes.honestInput, ite_eq_left hs]⟩)
    have hpositions : headPositions (headBlock (slotInput (coinSeeded 0 coins).parameter
        (coinSeeded 0 coins).valueAt (.hash domain))) =
        {firstPayload domain, secondPayload domain} :=
      headPositions_headBlock _ (SeededHashes.inRange_of_inTable hs) _
    rcases not_known_firstPayload_or_secondPayload (coinSeeded 0 coins) log hs hpayload with
      hfirst | ⟨hbinary, hsecond⟩
    · exact ⟨0, by omega, firstPayload domain, by rw [hpositions]; exact Finset.mem_insert_self _ _,
        firstPayload_inRange hs, hfirst, headDigest_slotInput_zero _ _ hd⟩
    · exact ⟨1, by omega, secondPayload domain,
        by rw [hpositions]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        secondPayload_inRange hs, hsecond, headDigest_slotInput_one _ _ hbinary⟩
  · refine ⟨0, by omega, keyMessagePosition lay tree leaf, ?_,
      keyMessagePosition_inRange lay tree leaf,
      fun hknown ↦ hnot (Or.inr ⟨lay, tree, leaf, htree, hkept, ?_, counter, hcounter, rfl⟩),
      SeededHashes.headDigest_trialInput _ lay tree leaf counter⟩
    · rw [SeededHashes.trialInput,
        headPositions_headBlock _ (domain := .encoding lay tree leaf) trivial]
      exact Finset.mem_insert_self _ _
    · exact mem_disclosedLog_of_known_keyMessagePosition _ log lay tree leaf hknown

/-! ## The digest slots of a position not computable lie outside the label -/

/-- A root is computable at every transcript. -/
theorem known_rootPosition_disclosedLog (L : SeededHashes)
    (log : SigningLog Message SigningAnswer) : Known (disclosedLog L log) rootPosition :=
  .disclosed _ (Or.inl rfl)

/-- **A bit of the head block of a public pool input is owned by a computable position or by
nothing.** -/
theorem known_of_mem_cellBits_headBlock (log : SigningLog Message SigningAnswer) {input : HashInput}
    (hpublic : (coinSeeded 0 coins).PublicInput (disclosedLog (coinSeeded 0 coins) log) input)
    {slot : BitSlot} (hslot : slot ∈ cellBits (headBlock input)) {q : ValuePosition}
    (hq : PositionInRange q) (howner : ownerOf slot = some q) :
    Known (disclosedLog (coinSeeded 0 coins) log) q := by
  rcases hpublic with ⟨s, ⟨hs, hpayload⟩, hinput⟩ |
    ⟨lay, tree, leaf, htree, hkept, hmem, counter, hcounter, rfl⟩
  · cases s with
    | hash domain =>
      have hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := fun lay tree leaf h ↦ by
        subst h
        exact hs
      simp only [SeededHashes.honestInput, ite_eq_left hs, Option.some.injEq] at hinput
      subst hinput
      rw [slotInput, cellBits_headBlock_eq _ (SeededHashes.inRange_of_inTable hs)
        (length_slotPayloadFrom _ hd)] at hslot
      unfold slotBits at hslot
      rcases Finset.mem_union.1 hslot with hslot | hslot
      · rcases ownerOf_of_mem_ownBits (SeededHashes.inRange_of_inTable hs) _ hslot with h | h
        · rw [howner] at h
          cases h
        · rw [howner, outputOwner_of_ne hd, Option.some.injEq] at h
          subst h
          exact known_iff.2 (Or.inr ⟨.hash domain, hs, rfl, hpayload⟩)
      · obtain ⟨p, hp, hrange, hbits⟩ := exists_of_mem_payloadBits hs hpayload hslot
        have := ownerOf_of_mem_positionBits hrange hbits
        rw [howner, Option.some.injEq] at this
        subst this
        exact hp
    | keygen => exact hs.elim
    | randomizer => exact hs.elim
    | digest => exact hs.elim
  · have hlength : ((coinSeeded 0 coins).keyMessage lay tree leaf ++
        bytesBE 4 (BitVec.ofNat counterBits counter)).length =
          payloadLength (.encoding lay tree leaf) := by
      have h4 : (bytesBE 4 (BitVec.ofNat counterBits counter)).length = 4 := bytesBE_length 4 _
      rw [List.length_append, SeededHashes.length_keyMessage, h4]
      rfl
    rw [SeededHashes.trialInput,
      cellBits_headBlock_eq _ (domain := .encoding lay tree leaf) trivial hlength] at hslot
    unfold slotBits at hslot
    rcases Finset.mem_union.1 hslot with hslot | hslot
    · rcases ownerOf_of_mem_ownBits (domain := .encoding lay tree leaf) trivial _ hslot with
        h | h
      · rw [howner] at h
        cases h
      · rw [howner, outputOwner_encoding] at h
        cases h
    · have := ownerOf_of_mem_positionBits (keyMessagePosition_inRange lay tree leaf) hslot
      rw [howner, Option.some.injEq] at this
      subst this
      exact .disclosed _ hmem

/-- **The digest slots of a position in range that is not computable lie outside the bit label
of the programmed cells**, at an ideal public state under the non-head condition. -/
theorem disjoint_positionSlots_coinBitsAt (hgood : GoodNonHeads π coins)
    (log : SigningLog Message SigningAnswer) {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealPublic π 0 coins (disclosedLog (coinSeeded 0 coins) log) W) {q : ValuePosition}
    (hq : PositionInRange q) (hknown : ¬ Known (disclosedLog (coinSeeded 0 coins) log) q) :
    Disjoint (positionSlots q) (coinBitsAt (coinSeeded 0 coins).parameter W) := by
  refine Finset.disjoint_left.2 fun slot hslot hlabel ↦ ?_
  have howner := ownerOf_of_mem_positionBits hq (positionSlots_subset_positionBits hq hslot)
  rcases (mem_cellsLabel _ W slot).1 hlabel with hbase | ⟨block, hprogrammed, hblock⟩
  · rcases ownerOf_of_mem_bitsOf_base hbase with h | h
    · rw [howner] at h
      cases h
    · rw [howner, Option.some.injEq] at h
      subst h
      exact hknown (known_rootPosition_disclosedLog _ log)
  · obtain ⟨input, hin, hpublic, port, hport, hcell⟩ := (hW _).1 hprogrammed
    have hcarries : CarriesParameter (coinSeeded 0 coins).parameter block := by
      by_contra h
      rw [cellBitsAt_of_not_carries h] at hblock
      exact Finset.notMem_empty _ hblock
    have hhead := hgood input hin port hport block hcell hcarries
    subst hhead
    exact hknown (known_of_mem_cellBits_headBlock coins log hpublic
      (cellBitsAt_subset_cellBits _ _ hblock) hq howner)

/-! ## The sources -/

/-- **An unprogrammed head cell of the pool at an ideal public state under the non-head
condition is keyed by a hidden position**: a position in range, not computable, whose
`digestBits` digest slots lie outside the bit label and spell a digest the head block
carries. -/
theorem exists_hidden_source (hgood : GoodNonHeads π coins)
    (log : SigningLog Message SigningAnswer) {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealPublic π 0 coins (disclosedLog (coinSeeded 0 coins) log) W) {block : RateBits}
    (hb : block ∈ keccakHeads coins) (hfree : W.cell (.capacityKeyIn block) = none) :
    ∃ i, ∃ hi : i < 5, ∃ q ∈ headPositions block, PositionInRange q ∧
      Disjoint (positionSlots q) (coinBitsAt (coinSeeded 0 coins).parameter W) ∧
        headDigest block i hi = ofBits fun j ↦ coinBit coins (positionSlot q j) := by
  obtain ⟨i, hi, q, hmem, hq, hknown, hdigest⟩ :=
    exists_payload_of_free_head π coins log hW hb hfree
  refine ⟨i, hi, q, hmem, hq, disjoint_positionSlots_coinBitsAt π coins hgood log hW hq hknown, ?_⟩
  rw [hdigest, valueAt_coinSeeded_eq_ofBits 0 coins hq]

end coins

end leanSphincs.Quantum

end
