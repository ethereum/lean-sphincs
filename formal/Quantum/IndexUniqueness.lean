module

public import Quantum.CoinLabel
public import Quantum.CoinTable
public import Quantum.HonestSources

@[expose] public section

/-!
# The uniqueness of the honest indices

Slice S3 of `quantum-security/qrpm-design.md` (§3.4). The coins of a Keccak-256 input are
indexed by its address fields and its occurrence (`coinIndexOf`, `Quantum/IdealCoins.lean`),
and the labels of `Quantum/CoinLabel.lean` read a slot's own coins off these alone
(`ownCoins`). The hidden-source step needs that **two honest inputs with the same index are the
same input**, so that a programmed slot's own coins are no other slot's. This holds under clean
coins:

* every honest Keccak-256 input is short (one block) or the honest long input of its domain
  (`short_or_long_of_mem_honestPool`, from `Quantum/HonestSources.lean`), and a domain with the
  address of a long domain is long (`LongDomain.of_hashDomainFields_eq`);
* under clean coins the ideal history is the path of the honest calls, whose indices are
  distinct (`indices_idealHistory_nodup`), so two ideal records with the same index are the same
  record (`idealRecord_eq_of_index_eq`);
* the first record of an input is the `capacityKeyIn` cell of its head block at the index of
  round `0` (`headRecord_spec`); two short inputs with the same index share it, hence their
  head blocks, hence their bytes (`eq_of_slotFields_eq_of_occurrenceOf_eq`), and two inputs of
  the pool that differ have disjoint own coins (`ownCoins_disjoint_of_ne`).

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec Finset
open leanSphincs.Keccak (padFirst padBlock rate)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The address of a long domain -/

/-- **A domain with the address fields of a long domain is long**: the type byte decides. -/
theorem LongDomain.of_hashDomainFields_eq {domain domain' : HashDomain}
    (hlong : LongDomain domain') (h : hashDomainFields domain = hashDomainFields domain') :
    LongDomain domain := by
  have htype := congrArg TweakFields.type h
  cases hlong with
  | leaf lay tree leaf =>
    cases domain <;> first
      | exact .leaf _ _ _
      | simp [hashDomainFields, treeFields, instanceFields] at htype
  | forsRoots index =>
    cases domain <;> first
      | exact .forsRoots _
      | simp [hashDomainFields, treeFields, instanceFields] at htype

/-! ## The honest Keccak-256 inputs -/

/-- **Every honest Keccak-256 input is short or the honest long input of its domain.** -/
theorem short_or_long_of_mem_honestPool (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) :
    SeededHashes.ShortInput L.parameter input ∨
      ∃ domain, LongDomain domain ∧
        input = tweakableHashInput L.parameter domain (L.longPayload domain) := by
  rcases L.sourced_honestCallsOf input (mem_queries_honestCallsOf_of_mem_honestPool L hin) with
    h | ⟨domain, hlong, heq, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨domain, hlong, heq⟩

/-- A short input's blocks are its head block alone. -/
theorem blocks_eq_singleton_headBlock {input : HashInput} (h : input.length < rate) :
    blocks padFirst input = [headBlock input] := by
  unfold headBlock
  rw [ite_eq_left h]
  exact blocks_of_lt padFirst input h

/-! ## The ideal records under clean coins -/

/-- A name is among the own coins of an index exactly when it has that index's fields and
occurrence. -/
theorem mem_ownCoins_iff (fields : TweakFields) (occurrence : Fin maxVisits) (name : CoinName) :
    name ∈ ownCoins fields occurrence ↔
      ∃ (kind : SpongeKind) (round : Fin maxRounds),
        name = ⟨kind, (fields, round, occurrence)⟩ := by
  unfold ownCoins
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨kind, round, rfl⟩
    exact ⟨kind, round, rfl⟩
  · rintro ⟨kind, round, rfl⟩
    exact ⟨kind, round, rfl⟩

/-- A name among the own coins of two indices has both: the indices agree. -/
theorem fields_eq_of_mem_ownCoins {fields fields' : TweakFields}
    {occurrence occurrence' : Fin maxVisits} {name : CoinName}
    (h : name ∈ ownCoins fields occurrence) (h' : name ∈ ownCoins fields' occurrence') :
    fields = fields' ∧ occurrence = occurrence' := by
  obtain ⟨kind, round, rfl⟩ := (mem_ownCoins_iff fields occurrence name).1 h
  obtain ⟨kind', round', hname⟩ := (mem_ownCoins_iff fields' occurrence' _).1 h'
  obtain ⟨rfl, hrest⟩ := Sigma.mk.inj_iff.1 hname
  obtain ⟨hfields, hrest⟩ := Prod.ext_iff.1 (eq_of_heq hrest)
  exact ⟨hfields, (Prod.ext_iff.1 hrest).2⟩

/-- There is a round `0`. -/
theorem zero_lt_maxRounds : 0 < maxRounds := Nat.succ_pos _

section clean

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **The first record of an input's ideal records**: the `capacityKeyIn` cell of its head
block at the index of round `0`. -/
theorem headRecord_spec (input : HashInput) :
    ∃ record ∈ idealRecords π coins (.inl input),
      record.1.index = ⟨.capacityKeyIn, coinIndexOf input 0 zero_lt_maxRounds⟩ ∧
        record.1.cell = ⟨.capacityKeyIn, headBlock input⟩ := by
  obtain ⟨rest, hblocks⟩ := blocks_eq_headBlock_cons input
  have hzero : 0 < maxRounds := zero_lt_maxRounds
  refine ⟨⟨⟨.capacityKeyIn, (coinIndexOf input 0 hzero, (0 : SpongeState).1 + headBlock input)⟩,
    Equiv.addRight (-(0 : SpongeState).2),
    coins ⟨.capacityKeyIn, coinIndexOf input 0 hzero⟩ + -(0 : SpongeState).2⟩, ?_, rfl, ?_⟩
  · simp only [idealRecords, hblocks, idealAbsorb, dite_eq_left hzero, idealRound]
    exact List.mem_append_left _ (List.mem_cons_self ..)
  · show (⟨.capacityKeyIn, (0 : SpongeState).1 + headBlock input⟩ : Σ k, SpongeKind.Cell k) = _
    rw [Prod.fst_zero, zero_add]

variable (hclean : Clean π seed coins)
include hclean

/-- Under clean coins the indices of the ideal history are distinct. -/
theorem indices_idealHistory_nodup : (idealHistory π seed coins).indices.Nodup := by
  rw [← hclean]
  exact (honestRule π seed).indices_nodup (coinAnswer coins) maxVisits

omit hclean in
/-- The ideal records of an honest query are in the ideal history. -/
theorem mem_idealHistory_of_mem {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed))
    {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (h : record ∈ idealRecords π coins t) : record ∈ idealHistory π seed coins :=
  List.mem_flatMap.2 ⟨t, ht, h⟩

/-- **Two ideal records of the honest calls with the same index are the same record.** -/
theorem idealRecord_eq_of_index_eq
    {record record' : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (h : record ∈ idealHistory π seed coins) (h' : record' ∈ idealHistory π seed coins)
    (hindex : record.1.index = record'.1.index) : record = record' := by
  have hnodup : ((idealHistory π seed coins).map fun record ↦ record.1.index).Nodup :=
    indices_idealHistory_nodup π seed coins hclean
  exact List.inj_on_of_nodup_map hnodup h h' hindex

/-- **Clean coins index the honest Keccak-256 inputs uniquely**: two inputs of the pool with
the same address fields and occurrence are equal. A long input is determined by its domain; two
short inputs share the index of their head records, hence the records, hence their head blocks,
which are their blocks. -/
theorem eq_of_slotFields_eq_of_occurrenceOf_eq {input input' : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins))
    (hin' : input' ∈ honestPool (coinSeeded seed coins))
    (hfields : slotFields input = slotFields input')
    (hocc : occurrenceOf input = occurrenceOf input') : input = input' := by
  have hq := mem_queries_honestCallsOf_of_mem_honestPool _ hin
  have hq' := mem_queries_honestCallsOf_of_mem_honestPool _ hin'
  rcases short_or_long_of_mem_honestPool _ hin with hshort | ⟨domain, hlong, rfl⟩ <;>
    rcases short_or_long_of_mem_honestPool _ hin' with hshort' | ⟨domain', hlong', rfl⟩
  · obtain ⟨record, hrec, hindex, hcell⟩ := headRecord_spec π coins input
    obtain ⟨record', hrec', hindex', hcell'⟩ := headRecord_spec π coins input'
    have hidx : record.1.index = record'.1.index := by
      rw [hindex, hindex']
      show (⟨.capacityKeyIn, (slotFields input, _, occurrenceOf input)⟩ : Σ k, CoinIndex k) =
        ⟨.capacityKeyIn, (slotFields input', _, occurrenceOf input')⟩
      rw [hfields, hocc]
    have heq := idealRecord_eq_of_index_eq π seed coins hclean (record := record)
      (record' := record') (mem_idealHistory_of_mem π seed coins hq hrec)
      (mem_idealHistory_of_mem π seed coins hq' hrec') hidx
    have hcells : (⟨.capacityKeyIn, headBlock input⟩ : Σ k, SpongeKind.Cell k) =
        ⟨.capacityKeyIn, headBlock input'⟩ := by
      rw [← hcell, ← hcell', heq]
    have hhead : headBlock input = headBlock input' := eq_of_heq (Sigma.mk.inj_iff.1 hcells).2
    obtain ⟨-, -, -, -, hlt, -⟩ := hshort
    obtain ⟨-, -, -, -, hlt', -⟩ := hshort'
    exact (blocks_injective padFirst_ne_zero padFirst_ne_zero (by
      rw [blocks_eq_singleton_headBlock hlt, blocks_eq_singleton_headBlock hlt', hhead])).2
  · obtain ⟨domain, payload, hnotlong, -, -, rfl⟩ := hshort
    rw [slotFields_tweakableHashInput, slotFields_tweakableHashInput] at hfields
    exact absurd (LongDomain.of_hashDomainFields_eq hlong' hfields) hnotlong
  · obtain ⟨domain', payload', hnotlong', -, -, rfl⟩ := hshort'
    rw [slotFields_tweakableHashInput, slotFields_tweakableHashInput] at hfields
    exact absurd (LongDomain.of_hashDomainFields_eq hlong hfields.symm) hnotlong'
  · rw [slotFields_tweakableHashInput, slotFields_tweakableHashInput] at hfields
    obtain rfl := LongDomain.eq_of_tweakBytes_eq hlong hlong' (congrArg fieldBytes hfields)
    rfl

/-- **Two inputs of the pool that differ have disjoint own coins.** -/
theorem ownCoins_disjoint_of_ne {input input' : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins))
    (hin' : input' ∈ honestPool (coinSeeded seed coins)) (hne : input ≠ input') :
    Disjoint (ownCoins (slotFields input) (occurrenceOf input))
      (ownCoins (slotFields input') (occurrenceOf input')) :=
  Finset.disjoint_left.2 fun _ h h' ↦
    hne (eq_of_slotFields_eq_of_occurrenceOf_eq π seed coins hclean hin hin'
      (fields_eq_of_mem_ownCoins h h').1 (fields_eq_of_mem_ownCoins h h').2)

end clean

end leanSphincs.Quantum
