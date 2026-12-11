module

public import Quantum.HiddenView
public import Quantum.HonestDisclosure

@[expose] public section

/-!
# leanSphincs's hidden cells and the seed-level view lemmas

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 2: the scheme instance of the
hidden-cell hybrid of `Quantum/HiddenHybrid.lean` and `Quantum/HiddenView.lean`, as far as the
cells go. The hybrid charges, per call of the adversary, the mass of the call's input on the
hidden cells of the honest table; the view lemma bounds that mass on average over the tables once
the tables are reparametrized into public data and a hidden value. This file names leanSphincs's
hidden cells, shows which honest calls read them, and instantiates the view lemma at the two
secrets the cells carry.

* **Finiteness.** `HonestTable.equivProd`, `instFintypeHonestTable`: the honest tables (a
  permutation of the sponge state and a seed) are a finite type; `card_masterSeed`,
  `card_hashOutput`: `2^256` seeds and `2^256` randomizer keys.
* **The decomposed table** `DecomposedTable`: the keys, the inner permutation and the seed, the
  table on which the hybrid's reparametrizations act; `decomposedTable θ` is the honest table with
  the view `spongePerm keys inner` (`Quantum/Decomposition.lean`). `decomposedTableEquiv`: a
  decomposed table is an honest table and its keys, bijectively, so
  `inv_card_mul_sum_decomposedTable`: the uniform average over the decomposed tables is the
  uniform average over the honest tables. `innerRate`, `hiddenCapacity`,
  `spongeOutput_spongePerm_singleton`: a one-block call under the decomposed table reads
  `capacityKeyIn` at its block, `capacityKeyOut` at the inner rate and `rateKey` at the hidden
  capacity, and its output is the inner rate plus that `rateKey` value;
  `keysOutput_decomposedTable`: the key derivation (read to `n + 32 = 50` bytes, within one
  block), so the public parameter and `SK.prf`, are read off one `rateKey` value.
* **The bytes a block holds.** `blockSlice start count`: bytes `start` to `start + count - 1` of
  a block as a bit vector; `blockSlice_blockBits`: the slice at the position of a serialized
  value is that value.
* **The seed-keyed cells.** `seedOf block`: bytes `40` to `71` of a block, where every seed
  derivation `P ‖ ADRS ‖ S` (`keyTag ‖ ADRS ‖ S` for the key derivation) puts the seed;
  `seedCells seed`: the cells holding `seed`, exactly one seed per cell
  (`sum_indicator_seedCells`). `HonestTable.seedCell L domain`: the one absorbed cell of a seed
  derivation (its input is one block of `n + 54 = 72` bytes, `honestCell_keygen`), which holds
  the table's seed (`seedCell_mem_seedCells`); distinct derivations have distinct cells
  (`seedCell_injective`). These are the cells §3.4 never programs: the key derivation, the chain
  starts, the FORS secrets and the surrogates. A derivation read to more than one block squeezes
  further blocks, each a further round of the sponge from a state whose capacity is hidden; those
  squeeze cells are the subject of `Quantum/SeedStage.lean`.
* **The `SK.prf`-keyed cells.** `prfOf block`: bytes `0` to `31`, where a randomizer hash
  `SK.prf ‖ P ‖ M'` puts the key; `prfKeyCells prf`, one key per cell
  (`sum_indicator_prfKeyCells`); `HonestTable.randomizerCell L message`, the one cell of a
  randomizer hash (`32 + n + 78 = 128` bytes, `honestCell_randomizer`), holds the table's
  `SK.prf` (`randomizerCell_mem_prfKeyCells`).
* **The digest cells.** `randomnessOf block`: bytes `0` to `n - 1`, read big-endian, where a
  digest call `R ‖ P ‖ root ‖ M'` puts its randomness; `digestCells randomness`;
  `HonestTable.digestCell L message randomness`, the one cell of a digest call (`3 n + 78 = 132`
  bytes, `honestCell_digest`), holds its randomness (`digestCell_mem_digestCells`). The
  digest cells of the walk's attempts are read by the challenger as classical read ports (§3.3),
  not hidden; the randomness a cell holds is what the read-mass charge of §3.6 and the events of
  §3.5 are stated with.
* **The view lemmas.** `seedHiddenCells seed`, `prfHiddenCells prf`: the hidden sets with the
  `capacityKeyIn` cells holding a seed, respectively a randomizer key, and no other cells;
  `avg_hiddenMass_seedCells_le`, `avg_hiddenMass_prfKeyCells_le`: for a reparametrization
  `e : Θ ≃ P × MasterSeed` (respectively `× HashOutput`) on whose good set `G` the run is a
  function of the public part, the hidden mass of the `j`-th call at the cells holding the
  table's seed (respectively its `SK.prf`) is at most `2^-256` on average, plus the fraction of
  tables outside `G`.

**What is not here.** The reparametrizations `e` themselves: the exchange of the `rateKey` values
at the hidden capacities of the seed derivations with fresh uniform slots (after which the
derivations' outputs, hence the chain starts, the FORS secrets, the surrogates, the parameter and
`SK.prf`, are public data), the good set on which no public computation reads a key at a hidden
cell, and the bound on its complement. The hidden sets above name the `capacityKeyIn` cells only;
the `capacityKeyOut` cells at the inner rates and the `rateKey` cells at the hidden capacities of
the seed derivations are charged with the reparametrization, where their collisions are counted.
Both belong to the next part of S3.

**Status.** This file states no security bound: it names cells and instantiates the generic view
lemma. No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open Matrix
open scoped Kronecker ENNReal ComplexOrder

universe u v w
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable [Params]

/-! ## Finiteness of the honest table -/

/-- The honest table as its two fields. -/
def HonestTable.equivProd : HonestTable ≃ Equiv.Perm SpongeState × MasterSeed where
  toFun L := (L.view, L.seed)
  invFun pair := .ofView pair.1 pair.2
  left_inv L := by
    obtain ⟨⟨hashes, seed⟩, view, hashes_eq⟩ := L
    change hashes = viewHashes view at hashes_eq
    subst hashes_eq
    rfl
  right_inv _ := rfl

instance instFintypeHonestTable : Fintype HonestTable :=
  Fintype.ofEquiv _ HonestTable.equivProd.symm

instance instNonemptyHonestTable : Nonempty HonestTable := ⟨.ofView (Equiv.refl _) 0⟩

theorem card_masterSeed : Fintype.card MasterSeed = 2 ^ 256 := Fintype.card_bitVec 256

theorem card_hashOutput : Fintype.card HashOutput = 2 ^ 256 := Fintype.card_bitVec 256

/-! ## The decomposed table -/

/-- The honest table in decomposed form: the keys, the inner permutation and the seed. -/
abbrev DecomposedTable : Type :=
  SpongeKeys RateBits CapacityBits × Equiv.Perm SpongeState × MasterSeed

/-- The honest table of a decomposed table: its view is `spongePerm keys inner`. -/
def decomposedTable (θ : DecomposedTable) : HonestTable := .ofView (spongePerm θ.1 θ.2.1) θ.2.2

theorem decomposedTable_view (θ : DecomposedTable) :
    (decomposedTable θ).view = spongePerm θ.1 θ.2.1 :=
  rfl

theorem decomposedTable_seed (θ : DecomposedTable) : (decomposedTable θ).seed = θ.2.2 :=
  rfl

/-- A decomposed table is an honest table and its keys, bijectively: the inner permutation of
the view `φ` at the keys `keys` is `spongePermEquivOfKeys keys ⁻¹ φ`. -/
def decomposedTableEquiv : DecomposedTable ≃ HonestTable × SpongeKeys RateBits CapacityBits where
  toFun θ := (decomposedTable θ, θ.1)
  invFun pair := (pair.2, (spongePermEquivOfKeys pair.2).symm pair.1.view, pair.1.seed)
  left_inv θ :=
    Prod.ext rfl (Prod.ext ((spongePermEquivOfKeys θ.1).symm_apply_apply θ.2.1) rfl)
  right_inv pair := by
    obtain ⟨⟨⟨hashes, seed⟩, view, hashes_eq⟩, keys⟩ := pair
    change hashes = viewHashes view at hashes_eq
    subst hashes_eq
    exact Prod.ext (congrArg (fun view ↦ HonestTable.ofView view seed)
      ((spongePermEquivOfKeys keys).apply_symm_apply view)) rfl

theorem decomposedTableEquiv_apply (θ : DecomposedTable) :
    decomposedTableEquiv θ = (decomposedTable θ, θ.1) :=
  rfl

/-- A sum over the decomposed tables of a function of the honest table counts every honest table
once per choice of keys. -/
theorem sum_decomposedTable {M : Type} [AddCommMonoid M] (f : HonestTable → M) :
    ∑ θ : DecomposedTable, f (decomposedTable θ) =
      Fintype.card (SpongeKeys RateBits CapacityBits) • ∑ L, f L := by
  rw [Fintype.sum_equiv decomposedTableEquiv (fun θ ↦ f (decomposedTable θ)) (fun pair ↦ f pair.1)
    (fun _ ↦ rfl), Fintype.sum_prod_type, smul_sum]
  simp only [sum_const, card_univ]

/-- **The uniform average over the decomposed tables is the uniform average over the honest
tables.** -/
theorem inv_card_mul_sum_decomposedTable (f : HonestTable → ℝ≥0∞) :
    (Fintype.card DecomposedTable : ℝ≥0∞)⁻¹ * ∑ θ : DecomposedTable, f (decomposedTable θ) =
      (Fintype.card HonestTable : ℝ≥0∞)⁻¹ * ∑ L, f L := by
  have hkeys : (Fintype.card (SpongeKeys RateBits CapacityBits) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htable : (Fintype.card HonestTable : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_decomposedTable, Fintype.card_congr decomposedTableEquiv, Fintype.card_prod,
    nsmul_eq_mul, Nat.cast_mul, ENNReal.mul_inv (Or.inl htable) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, ← mul_assoc (_ : ℝ≥0∞)⁻¹ (Fintype.card (SpongeKeys RateBits CapacityBits) : ℝ≥0∞),
    ENNReal.inv_mul_cancel hkeys (ENNReal.natCast_ne_top _), one_mul]

/-! ## The bytes a block holds -/

theorem inputBit_append_right (bytes rest : List UInt8) (j : ℕ) (hj : 8 * bytes.length ≤ j) :
    inputBit (bytes ++ rest) j = inputBit rest (j - 8 * bytes.length) := by
  unfold inputBit
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), show j / 8 - bytes.length = (j - 8 * bytes.length) / 8
      by omega, show j % 8 = (j - 8 * bytes.length) % 8 by omega]

/-- **Bytes `start` to `start + count - 1` of a block**, as a little-endian bit vector. -/
def blockSlice (start count : ℕ) (hcount : 8 * (start + count) ≤ rateBits) (block : RateBits) :
    BitVec (8 * count) :=
  (bitsEquiv (8 * count)).symm fun j ↦ block ⟨8 * start + j, by omega⟩

theorem getLsbD_blockSlice (start count : ℕ) (hcount : 8 * (start + count) ≤ rateBits)
    (block : RateBits) (j : ℕ) (hj : j < 8 * count) :
    (blockSlice start count hcount block).getLsbD j =
      decide (block ⟨8 * start + j, by omega⟩ = 1) :=
  getLsbD_bitsEquiv_symm _ _ j hj

/-- The slice of a block of bytes at the position of a serialized value is the value. -/
theorem blockSlice_blockBits (start count : ℕ) (hcount : 8 * (start + count) ≤ rateBits)
    (front : List UInt8) (hfront : front.length = start) (value : BitVec (8 * count))
    (rest : List UInt8) :
    blockSlice start count hcount (blockBits (front ++ (bytesLE count value ++ rest))) = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_blockSlice _ _ _ _ j hj, blockBits_apply, Fin.val_mk,
    inputBit_append_right _ _ _ (by omega), hfront, show 8 * start + j - 8 * start = j by omega,
    inputBit_append_left _ _ j (by rw [bytesLE, List.length_ofFn]; omega),
    inputBit_bytesLE _ _ j hj]
  simp only [bitOf_eq_one_iff, Bool.decide_eq_true]

/-! ## The seed-keyed cells -/

/-- **The seed a block holds**: its bytes `40` to `71`, where every seed derivation
`P ‖ ADRS ‖ S` (`keyTag ‖ ADRS ‖ S` for the key derivation) puts the seed. -/
def seedOf (block : RateBits) : MasterSeed := blockSlice 40 32 (by decide) block

/-- The cells holding the seed `seed`. -/
def seedCells (seed : MasterSeed) : Set RateBits := {block | seedOf block = seed}

/-- A cell holds exactly one seed. -/
theorem sum_indicator_seedCells (block : RateBits) :
    ∑ seed, (seedCells seed).indicator (fun _ ↦ (1 : ℝ≥0∞)) block = 1 := by
  have h : ∀ seed, (seedCells seed).indicator (fun _ ↦ (1 : ℝ≥0∞)) block =
      if seedOf block = seed then 1 else 0 := fun seed ↦ by
    by_cases hs : seedOf block = seed
    · rw [Set.indicator_of_mem hs]
      simp [hs]
    · rw [Set.indicator_of_notMem hs]
      simp [hs]
  simp only [h, sum_ite_eq, mem_univ, ite_true]

theorem length_keygenPrefix (parameter : PublicParameter) (domain : KeygenDomain) :
    (bytesLE hashBytes parameter ++ fieldBytes (keygenDomainFields domain)).length = 40 := by
  rw [List.length_append, length_bytesLE_parameter, fieldBytes_length, hashBytes_eq]

/-- The padded block of a seed derivation holds its seed. -/
theorem seedOf_padBlock_keygenHashInput (first : UInt8) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    seedOf (blockBits (padBlock first (keygenHashInput parameter domain seed))) = seed := by
  rw [seedOf, padBlock_eq_append _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide),
    keygenHashInput, List.append_assoc]
  exact blockSlice_blockBits 40 32 (by decide) _ (length_keygenPrefix parameter domain) seed _


/-! ## One-block calls -/

theorem slotPadding_randomizer (message : Message) : slotPadding (.randomizer message) = padFirst :=
  rfl

theorem slotPadding_digest (randomness : Randomness) (message : Message) :
    slotPadding (.digest randomness message) = padFirst :=
  rfl

/-- The sponge tail of a one-block input is its padded block. -/
theorem spongeTail_blocks_of_lt (φ : Equiv.Perm SpongeState) (first : UInt8) (input : HashInput)
    (hlength : input.length < rate) :
    spongeTail φ (blocks first input) = [blockBits (padBlock first input)] := by
  rw [blocks_of_lt first input hlength, spongeTail_cons, spongeTailFrom_nil]

/-- The output of the sponge at a single block from the zero state: the rate of the image of
`(block, 0)`. -/
theorem spongeOutput_singleton {Rate Capacity : Type} [AddCommGroup Rate] [AddCommGroup Capacity]
    (φ : Equiv.Perm (Rate × Capacity)) (block : Rate) :
    spongeOutput φ [block] = (φ (block, 0)).1 := by
  simp [spongeOutput, absorbBlocks, absorbFrom, absorbStep]

/-- **The inner rate of a one-block call** under the decomposed table: the rate of
`inner (block, capacityKeyIn block)`, the state between the first capacity round and the second
(design note §3.2). -/
def innerRate (keys : SpongeKeys RateBits CapacityBits) (inner : Equiv.Perm SpongeState)
    (block : RateBits) : RateBits :=
  (inner (block, keys.capacityKeyIn block)).1

/-- **The hidden capacity of a one-block call**: the capacity at which `rateKey` is read, the
capacity of `inner (block, capacityKeyIn block)` shifted by `capacityKeyOut` at the inner
rate. -/
def hiddenCapacity (keys : SpongeKeys RateBits CapacityBits) (inner : Equiv.Perm SpongeState)
    (block : RateBits) : CapacityBits :=
  (inner (block, keys.capacityKeyIn block)).2 + keys.capacityKeyOut (innerRate keys inner block)

/-- The output of a one-block call under the decomposed table: the inner rate plus `rateKey` at
the hidden capacity. -/
theorem spongeOutput_spongePerm_singleton (keys : SpongeKeys RateBits CapacityBits)
    (inner : Equiv.Perm SpongeState) (block : RateBits) :
    spongeOutput (spongePerm keys inner) [block] =
      innerRate keys inner block + keys.rateKey (hiddenCapacity keys inner block) := by
  rw [spongeOutput_singleton, spongePerm_apply]
  simp only [zero_add, innerRate, hiddenCapacity]

namespace HonestTable

variable (L : HonestTable)

/-- Keccak-256 of a one-block input: the first `256` bits of the output at its padded block. -/
theorem keccakValue_of_lt (input : HashInput) (hlength : input.length < rate) :
    L.keccakValue input =
      rateOutput hashOutputBits (by decide)
        (spongeOutput L.view [blockBits (padBlock padFirst input)]) := by
  rw [keccakValue_eq, blocks_of_lt _ _ hlength]

/-- SHAKE256 of a one-block input, read to the bytes of `read`: the squeeze from its padded
block. -/
theorem shakeValue_of_lt (input : HashInput) (read : ShakeRead) (hlength : input.length < rate) :
    L.shakeValue input read =
      squeezeReading L.view [blockBits (padBlock shakePadFirst input)] read.bytes := by
  rw [shakeValue_eq, blocks_of_lt _ _ hlength]

/-- The key derivation is read to `n + 32 = 50` bytes, within one block. -/
theorem keysBytes_le : 8 * ShakeRead.bytes .keys ≤ rateBits := by
  rw [ShakeRead.bytes, hashBytes_eq]
  decide

/-- SHAKE256 of a one-block input read to at most one block: the reading of the output rate at
its padded block. -/
theorem shakeValue_of_lt_of_le (input : HashInput) (read : ShakeRead)
    (hlength : input.length < rate) (hbytes : 8 * read.bytes ≤ rateBits) :
    L.shakeValue input read =
      rateReading read.bytes hbytes
        (spongeOutput L.view [blockBits (padBlock shakePadFirst input)]) := by
  rw [shakeValue_of_lt _ _ _ hlength, squeezeReading_eq_rateReading]

/-! ## The seed derivations' cells -/

/-- The parameter of a seed derivation's input: `keyTag` for the key derivation, the key's
parameter `P` otherwise. -/
def keygenParameter : KeygenDomain → PublicParameter
  | .keys => keyTag
  | _ => L.parameter

theorem honestInput_keygen (domain : KeygenDomain) :
    L.honestInput (.keygen domain) =
      some (keygenHashInput (L.keygenParameter domain) domain L.seed) := by
  cases domain <;> rfl

/-- **The absorbed cell of a seed derivation**: the padded block of `P ‖ ADRS ‖ S` with the
SHAKE256 padding. Its input is one block of `n + 54 = 72` bytes, so it is the one cell of the
call's absorption; a call read to more than one block squeezes further cells. -/
def seedCell (domain : KeygenDomain) : RateBits :=
  blockBits (padBlock (slotPadding (.keygen domain))
    (keygenHashInput (L.keygenParameter domain) domain L.seed))

theorem honestCell_keygen (domain : KeygenDomain) :
    L.honestCell (.keygen domain) = some [L.seedCell domain] := by
  rw [honestCell, honestInput_keygen, Option.map_some, cell, seedCell,
    spongeTail_blocks_of_lt _ _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide)]

/-- Every seed derivation's cell holds the table's seed. -/
theorem seedCell_mem_seedCells (domain : KeygenDomain) : L.seedCell domain ∈ seedCells L.seed :=
  seedOf_padBlock_keygenHashInput _ _ _ _

/-- **The key derivation under the decomposed table** is read off `rateKey` at the hidden
capacity of its cell: the public parameter and `SK.prf` are functions of the inner rate and of
that one `rateKey` value (the derivation is read to `50` bytes, within the first rate). -/
theorem keysOutput_decomposedTable (θ : DecomposedTable) :
    (decomposedTable θ).keysOutput =
      rateReading (ShakeRead.bytes .keys) keysBytes_le
        (innerRate θ.1 θ.2.1 ((decomposedTable θ).seedCell .keys) +
          θ.1.rateKey (hiddenCapacity θ.1 θ.2.1 ((decomposedTable θ).seedCell .keys))) := by
  rw [SeededHashes.keysOutput,
    shakeValue_of_lt_of_le _ _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide)
      keysBytes_le,
    decomposedTable_view, spongeOutput_spongePerm_singleton]
  rfl

/-- Distinct seed derivations have distinct cells. -/
theorem seedCell_injective : Function.Injective L.seedCell := by
  intro domain domain' h
  have := L.honestCell_injective (L.honestCell_keygen domain) (h ▸ L.honestCell_keygen domain')
  exact Slot.keygen.inj this

/-! ## The randomizer cells -/

/-- **The cell of a randomizer hash** `PRF_msg(SK.prf, P, M')`: the padded block of its
`32 + n + 78 = 128`-byte input. -/
def randomizerCell (message : Message) : RateBits :=
  blockBits (padBlock padFirst (randomizerHashInput L.prf L.parameter message))

theorem honestCell_randomizer (message : Message) :
    L.honestCell (.randomizer message) = some [L.randomizerCell message] := by
  rw [honestCell, SeededHashes.honestInput, Option.map_some, cell, randomizerCell,
    slotPadding_randomizer,
    spongeTail_blocks_of_lt _ _ _ (by rw [length_randomizerHashInput, hashBytes_eq]; decide)]

/-! ## The digest cells -/

/-- **The cell of a digest call** `H_msg(R, P, root, M')`: the padded block of its
`3 n + 78 = 132`-byte input. -/
def digestCell (message : Message) (randomness : Randomness) : RateBits :=
  blockBits (padBlock padFirst (messageDigestInput L.parameter L.root message randomness))

theorem honestCell_digest (message : Message) (randomness : Randomness) :
    L.honestCell (.digest randomness message) = some [L.digestCell message randomness] := by
  rw [honestCell, SeededHashes.honestInput, Option.map_some, cell, digestCell,
    slotPadding_digest,
    spongeTail_blocks_of_lt _ _ _ (by rw [length_messageDigestInput, hashBytes_eq]; decide)]

end HonestTable

/-! ## The `SK.prf`-keyed cells -/

/-- **The randomizer key a block holds**: its bytes `0` to `31`, where a randomizer hash
`SK.prf ‖ P ‖ M'` puts `SK.prf`. -/
def prfOf (block : RateBits) : HashOutput := blockSlice 0 32 (by decide) block

/-- The cells holding the randomizer key `prf`. -/
def prfKeyCells (prf : HashOutput) : Set RateBits := {block | prfOf block = prf}

/-- A cell holds exactly one randomizer key. -/
theorem sum_indicator_prfKeyCells (block : RateBits) :
    ∑ prf, (prfKeyCells prf).indicator (fun _ ↦ (1 : ℝ≥0∞)) block = 1 := by
  have h : ∀ prf, (prfKeyCells prf).indicator (fun _ ↦ (1 : ℝ≥0∞)) block =
      if prfOf block = prf then 1 else 0 := fun prf ↦ by
    by_cases hp : prfOf block = prf
    · rw [Set.indicator_of_mem hp]
      simp [hp]
    · rw [Set.indicator_of_notMem hp]
      simp [hp]
  simp only [h, sum_ite_eq, mem_univ, ite_true]

/-- The padded block of a randomizer hash holds its key. -/
theorem prfOf_padBlock_randomizerHashInput (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    prfOf (blockBits (padBlock padFirst (randomizerHashInput prf parameter message))) = prf := by
  rw [prfOf, padBlock_eq_append _ _ (by rw [length_randomizerHashInput, hashBytes_eq]; decide),
    randomizerHashInput, List.append_assoc, List.append_assoc,
    ← List.nil_append (bytesLE 32 prf ++ _)]
  exact blockSlice_blockBits 0 32 (by decide) [] rfl prf _

/-- The honest randomizer cells hold the table's `SK.prf`. -/
theorem HonestTable.randomizerCell_mem_prfKeyCells (L : HonestTable) (message : Message) :
    L.randomizerCell message ∈ prfKeyCells L.prf :=
  prfOf_padBlock_randomizerHashInput _ _ _

/-! ## The randomness a digest cell holds -/

/-- **The randomness a block holds**: its bytes `0` to `n - 1`, read big-endian, where a digest
call `R ‖ P ‖ root ‖ M'` puts `R`. -/
def randomnessOf (block : RateBits) : Randomness :=
  randomnessOfBytes ((blockBytes block).take hashBytes)

/-- The cells holding the randomness `randomness`. -/
def digestCells (randomness : Randomness) : Set RateBits :=
  {block | randomnessOf block = randomness}

/-- A cell holds exactly one randomness. -/
theorem sum_indicator_digestCells (block : RateBits) :
    ∑ randomness, (digestCells randomness).indicator (fun _ ↦ (1 : ℝ≥0∞)) block = 1 := by
  have h : ∀ randomness, (digestCells randomness).indicator (fun _ ↦ (1 : ℝ≥0∞)) block =
      if randomnessOf block = randomness then 1 else 0 := fun randomness ↦ by
    by_cases hr : randomnessOf block = randomness
    · rw [Set.indicator_of_mem hr]
      simp [hr]
    · rw [Set.indicator_of_notMem hr]
      simp [hr]
  simp only [h, sum_ite_eq, mem_univ, ite_true]

/-- The padded block of a digest call holds its randomness. -/
theorem randomnessOf_padBlock_messageDigestInput (parameter : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) :
    randomnessOf (blockBits (padBlock padFirst
      (messageDigestInput parameter root message randomness))) = randomness := by
  have hlength : (messageDigestInput parameter root message randomness).length < rate := by
    rw [length_messageDigestInput, hashBytes_eq]
    decide
  rw [randomnessOf, blockBytes_blockBits _ (length_padBlock _ _ hlength),
    padBlock_eq_append _ _ hlength, messageDigestInput, List.append_assoc, List.append_assoc,
    List.append_assoc, List.take_left' (length_bytesBE_randomness randomness),
    randomnessOfBytes_bytesBE]

/-- The honest digest cells hold their randomness. -/
theorem HonestTable.digestCell_mem_digestCells (L : HonestTable) (message : Message)
    (randomness : Randomness) : L.digestCell message randomness ∈ digestCells randomness :=
  randomnessOf_padBlock_messageDigestInput _ _ _ _

/-! ## The seed-level and key-level view lemmas -/

section view

variable {Memory : Type} [Fintype Memory] [DecidableEq Memory] {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- **The hidden sets of a seed**: the `capacityKeyIn` cells holding `seed`, which contain the
cell of every seed derivation (`HonestTable.seedCell_mem_seedCells`). -/
def seedHiddenCells (seed : MasterSeed) : HiddenCells RateBits CapacityBits :=
  ⟨seedCells seed, ∅, ∅⟩

theorem seedHiddenCells_multiplicity : HiddenCells.Multiplicity seedHiddenCells 1 :=
  ⟨fun block ↦ (sum_indicator_seedCells block).le, fun _ ↦ by simp [seedHiddenCells],
    fun _ ↦ by simp [seedHiddenCells]⟩

/-- **The seed-level view lemma.** Reparametrize the uniformly drawn tables by
`e : Θ ≃ P × MasterSeed` into public data and the seed. If, on the tables of `G`, the run is the
program `x p` from `ρ p` for the public data `p`, the hidden mass of the `j`-th call of the
programmed runtime at the cells holding the table's seed, averaged over the tables, is at most
`2^-256` plus the fraction of tables outside `G`. -/
theorem avg_hiddenMass_seedCells_le {Θ P : Type} [Fintype Θ] [Fintype P]
    (e : Θ ≃ P × MasterSeed) (memory₀ : Memory)
    (xθ : Θ → QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρθ : Θ → Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
      (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρθ : ∀ θ, (ρθ θ).PosSemidef) (hρθ₁ : ∀ θ, ENNReal.ofReal (ρθ θ).trace.re ≤ 1)
    (x : P → QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρ : P → Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
      (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρ : ∀ p, (ρ p).PosSemidef) (hρ₁ : ∀ p, ENNReal.ofReal (ρ p).trace.re ≤ 1)
    (G : Finset Θ) (hG : ∀ θ ∈ G, xθ θ = x (e θ).1 ∧ ρθ θ = ρ (e θ).1) (j : ℕ) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, (programmedRuntime RateBits CapacityBits memory₀).queryWeight
        I (hiddenMass (seedHiddenCells (e θ).2)) (xθ θ) (ρθ θ) j ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ +
        (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ - G.card : ℕ) : ℝ≥0∞) := by
  have h := avg_hiddenMass_le_of_multiplicity I e seedHiddenCells seedHiddenCells_multiplicity
    memory₀ xθ ρθ hρθ hρθ₁ x ρ hρ hρ₁ G hG j
  rwa [card_masterSeed, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **The hidden sets of a randomizer key**: the `capacityKeyIn` cells holding `prf`, which
contain the cell of every randomizer hash (`HonestTable.randomizerCell_mem_prfKeyCells`). -/
def prfHiddenCells (prf : HashOutput) : HiddenCells RateBits CapacityBits :=
  ⟨prfKeyCells prf, ∅, ∅⟩

theorem prfHiddenCells_multiplicity : HiddenCells.Multiplicity prfHiddenCells 1 :=
  ⟨fun block ↦ (sum_indicator_prfKeyCells block).le, fun _ ↦ by simp [prfHiddenCells],
    fun _ ↦ by simp [prfHiddenCells]⟩

/-- **The key-level view lemma** for `SK.prf`: for a reparametrization `e : Θ ≃ P × HashOutput`
whose hidden coordinate is the randomizer key, the hidden mass of the `j`-th call at the cells
holding the table's `SK.prf` is at most `2^-256` on average, plus the fraction of tables outside
`G`. -/
theorem avg_hiddenMass_prfKeyCells_le {Θ P : Type} [Fintype Θ] [Fintype P]
    (e : Θ ≃ P × HashOutput) (memory₀ : Memory)
    (xθ : Θ → QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρθ : Θ → Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
      (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρθ : ∀ θ, (ρθ θ).PosSemidef) (hρθ₁ : ∀ θ, ENNReal.ofReal (ρθ θ).trace.re ≤ 1)
    (x : P → QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρ : P → Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
      (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρ : ∀ p, (ρ p).PosSemidef) (hρ₁ : ∀ p, ENNReal.ofReal (ρ p).trace.re ≤ 1)
    (G : Finset Θ) (hG : ∀ θ ∈ G, xθ θ = x (e θ).1 ∧ ρθ θ = ρ (e θ).1) (j : ℕ) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, (programmedRuntime RateBits CapacityBits memory₀).queryWeight
        I (hiddenMass (prfHiddenCells (e θ).2)) (xθ θ) (ρθ θ) j ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ +
        (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ - G.card : ℕ) : ℝ≥0∞) := by
  have h := avg_hiddenMass_le_of_multiplicity I e prfHiddenCells prfHiddenCells_multiplicity
    memory₀ xθ ρθ hρθ hρθ₁ x ρ hρ hρ₁ G hG j
  rwa [card_hashOutput, Nat.cast_pow, Nat.cast_ofNat] at h

end view

end leanSphincs.Quantum

end
