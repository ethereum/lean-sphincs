module

public import Quantum.BitAgreement
public import Quantum.CoinLabel

@[expose] public section

/-!
# The labels of the coins, bit by bit

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
The labels of `Quantum/CoinLabel.lean` disclose whole coins; this file refines them to bit
slots (`Quantum/BitAgreement.lean`), so that a secret read off a seed derivation discloses its
window alone and the other secrets of the derivation stay undisclosed.

* **The bits of a position** (`positionBits`, through `chainBits`): the window of a chain
  start, a FORS secret or a surrogate, all the bits of the output coin of a hashed position.
  Under the ideal answers the value at a position is read off these bits alone
  (`valueAt_coinSeeded_eq_of_agreeBits`), and so is a key's message
  (`keyMessage_coinSeeded_eq_of_agreeBits`).
* **The bits of a slot** (`slotBits`): all the bits of its own coins and the bits of its payload
  (`payloadBits`); the slot's input and a key's trial input are read off the bits of the base
  and the payload bits (`slotInput_coinSeeded_eq_of_agreeBits`,
  `trialInput_coinSeeded_eq_of_agreeBits`).
* **The bit label of a `capacityKeyIn` cell** (`cellBits`): the bits of the in-range domains
  with the cell's address fields at the cell's occurrence; the label of the head block of a
  domain's input is the domain's slot's (`cellBits_headBlock_eq`). The parameter-aware label
  `cellBitsAt parameter` is the same at the blocks carrying the parameter (`CarriesParameter`,
  `cellBitsAt_headBlock`) and empty elsewhere.
* **The bit label of the hardwired cells** (`cellsLabel`, for any cell label: `coinBits` with
  `cellBits`, `coinBitsAt parameter` with `cellBitsAt parameter`): the bits of the base and the
  cell labels of the programmed `capacityKeyIn` cells, with the same bookkeeping as the coin
  label (`cellsLabel_mono`, `cellsLabel_setCell_capacityKeyIn`, `leavesLabel_cellsLabel_iff`).

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec Finset
open leanSphincs.Keccak (padFirst padBlock rate)
open leanSphincs.Concrete (leafOfNat childTree leafPayload nodePayload rootsPayload rootTree)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The bits of a position -/

/-- **The bits of a chain position**: the window of the chain start in the key's derivation,
all the bits of the output coin of the step below at any other position. -/
def chainBits (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) :
    ℕ → Finset BitSlot
  | 0 => windowBits (.ots lay tree leaf) chain.val
  | step + 1 => bitsOf (chainCoins lay tree leaf chain (step + 1))

/-- **The bits of a position**: the window of a secret, all the bits of the coins of a hashed
position. -/
def positionBits : ValuePosition → Finset BitSlot
  | .chain lay tree leaf chain step => chainBits lay tree leaf chain step.val
  | .tree lay tree level node => bitsOf (treeCoins lay tree level.val node.val)
  | .surrogate level =>
    if keptHeight topLayer < layerHeight topLayer then
      windowBits .surrogates (level.val - keptHeight topLayer)
    else ∅
  | .forsSecret index κ leaf => windowBits (.fors index κ) leaf.val
  | .forsTree index κ height node => bitsOf (forsCoins index κ height.val node.val)
  | .forsKey index => bitsOf {outputCoin (.forsRoots index) firstOccurrence}

section values

variable (seed : MasterSeed) {coins coins' : Coins}

theorem chainValue_coinSeeded_eq_of_agreeBits (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (step : ℕ)
    (h : AgreeBits (chainBits lay tree leaf chain step) coins coins') :
    (coinSeeded seed coins).chainValue lay tree leaf chain step =
      (coinSeeded seed coins').chainValue lay tree leaf chain step := by
  cases step with
  | zero =>
    simp only [SeededHashes.chainValue, SeededHashes.chainFrom, SeededHashes.chainStart]
    exact secretOf_eq_of_agreeBits seed .chains (.ots lay tree leaf) chain.val h
  | succ step =>
    exact chainValue_coinSeeded_eq_of_agreeOn seed lay tree leaf chain (step + 1)
      ((agreeBits_bitsOf_iff _ _ _).1 h)

/-- **The value at a position is read off the position's bits.** -/
theorem valueAt_coinSeeded_eq_of_agreeBits (p : ValuePosition)
    (h : AgreeBits (positionBits p) coins coins') :
    (coinSeeded seed coins).valueAt p = (coinSeeded seed coins').valueAt p := by
  cases p with
  | chain lay tree leaf chain step =>
    exact chainValue_coinSeeded_eq_of_agreeBits seed lay tree leaf chain step.val h
  | tree lay tree level node =>
    exact valueAt_coinSeeded_eq_of_agreeOn seed (.tree lay tree level node)
      ((agreeBits_bitsOf_iff _ _ _).1 h)
  | surrogate level =>
    simp only [SeededHashes.valueAt, SeededHashes.surrogate, SeededHashes.surrogates]
    simp only [positionBits] at h
    split_ifs with hkept
    · rw [ite_eq_left hkept] at h
      exact secretOf_eq_of_agreeBits seed .surrogates .surrogates _ h
    · rfl
  | forsSecret index κ leaf =>
    simp only [SeededHashes.valueAt, SeededHashes.forsSecret]
    exact secretOf_eq_of_agreeBits seed .leaves (.fors index κ) leaf.val h
  | forsTree index κ height node =>
    exact valueAt_coinSeeded_eq_of_agreeOn seed (.forsTree index κ height node)
      ((agreeBits_bitsOf_iff _ _ _).1 h)
  | forsKey index =>
    exact valueAt_coinSeeded_eq_of_agreeOn seed (.forsKey index) ((agreeBits_bitsOf_iff _ _ _).1 h)

/-- The bits of a tree position are all the bits of its coins. -/
theorem positionBits_treePosition (lay : Layer) (tree : TreeIndex) (level node : ℕ) :
    positionBits (treePosition lay tree level node) =
      bitsOf (positionCoins (treePosition lay tree level node)) := rfl

/-- The bits of a FORS tree position are all the bits of its coins. -/
theorem positionBits_forsPosition (index : Index) (κ : FTree) (height node : ℕ) :
    positionBits (forsPosition index κ height node) =
      bitsOf (positionCoins (forsPosition index κ height node)) := rfl

/-- The bits of a key's message position are all the bits of its coins. -/
theorem positionBits_keyMessagePosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    positionBits (keyMessagePosition lay tree leaf) =
      bitsOf (positionCoins (keyMessagePosition lay tree leaf)) := by
  unfold keyMessagePosition
  split_ifs <;> rfl

/-- **A key's message is read off the bits of its message position.** -/
theorem keyMessage_coinSeeded_eq_of_agreeBits (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (h : AgreeBits (positionBits (keyMessagePosition lay tree leaf)) coins coins') :
    (coinSeeded seed coins).keyMessage lay tree leaf =
      (coinSeeded seed coins').keyMessage lay tree leaf := by
  rw [positionBits_keyMessagePosition, agreeBits_bitsOf_iff] at h
  exact keyMessage_coinSeeded_eq_of_agreeOn seed lay tree leaf h

/-- The keys are read off the bits of the base. -/
theorem parameter_coinSeeded_eq_of_agreeBits (h : AgreeBits (bitsOf base) coins coins') :
    (coinSeeded seed coins).parameter = (coinSeeded seed coins').parameter :=
  parameter_coinSeeded_eq_of_agreeOn seed ((agreeBits_bitsOf_iff _ _ _).1 h)

theorem publicKey_coinSeeded_eq_of_agreeBits (h : AgreeBits (bitsOf base) coins coins') :
    (coinSeeded seed coins).publicKey = (coinSeeded seed coins').publicKey :=
  publicKey_coinSeeded_eq_of_agreeOn seed ((agreeBits_bitsOf_iff _ _ _).1 h)

theorem prf_coinSeeded_eq_of_agreeBits (h : AgreeBits (bitsOf base) coins coins') :
    (coinSeeded seed coins).prf = (coinSeeded seed coins').prf :=
  prf_coinSeeded_eq_of_agreeOn seed ((agreeBits_bitsOf_iff _ _ _).1 h)

theorem root_coinSeeded_eq_of_agreeBits (h : AgreeBits (bitsOf base) coins coins') :
    (coinSeeded seed coins).root = (coinSeeded seed coins').root :=
  root_coinSeeded_eq_of_agreeOn seed ((agreeBits_bitsOf_iff _ _ _).1 h)

end values

/-! ## The bits of a slot -/

/-- **The bits of the payload of a domain**: the bits of the values at its payload positions,
of the key's message position for an encoding. -/
def payloadBits : HashDomain → Finset BitSlot
  | .chain lay tree leaf chain step => positionBits (chainPosition lay tree leaf chain step.val)
  | .leaf lay tree leaf =>
    univ.biUnion fun chain ↦ positionBits (chainPosition lay tree leaf chain (chainLength - 1))
  | .node lay tree level nodeIdx =>
    if level ≤ keptHeight lay then
      positionBits (treePosition lay tree (level - 1) (2 * nodeIdx)) ∪
        positionBits (treePosition lay tree (level - 1) (2 * nodeIdx + 1))
    else positionBits (treePosition lay tree (level - 1) 0) ∪
      positionBits (surrogatePosition (level - 1))
  | .encoding lay tree leaf => positionBits (keyMessagePosition lay tree leaf)
  | .forsLeaf index κ leaf => positionBits (.forsSecret index κ leaf)
  | .forsNode index κ level node =>
    positionBits (forsPosition index κ level.val (2 * node.val)) ∪
      positionBits (forsPosition index κ level.val (2 * node.val + 1))
  | .forsRoots index => univ.biUnion fun κ ↦ positionBits (forsPosition index κ forsHeight 0)

/-- **The bits of a slot at an occurrence**: all the bits of its own coins and its payload's
bits. -/
@[irreducible] def slotBits (domain : HashDomain) (occurrence : Fin maxVisits) :
    Finset BitSlot :=
  bitsOf (ownCoins (hashDomainFields domain) occurrence) ∪ payloadBits domain

theorem ownBits_subset_slotBits (domain : HashDomain) (occurrence : Fin maxVisits) :
    bitsOf (ownCoins (hashDomainFields domain) occurrence) ⊆ slotBits domain occurrence := by
  unfold slotBits
  exact Finset.subset_union_left

theorem payloadBits_subset_slotBits (domain : HashDomain) (occurrence : Fin maxVisits) :
    payloadBits domain ⊆ slotBits domain occurrence := by
  unfold slotBits
  exact Finset.subset_union_right

theorem nameBits_outputCoin_subset_slotBits (domain : HashDomain) (occurrence : Fin maxVisits) :
    nameBits (outputCoin domain occurrence) ⊆ slotBits domain occurrence :=
  (nameBits_subset_bitsOf (mem_ownCoins _ _ _ _)).trans (ownBits_subset_slotBits domain occurrence)

section inputs

variable (seed : MasterSeed) {coins coins' : Coins}

/-- The payload of a node slot is read off its payload bits. -/
theorem slotPayloadFrom_node_coinSeeded_eq_of_agreeBits (lay : Layer) (tree : TreeIndex)
    (level nodeIdx : ℕ) (h : AgreeBits (payloadBits (.node lay tree level nodeIdx)) coins coins') :
    slotPayloadFrom (coinSeeded seed coins).valueAt (.hash (.node lay tree level nodeIdx)) =
      slotPayloadFrom (coinSeeded seed coins').valueAt (.hash (.node lay tree level nodeIdx)) := by
  refine slotPayloadFrom_congr ?_
  simp only [PayloadIn, payloadBits] at h ⊢
  split_ifs at h ⊢ with hlevel
  · exact ⟨valueAt_coinSeeded_eq_of_agreeBits seed (treePosition lay tree (level - 1) (2 * nodeIdx))
        (h.mono Finset.subset_union_left),
      valueAt_coinSeeded_eq_of_agreeBits seed (treePosition lay tree (level - 1) (2 * nodeIdx + 1))
        (h.mono Finset.subset_union_right)⟩
  · exact ⟨valueAt_coinSeeded_eq_of_agreeBits seed (treePosition lay tree (level - 1) 0)
        (h.mono Finset.subset_union_left),
      valueAt_coinSeeded_eq_of_agreeBits seed (surrogatePosition (level - 1))
        (h.mono Finset.subset_union_right)⟩

/-- **The payload of a slot is read off its payload bits.** -/
theorem slotPayloadFrom_coinSeeded_eq_of_agreeBits (domain : HashDomain)
    (h : AgreeBits (payloadBits domain) coins coins') :
    slotPayloadFrom (coinSeeded seed coins).valueAt (.hash domain) =
      slotPayloadFrom (coinSeeded seed coins').valueAt (.hash domain) := by
  cases domain with
  | chain lay tree leaf chain step =>
    exact slotPayloadFrom_congr (valueAt_coinSeeded_eq_of_agreeBits seed _ h)
  | leaf lay tree leaf =>
    refine slotPayloadFrom_congr fun chain ↦ valueAt_coinSeeded_eq_of_agreeBits seed _ (h.mono ?_)
    simp only [payloadBits]
    exact Finset.subset_biUnion_of_mem
      (fun chain ↦ positionBits (chainPosition lay tree leaf chain (chainLength - 1)))
      (Finset.mem_univ chain)
  | node lay tree level nodeIdx =>
    exact slotPayloadFrom_node_coinSeeded_eq_of_agreeBits seed lay tree level nodeIdx h
  | encoding lay tree leaf =>
    show ([] : HashInput) = []
    rfl
  | forsLeaf index κ leaf =>
    exact slotPayloadFrom_congr (valueAt_coinSeeded_eq_of_agreeBits seed _ h)
  | forsNode index κ level node =>
    exact slotPayloadFrom_congr
      ⟨valueAt_coinSeeded_eq_of_agreeBits seed (forsPosition index κ level.val (2 * node.val))
          (h.mono Finset.subset_union_left),
        valueAt_coinSeeded_eq_of_agreeBits seed (forsPosition index κ level.val (2 * node.val + 1))
          (h.mono Finset.subset_union_right)⟩
  | forsRoots index =>
    refine slotPayloadFrom_congr fun κ ↦ valueAt_coinSeeded_eq_of_agreeBits seed _ (h.mono ?_)
    simp only [payloadBits]
    exact Finset.subset_biUnion_of_mem (fun κ ↦ positionBits (forsPosition index κ forsHeight 0))
      (Finset.mem_univ κ)

/-- **The input of a slot is read off the bits of the base and its payload bits.** -/
theorem slotInput_coinSeeded_eq_of_agreeBits (domain : HashDomain)
    (hbase : AgreeBits (bitsOf base) coins coins')
    (h : AgreeBits (payloadBits domain) coins coins') :
    slotInput (coinSeeded seed coins).parameter (coinSeeded seed coins).valueAt (.hash domain) =
      slotInput (coinSeeded seed coins').parameter (coinSeeded seed coins').valueAt
        (.hash domain) := by
  simp only [slotInput]
  rw [parameter_coinSeeded_eq_of_agreeBits seed hbase,
    slotPayloadFrom_coinSeeded_eq_of_agreeBits seed domain h]

/-- **A key's trial input is read off the bits of the base and of its message position.** -/
theorem trialInput_coinSeeded_eq_of_agreeBits (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (counter : ℕ) (hbase : AgreeBits (bitsOf base) coins coins')
    (h : AgreeBits (payloadBits (.encoding lay tree leaf)) coins coins') :
    (coinSeeded seed coins).trialInput lay tree leaf counter =
      (coinSeeded seed coins').trialInput lay tree leaf counter := by
  unfold SeededHashes.trialInput
  rw [parameter_coinSeeded_eq_of_agreeBits seed hbase,
    keyMessage_coinSeeded_eq_of_agreeBits seed _ _ _ h]

/-- The ideal ports of an input are read off all the bits of its own coins. -/
theorem idealPorts_eq_of_agreeBits (π : Equiv.Perm SpongeState) (input : HashInput)
    (h : AgreeBits (bitsOf (ownCoins (slotFields input) (occurrenceOf input))) coins coins') :
    idealPorts π coins input = idealPorts π coins' input :=
  idealPorts_eq_of_agreeOn π input ((agreeBits_bitsOf_iff _ _ _).1 h)

end inputs

/-! ## The bit label of the hardwired cells -/

/-- **The bit label of a `capacityKeyIn` cell**: the bits at the cell's occurrence of the
in-range domains with the cell's address fields. -/
@[irreducible] noncomputable def cellBits (block : RateBits) : Finset BitSlot :=
  open scoped Classical in
  univ.filter fun slot ↦ ∃ domain : HashDomain, domain.InRange ∧
    hashDomainFields domain = cellFields block ∧ slot ∈ slotBits domain (cellOccurrence block)

theorem mem_cellBits (block : RateBits) (slot : BitSlot) :
    slot ∈ cellBits block ↔ ∃ domain : HashDomain, domain.InRange ∧
      hashDomainFields domain = cellFields block ∧
        slot ∈ slotBits domain (cellOccurrence block) := by
  unfold cellBits
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The bit label of the head block of an in-range domain's input is its slot's bits.** -/
theorem cellBits_headBlock_eq (parameter : PublicParameter) {domain : HashDomain}
    (hrange : domain.InRange) {payload : HashInput}
    (hpayload : payload.length = payloadLength domain) :
    cellBits (headBlock (tweakableHashInput parameter domain payload)) =
      slotBits domain (occurrenceOf (tweakableHashInput parameter domain payload)) := by
  ext slot
  rw [mem_cellBits, cellFields_headBlock, cellOccurrence_headBlock parameter domain hpayload]
  constructor
  · rintro ⟨domain', hrange', hfields, hslot⟩
    rwa [Security.hashFields_injective hrange' hrange hfields] at hslot
  · exact fun h ↦ ⟨domain, hrange, rfl, h⟩

/-- **The bits of a slot are in the bit label of the cell its first port programs.** -/
theorem slotBits_subset_cellBits_headBlock (parameter : PublicParameter) {domain : HashDomain}
    (hrange : domain.InRange) {payload : HashInput}
    (hpayload : payload.length = payloadLength domain) :
    slotBits domain (occurrenceOf (tweakableHashInput parameter domain payload)) ⊆
      cellBits (headBlock (tweakableHashInput parameter domain payload)) :=
  (cellBits_headBlock_eq parameter hrange hpayload).symm.subset

/-- **A block carries a parameter**: its first `hashBytes` bytes are the parameter's. -/
def CarriesParameter (parameter : PublicParameter) (block : RateBits) : Prop :=
  (blockBytes block).take hashBytes = bytesLE hashBytes parameter

instance (parameter : PublicParameter) : DecidablePred (CarriesParameter parameter) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- The head block of a tweakable hash input carries its parameter. -/
theorem carriesParameter_headBlock (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    CarriesParameter parameter (headBlock (tweakableHashInput parameter domain payload)) := by
  unfold CarriesParameter
  rw [blockBytes_headBlock]
  split_ifs with h
  · simp only [tweakableHashInput, List.append_assoc]
    exact List.take_left' (length_bytesLE_parameter parameter)
  · rw [List.take_take, show min hashBytes rate = hashBytes by rw [hashBytes_eq]; rfl]
    simp only [tweakableHashInput, List.append_assoc]
    exact List.take_left' (length_bytesLE_parameter parameter)

/-- **The parameter-aware bit label of a cell**: its bit label when it carries the parameter,
nothing otherwise. -/
@[irreducible] noncomputable def cellBitsAt (parameter : PublicParameter) (block : RateBits) :
    Finset BitSlot :=
  if CarriesParameter parameter block then cellBits block else ∅

theorem cellBitsAt_of_carries {parameter : PublicParameter} {block : RateBits}
    (h : CarriesParameter parameter block) : cellBitsAt parameter block = cellBits block := by
  unfold cellBitsAt
  rw [ite_eq_left h]

theorem cellBitsAt_of_not_carries {parameter : PublicParameter} {block : RateBits}
    (h : ¬ CarriesParameter parameter block) : cellBitsAt parameter block = ∅ := by
  unfold cellBitsAt
  rw [ite_eq_right h]

theorem cellBitsAt_subset_cellBits (parameter : PublicParameter) (block : RateBits) :
    cellBitsAt parameter block ⊆ cellBits block := by
  unfold cellBitsAt
  split_ifs
  · exact subset_rfl
  · exact Finset.empty_subset _

/-- The parameter-aware label of the head block of a tweakable hash input is its bit label. -/
theorem cellBitsAt_headBlock (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    cellBitsAt parameter (headBlock (tweakableHashInput parameter domain payload)) =
      cellBits (headBlock (tweakableHashInput parameter domain payload)) :=
  cellBitsAt_of_carries (carriesParameter_headBlock parameter domain payload)

section label

variable (cellLabel : RateBits → Finset BitSlot)

/-- **The bit label of the hardwired cells under a cell label**: the bits of the base and the
labels of the programmed `capacityKeyIn` cells. -/
@[irreducible] noncomputable def cellsLabel (W : HardwiredCells RateBits CapacityBits) :
    Finset BitSlot :=
  open scoped Classical in
  bitsOf base ∪ univ.filter fun slot ↦ ∃ block,
    W.cell (.capacityKeyIn block) ≠ none ∧ slot ∈ cellLabel block

theorem mem_cellsLabel (W : HardwiredCells RateBits CapacityBits) (slot : BitSlot) :
    slot ∈ cellsLabel cellLabel W ↔
      slot ∈ bitsOf base ∨
        ∃ block, W.cell (.capacityKeyIn block) ≠ none ∧ slot ∈ cellLabel block := by
  unfold cellsLabel
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

theorem bitsOf_base_subset_cellsLabel (W : HardwiredCells RateBits CapacityBits) :
    bitsOf base ⊆ cellsLabel cellLabel W := by
  unfold cellsLabel
  exact Finset.subset_union_left

/-- **The bit label is monotone in the domain order.** -/
theorem cellsLabel_mono {W W' : HardwiredCells RateBits CapacityBits} (hW : DomainWithin W W') :
    cellsLabel cellLabel W ⊆ cellsLabel cellLabel W' := by
  intro slot hslot
  rw [mem_cellsLabel] at hslot ⊢
  rcases hslot with hbase | ⟨block, hblock, hslot⟩
  · exact Or.inl hbase
  · exact Or.inr ⟨block, hW (.capacityKeyIn block) hblock, hslot⟩

/-- A finer cell label gives a finer bit label. -/
theorem cellsLabel_subset {cellLabel' : RateBits → Finset BitSlot}
    (h : ∀ block, cellLabel block ⊆ cellLabel' block) (W : HardwiredCells RateBits CapacityBits) :
    cellsLabel cellLabel W ⊆ cellsLabel cellLabel' W := by
  intro slot hslot
  rw [mem_cellsLabel] at hslot ⊢
  rcases hslot with hbase | ⟨block, hblock, hslot⟩
  · exact Or.inl hbase
  · exact Or.inr ⟨block, hblock, h block hslot⟩

theorem cellsLabel_emptyHardwiredCells :
    cellsLabel cellLabel (emptyHardwiredCells RateBits CapacityBits) = bitsOf base := by
  ext slot
  rw [mem_cellsLabel]
  constructor
  · rintro (hbase | ⟨block, hblock, _⟩)
    · exact hbase
    · exact absurd (cell_emptyHardwiredCells _) hblock
  · exact Or.inl

/-- **Programming a `capacityKeyIn` cell adds its label.** -/
theorem cellsLabel_setCell_capacityKeyIn (W : HardwiredCells RateBits CapacityBits)
    (block : RateBits) (value : CapacityBits) :
    cellsLabel cellLabel (W.setCell (.capacityKeyIn block) (some value)) =
      cellsLabel cellLabel W ∪ cellLabel block := by
  ext slot
  rw [Finset.mem_union, mem_cellsLabel, mem_cellsLabel]
  constructor
  · rintro (hbase | ⟨b, hb, hslot⟩)
    · exact Or.inl (Or.inl hbase)
    · by_cases hbb : b = block
      · subst hbb
        exact Or.inr hslot
      · refine Or.inl (Or.inr ⟨b, ?_, hslot⟩)
        rwa [SpongeDatabaseRegister.cell_setCell_of_ne _ (fun h ↦ hbb (by cases h; rfl))] at hb
  · rintro ((hbase | ⟨b, hb, hslot⟩) | hslot)
    · exact Or.inl hbase
    · by_cases hbb : b = block
      · subst hbb
        refine Or.inr ⟨b, ?_, hslot⟩
        rw [SpongeDatabaseRegister.cell_setCell_self]
        exact Option.some_ne_none _
      · refine Or.inr ⟨b, ?_, hslot⟩
        rwa [SpongeDatabaseRegister.cell_setCell_of_ne _ (fun h ↦ hbb (by cases h; rfl))]
    · refine Or.inr ⟨block, ?_, hslot⟩
      rw [SpongeDatabaseRegister.cell_setCell_self]
      exact Option.some_ne_none _

/-- Programming a cell that is not a `capacityKeyIn` cell leaves the bit label. -/
theorem cellsLabel_setCell_of_ne (W : HardwiredCells RateBits CapacityBits)
    (cell : SpongeCell RateBits CapacityBits) (hcell : ∀ block, cell ≠ .capacityKeyIn block)
    (value : Option cell.Value) :
    cellsLabel cellLabel (W.setCell cell value) = cellsLabel cellLabel W := by
  ext slot
  rw [mem_cellsLabel, mem_cellsLabel]
  refine or_congr_right (exists_congr fun block ↦ and_congr_left' ?_)
  rw [SpongeDatabaseRegister.cell_setCell_of_ne _ (hcell block).symm]

theorem cellsLabel_setCell_capacityKeyOut (W : HardwiredCells RateBits CapacityBits)
    (rateMid : RateBits) (value : Option CapacityBits) :
    cellsLabel cellLabel (W.setCell (.capacityKeyOut rateMid) value) = cellsLabel cellLabel W :=
  cellsLabel_setCell_of_ne cellLabel W (.capacityKeyOut rateMid) (fun _ h ↦ by cases h) value

theorem cellsLabel_setCell_rateKey (W : HardwiredCells RateBits CapacityBits)
    (capacity : CapacityBits) (value : Option RateBits) :
    cellsLabel cellLabel (W.setCell (.rateKey capacity) value) = cellsLabel cellLabel W :=
  cellsLabel_setCell_of_ne cellLabel W (.rateKey capacity) (fun _ h ↦ by cases h) value

/-- **A program port leaves the bit label exactly when it is a `capacityKeyIn` port at a cell
whose label is not disclosed**, once the bits of the base are disclosed. -/
theorem leavesLabel_cellsLabel_iff {disclosed : Finset BitSlot}
    (hbase : bitsOf base ⊆ disclosed) (port : ProgramPort RateBits CapacityBits) :
    LeavesLabel (cellsLabel cellLabel) disclosed (.inr port : HardwiredSpec.Port) ↔
      ∃ block value, port = .programCapacityKeyIn block value ∧
        ¬ cellLabel block ⊆ disclosed := by
  constructor
  · intro h
    cases port with
    | programCapacityKeyIn block value =>
      refine ⟨block, value, rfl, fun hsub ↦ h (emptyHardwiredCells _ _) ?_⟩
      show cellsLabel cellLabel ((emptyHardwiredCells RateBits CapacityBits).setCell
        (.capacityKeyIn block) (some value)) ⊆ disclosed
      rw [cellsLabel_setCell_capacityKeyIn, cellsLabel_emptyHardwiredCells]
      exact Finset.union_subset hbase hsub
    | programCapacityKeyOut rateMid value =>
      refine absurd ?_ (h (emptyHardwiredCells _ _))
      show cellsLabel cellLabel ((emptyHardwiredCells RateBits CapacityBits).setCell
        (.capacityKeyOut rateMid) (some value)) ⊆ disclosed
      rw [cellsLabel_setCell_capacityKeyOut, cellsLabel_emptyHardwiredCells]
      exact hbase
    | programRateKey capacity value =>
      refine absurd ?_ (h (emptyHardwiredCells _ _))
      show cellsLabel cellLabel ((emptyHardwiredCells RateBits CapacityBits).setCell
        (.rateKey capacity) (some value)) ⊆ disclosed
      rw [cellsLabel_setCell_rateKey, cellsLabel_emptyHardwiredCells]
      exact hbase
  · rintro ⟨block, value, rfl, hsub⟩ W
    show ¬ cellsLabel cellLabel (W.setCell (.capacityKeyIn block) (some value)) ⊆ disclosed
    rw [cellsLabel_setCell_capacityKeyIn]
    exact fun h ↦ hsub (Finset.subset_union_right.trans h)

end label

/-- **The bit label of the hardwired cells**: under the bit labels of the cells. -/
noncomputable abbrev coinBits : HardwiredCells RateBits CapacityBits → Finset BitSlot :=
  cellsLabel cellBits

/-- **The parameter-aware bit label of the hardwired cells**: under the parameter-aware labels
of the cells. -/
noncomputable abbrev coinBitsAt (parameter : PublicParameter) :
    HardwiredCells RateBits CapacityBits → Finset BitSlot :=
  cellsLabel (cellBitsAt parameter)

theorem coinBitsAt_subset_coinBits (parameter : PublicParameter)
    (W : HardwiredCells RateBits CapacityBits) : coinBitsAt parameter W ⊆ coinBits W :=
  cellsLabel_subset _ (cellBitsAt_subset_cellBits parameter) W

end leanSphincs.Quantum

end
