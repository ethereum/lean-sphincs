module

public import Quantum.SlotCoverage

@[expose] public section

/-!
# The structural disclosure batch

Slice S7 of `quantum-security/qrpm-design.md` (§3.4). The disclosure batch of a signing request
of the hardwired game (`Quantum/HardwiredGame.lean`) programs the cells of the honest inputs
that the request's answer makes public. The lazy sampling of the coins (§3.4) asks that the
batch be a list determined by the disclosed positions, in an order along which the identity of
every input is determined by the positions and the values of the inputs before it. So the batch
is defined **structurally**, from the positions, as a list of honest inputs rather than a filter
of the pool of honest calls:

* **The key messages.** `keyMessagePosition lay tree leaf`: the position of the value a one-time
  key signs, the root of the tree below it, the FORS key of its instance at the bottom layer.
  `pathPositions index`: the key messages of the keys on the path of an index; the answer to a
  request that lands discloses them whether or not the answer phase succeeds (the trials of the
  counter searches are then programmed before the answer, which depends on them; decided
  2026-12-11; an over-disclosure on a failed answer phase, which the bounds accept).
* **The trials.** `TrialInput L D input`: the encoding inputs of the counter search of a
  reachable key whose message position is disclosed, at every counter it tried
  (`SeededHashes.trialCount`, `SeededHashes.trialInput` of `Quantum/SlotCoverage.lean`). Once
  the message is public every trial is computable, and the hiding hybrid must program them all
  (a cell computable from the transcript that stays an ordinary random cell would carry the
  adversary's whole mass).
* **The public inputs** (`PublicInput L D input`): the honest inputs of the public slots
  (`Public`, `Quantum/HonestDisclosure.lean`) and the trial inputs.
* **The batch** (`batchInputs L D D'`) from the positions `D` to the positions `D'`: first the
  trials of the keys whose message position is in `D'` and not in `D`, by layer from the bottom
  layer up, by tree, by kept leaf and by counter (the number of trials of a key is determined by
  the values of its earlier trials, and the positions a layer's signature discloses by the
  outcome of its search); then the honest inputs of the structural slots public at `D'` and not
  at `D` in a canonical order (`allSlots`: the FORS slots of every landed index, then the slots
  of every tree of the kept subtree from the bottom layer up). `mem_batchInputs_iff` is the
  membership in the batch: a trial of a key whose message position is in `D'` and not in `D`,
  or the honest input of a slot public at `D'` and not at `D`.
* **Coverage** (`mem_queries_honestCallsOf_of_mem_batchInputs`): every input of a batch is a
  Keccak-256 call of the honest calls (`Quantum/SlotCoverage.lean`), so the batches program
  honest cells only.

**Status.** Definitions and their membership; the game over them is `Quantum/HardwiredGame.lean`,
and no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Concrete (treeIndexAt leafIndexAt childTree leafOfNat)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The key messages -/

/-- **The position of the value a one-time key signs**: the root of the tree below, the FORS key
of its instance at the bottom layer (`SeededHashes.keyMessage`). -/
def keyMessagePosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : ValuePosition :=
  if hbelow : lay.val + 1 < numLayers then
    treePosition ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf)
      (layerHeight ⟨lay.val + 1, hbelow⟩) 0
  else .forsKey (childTree lay tree leaf)

/-- **The key messages on the path of an index**: the positions the keys of every layer on the
path sign. -/
def pathPositions (index : Index) : Set ValuePosition :=
  {p | ∃ lay, p = keyMessagePosition lay (treeIndexAt index lay) (leafIndexAt index lay)}

/-- The key message of a reachable key is never the root. -/
theorem keyMessagePosition_ne_rootPosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    keyMessagePosition lay tree leaf ≠ rootPosition := by
  unfold keyMessagePosition
  split_ifs with hbelow
  · simp [treePosition, rootPosition, topLayer]
  · simp [rootPosition, treePosition]

/-! ## The trials -/

/-- The trees of a layer of the kept subtree. -/
def treeList (lay : Layer) : List TreeIndex :=
  (List.finRange (2 ^ treeBits lay)).map fun tree ↦
    ⟨tree.val, lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide)
      (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) Params.subtreeHeight_le)))⟩

theorem mem_treeList_iff (lay : Layer) (tree : TreeIndex) :
    tree ∈ treeList lay ↔ tree.val < 2 ^ treeBits lay := by
  simp only [treeList, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    exact t.isLt
  · intro h
    exact ⟨⟨tree.val, h⟩, Fin.ext rfl⟩

/-- The kept leaves of a layer. -/
def keptLeafList (lay : Layer) : List LeafIndex :=
  (List.range (2 ^ keptHeight lay)).map leafOfNat

theorem mem_keptLeafList_iff (lay : Layer) (leaf : LeafIndex) :
    leaf ∈ keptLeafList lay ↔ Kept lay leaf := by
  simp only [keptLeafList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact kept_leafOfNat_of_lt lay hn
  · intro h
    exact ⟨leaf.val, SeededHashes.lt_of_kept lay h, SeededHashes.leafOfNat_val leaf⟩

namespace SeededHashes

variable (L : SeededHashes)

/-- The trials of a key: its encoding inputs at the counters its search tried. -/
def keyTrials (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : List HashInput :=
  (List.range (L.trialCount lay tree leaf)).map (L.trialInput lay tree leaf)

/-- **The trial inputs at the disclosed positions `D`**: the trials of a reachable key whose
message position is disclosed. -/
def TrialInput (D : Set ValuePosition) (input : HashInput) : Prop :=
  ∃ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex),
    tree.val < 2 ^ treeBits lay ∧ Kept lay leaf ∧ keyMessagePosition lay tree leaf ∈ D ∧
      ∃ counter < L.trialCount lay tree leaf, input = L.trialInput lay tree leaf counter

/-- **The public inputs at the disclosed positions `D`**: the honest inputs of the public slots
(`Public`, `Quantum/HonestDisclosure.lean`) and the trial inputs. -/
def PublicInput (D : Set ValuePosition) (input : HashInput) : Prop :=
  (∃ s ∈ Public D, L.honestInput s = some input) ∨ L.TrialInput D input

/-- Public inputs stay public as more positions are disclosed. -/
theorem publicInput_mono {D D' : Set ValuePosition} (h : D ⊆ D') {input : HashInput}
    (hin : L.PublicInput D input) : L.PublicInput D' input := by
  rcases hin with ⟨s, hs, hinput⟩ | ⟨lay, tree, leaf, htree, hkept, hpos, counter, hc, heq⟩
  · exact Or.inl ⟨s, public_mono h hs, hinput⟩
  · exact Or.inr ⟨lay, tree, leaf, htree, hkept, h hpos, counter, hc, heq⟩

/-- The trials of the keys of a layer whose message position is in `D'` and not in `D`. -/
noncomputable def layerTrials (D D' : Set ValuePosition) (lay : Layer) : List HashInput :=
  open scoped Classical in
  (treeList lay).flatMap fun tree ↦ (keptLeafList lay).flatMap fun leaf ↦
    if keyMessagePosition lay tree leaf ∈ D' ∧ keyMessagePosition lay tree leaf ∉ D then
      L.keyTrials lay tree leaf
    else []

theorem mem_layerTrials_iff (D D' : Set ValuePosition) (lay : Layer) (input : HashInput) :
    input ∈ L.layerTrials D D' lay ↔
      ∃ (tree : TreeIndex) (leaf : LeafIndex), tree.val < 2 ^ treeBits lay ∧ Kept lay leaf ∧
        keyMessagePosition lay tree leaf ∈ D' ∧ keyMessagePosition lay tree leaf ∉ D ∧
        ∃ counter < L.trialCount lay tree leaf, input = L.trialInput lay tree leaf counter := by
  simp only [layerTrials, List.mem_flatMap, mem_treeList_iff, mem_keptLeafList_iff]
  constructor
  · rintro ⟨tree, htree, leaf, hkept, hin⟩
    split_ifs at hin with hpos
    · simp only [keyTrials, List.mem_map, List.mem_range] at hin
      obtain ⟨counter, hc, rfl⟩ := hin
      exact ⟨tree, leaf, htree, hkept, hpos.1, hpos.2, counter, hc, rfl⟩
    · exact absurd hin (List.not_mem_nil)
  · rintro ⟨tree, leaf, htree, hkept, hin, hout, counter, hc, rfl⟩
    refine ⟨tree, htree, leaf, hkept, ?_⟩
    rw [ite_eq_left ⟨hin, hout⟩]
    simp only [keyTrials, List.mem_map, List.mem_range]
    exact ⟨counter, hc, rfl⟩

end SeededHashes

/-! ## The structural slots -/

/-- The structural slots of the FORS instance at `index`: the leaf slots, the node slots by
level, the roots slot. -/
def forsSlots (index : Index) : List Slot :=
  ((List.finRange forsTrees).flatMap fun κ ↦
    (List.finRange (2 ^ forsHeight)).map fun leaf ↦ .hash (.forsLeaf index κ leaf)) ++
  ((List.finRange forsHeight).flatMap fun z ↦ (List.finRange forsTrees).flatMap fun κ ↦
    (List.finRange (2 ^ forsHeight)).map fun node ↦ .hash (.forsNode index κ z node)) ++
  [.hash (.forsRoots index)]

/-- The structural slots of a tree of a layer: the chain slots by step, the leaf slots, the node
slots by level. -/
def treeSlots (lay : Layer) (tree : TreeIndex) : List Slot :=
  ((List.finRange (chainLength - 1)).flatMap fun step ↦
    (List.finRange (2 ^ maxLayerHeight)).flatMap fun leaf ↦
      (List.finRange numChains).map fun chain ↦ .hash (.chain lay tree leaf chain step)) ++
  ((List.finRange (2 ^ maxLayerHeight)).map fun leaf ↦ .hash (.leaf lay tree leaf)) ++
  ((List.range (maxLayerHeight + 1)).flatMap fun level ↦
    (List.range (2 ^ maxLayerHeight)).map fun nodeIdx ↦ .hash (.node lay tree level nodeIdx))

/-- **The structural slots in their canonical order**: the FORS slots of every landed index,
then the slots of every tree of every layer from the bottom layer up. -/
def allSlots : List Slot :=
  ((List.finRange (2 ^ subtreeHeight)).flatMap fun j ↦ forsSlots (landedIndex j)) ++
    (List.finRange numLayers).reverse.flatMap fun lay ↦ (treeList lay).flatMap (treeSlots lay)

/-- Every structural slot of the table is enumerated. -/
theorem mem_allSlots_of_inTable {s : Slot} (hs : InTable s) : s ∈ allSlots := by
  simp only [allSlots, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_reverse,
    true_and, mem_treeList_iff]
  cases s with
  | hash domain =>
    cases domain with
    | chain lay tree leaf chain step =>
      refine Or.inr ⟨lay, tree, hs.1, ?_⟩
      simp only [treeSlots, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and]
      exact Or.inl (Or.inl ⟨step, leaf, chain, rfl⟩)
    | leaf lay tree leaf =>
      refine Or.inr ⟨lay, tree, hs.1, ?_⟩
      simp only [treeSlots, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and]
      exact Or.inl (Or.inr ⟨leaf, rfl⟩)
    | node lay tree level nodeIdx =>
      obtain ⟨htree, hpos, hlevel, hkept, hspine⟩ := hs
      refine Or.inr ⟨lay, tree, htree, ?_⟩
      simp only [treeSlots, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      have hmax : layerHeight lay ≤ maxLayerHeight := layerHeight_le lay
      refine Or.inr ⟨level, by omega, nodeIdx, ?_, rfl⟩
      rcases Nat.lt_or_ge (keptHeight lay) level with hlt | hle
      · rw [hspine hlt]
        exact Nat.two_pow_pos _
      · refine lt_of_lt_of_le (hkept hle) (Nat.pow_le_pow_right (by decide) ?_)
        exact le_trans (Nat.sub_le _ _) (le_trans (Completeness.keptHeight_le lay) hmax)
    | encoding lay tree leaf => exact hs.elim
    | forsLeaf index κ leaf =>
      refine Or.inl ⟨⟨index.val, (landed_iff index).1 hs⟩, ?_⟩
      rw [landedIndex_of_landed hs]
      simp only [forsSlots, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and]
      exact Or.inl (Or.inl ⟨κ, leaf, rfl⟩)
    | forsNode index κ level node =>
      refine Or.inl ⟨⟨index.val, (landed_iff index).1 hs.1⟩, ?_⟩
      rw [landedIndex_of_landed hs.1]
      simp only [forsSlots, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and]
      exact Or.inl (Or.inr ⟨level, κ, node, rfl⟩)
    | forsRoots index =>
      refine Or.inl ⟨⟨index.val, (landed_iff index).1 hs⟩, ?_⟩
      rw [landedIndex_of_landed hs]
      simp only [forsSlots, List.mem_append, List.mem_singleton]
      exact Or.inr trivial
  | _ => exact hs.elim

/-! ## The batch -/

namespace SeededHashes

variable (L : SeededHashes)

/-- **The disclosure batch** from the positions `D` to the positions `D'`: the trials of the keys
whose message position is in `D'` and not in `D`, by layer from the bottom layer up, then the
honest inputs of the structural slots public at `D'` and not at `D`, in the canonical order. -/
noncomputable def batchInputs (D D' : Set ValuePosition) : List HashInput :=
  open scoped Classical in
  (List.finRange numLayers).reverse.flatMap (L.layerTrials D D') ++
    (allSlots.filter fun s ↦ s ∈ Public D' ∧ s ∉ Public D).map (slotInput L.parameter L.valueAt)

/-- **Membership in the batch**: a trial of a key whose message position is in `D'` and not in
`D`, or the honest input of a slot public at `D'` and not at `D`. -/
theorem mem_batchInputs_iff (D D' : Set ValuePosition) (input : HashInput) :
    input ∈ L.batchInputs D D' ↔
      (∃ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex),
        tree.val < 2 ^ treeBits lay ∧ Kept lay leaf ∧
        keyMessagePosition lay tree leaf ∈ D' ∧ keyMessagePosition lay tree leaf ∉ D ∧
        ∃ counter < L.trialCount lay tree leaf, input = L.trialInput lay tree leaf counter) ∨
      ∃ s, s ∈ Public D' ∧ s ∉ Public D ∧ input = slotInput L.parameter L.valueAt s := by
  simp only [batchInputs, List.mem_append, List.mem_flatMap, List.mem_reverse, List.mem_finRange,
    true_and, mem_layerTrials_iff, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨lay, tree, leaf, h⟩ | ⟨s, ⟨-, hin, hout⟩, rfl⟩)
    · exact Or.inl ⟨lay, tree, leaf, h⟩
    · exact Or.inr ⟨s, hin, hout, rfl⟩
  · rintro (⟨lay, tree, leaf, h⟩ | ⟨s, hin, hout, rfl⟩)
    · exact Or.inl ⟨lay, tree, leaf, h⟩
    · exact Or.inr ⟨s, ⟨mem_allSlots_of_inTable hin.1, hin, hout⟩, rfl⟩

/-- **The pool inputs public at `D'` are those public at `D` and the batch from `D` to `D'`.** -/
theorem publicInput_iff_of_subset {D D' : Set ValuePosition} (h : D ⊆ D') (input : HashInput) :
    L.PublicInput D' input ↔ L.PublicInput D input ∨ input ∈ L.batchInputs D D' := by
  rw [mem_batchInputs_iff]
  constructor
  · intro hpub
    by_cases hD : L.PublicInput D input
    · exact Or.inl hD
    rcases hpub with ⟨s, hs, hinput⟩ | ⟨lay, tree, leaf, htree, hkept, hpos, counter, hc, heq⟩
    · refine Or.inr (Or.inr ⟨s, hs, fun hsD ↦ hD (Or.inl ⟨s, hsD, hinput⟩), ?_⟩)
      rw [L.honestInput_of_inTable hs.1] at hinput
      exact (Option.some_inj.1 hinput).symm
    · refine Or.inr (Or.inl ⟨lay, tree, leaf, htree, hkept, hpos, fun hpD ↦ ?_, counter, hc, heq⟩)
      exact hD (Or.inr ⟨lay, tree, leaf, htree, hkept, hpD, counter, hc, heq⟩)
  · rintro (hD | ⟨lay, tree, leaf, htree, hkept, hpos, -, counter, hc, heq⟩ | ⟨s, hs, -, rfl⟩)
    · exact L.publicInput_mono h hD
    · exact Or.inr ⟨lay, tree, leaf, htree, hkept, hpos, counter, hc, heq⟩
    · exact Or.inl ⟨s, hs, L.honestInput_of_inTable hs.1⟩

/-- **Every input of a batch is a Keccak-256 call of the honest calls.** -/
theorem mem_queries_honestCallsOf_of_mem_batchInputs {D D' : Set ValuePosition}
    {input : HashInput} (hin : input ∈ L.batchInputs D D') :
    .inl input ∈ queries L.hashes (honestCallsOf L.seed) := by
  rcases (L.mem_batchInputs_iff D D' input).1 hin with
    ⟨lay, tree, leaf, htree, hkept, -, -, counter, hc, rfl⟩ | ⟨s, hs, -, rfl⟩
  · exact L.mem_queries_honestCallsOf_trial lay htree hkept hc
  · obtain ⟨domain, rfl⟩ : ∃ domain, s = .hash domain := by
      cases s with
      | hash domain => exact ⟨domain, rfl⟩
      | _ => exact hs.1.elim
    exact L.mem_queries_honestCallsOf_of_inTable hs.1

end SeededHashes

end leanSphincs.Quantum

end
