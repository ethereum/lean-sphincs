module

public import Quantum.CoinValues
public import Quantum.HonestSeededValues
public import Quantum.DomainLabel

@[expose] public section

/-!
# The labels of the coins

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The lazy sampling of the
coins (`Quantum/AdaptiveView.lean`, `Quantum/DomainLabel.lean`) needs a label on the hardwired
cells: the coins whose values the run has committed to. This file defines the label and proves
what the agreement of the game's runs rests on: the value of every honest position, slot input
and ideal port is a function of the coins at the label of the cell that programs it.

* **The coins of a position** (`positionCoins`, through `chainCoins`, `treeCoins`, `forsCoins`):
  the output coin of the hash computing the value, the derivation coins of a secret. Under the
  ideal answers the value at a position is read off these coins alone
  (`valueAt_coinSeeded_eq_of_agreeOn`, with `chainValue_coinSeeded_eq_of_agreeOn`,
  `treeValue_coinSeeded_eq_of_agreeOn`, `spineValue_coinSeeded_eq_of_agreeOn`,
  `treeRoot_coinSeeded_eq_of_agreeOn`, `forsValue_coinSeeded_eq_of_agreeOn`), and so is a
  key's message (`keyMessage_coinSeeded_eq_of_agreeOn`).
* **The base coins** (`base`): the key derivation and the root; the keys agree on them
  (`keysOutput_coinSeeded_eq_of_agreeOn`, `parameter_coinSeeded_eq_of_agreeOn`,
  `root_coinSeeded_eq_of_agreeOn`, `publicKey_coinSeeded_eq_of_agreeOn`).
* **The label of a slot** (`slotLabel`): its own coins (`ownCoins`, every kind at every round
  at its fields and occurrence) and the coins of its payload (`payloadCoins`). The slot's input
  and a key's trial input are read off the base and the payload coins
  (`slotInput_coinSeeded_eq_of_agreeOn`, `trialInput_coinSeeded_eq_of_agreeOn`); its ideal
  ports are read off its own coins (`idealPorts_eq_of_agreeOn`).
* **The label of the hardwired cells** (`coinLabel`): the base and the labels of the programmed
  `capacityKeyIn` cells, a cell's label (`cellLabel`) being the labels at its occurrence of the
  domains with its address fields. The label is monotone in the domain order
  (`coinLabel_mono`), contains the base (`base_subset_coinLabel`), grows by the cell's label at a
  `capacityKeyIn` program port and not at all at the other ports
  (`coinLabel_setCell_capacityKeyIn`, `coinLabel_setCell_capacityKeyOut`,
  `coinLabel_setCell_rateKey`), so that **a program port leaves the label exactly when it is a
  `capacityKeyIn` port at a cell whose label is not disclosed** (`leavesLabel_coinLabel_iff`).
* **The first block of an honest input** (`headBlock`): the first ideal port of an input
  programs its first block (`idealPorts_eq_cons`), whose fields and occurrence are the input's
  (`cellFields_headBlock`, `cellOccurrence_headBlock`), so that the slot's label is in the
  label of the cell its first port programs (`slotLabel_subset_cellLabel_headBlock`).

**Status.** Definitions and deterministic bookkeeping; the agreement of the game's runs and the
lazy sampling of the coins are later parts, and no security theorem is proved here.
-/

open OracleComp OracleSpec Finset
open leanSphincs.Keccak (padFirst padBlock rate)
open leanSphincs.Concrete (leafOfNat childTree leafPayload nodePayload rootsPayload rootTree)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-- Agreement on a set of slots is agreement on every subset. -/
theorem AgreeOn.mono {Slot : Type} {Value : Slot → Type} {disclosed disclosed' : Finset Slot}
    {values values' : (slot : Slot) → Value slot} (h : AgreeOn disclosed' values values')
    (hsub : disclosed ⊆ disclosed') : AgreeOn disclosed values values' :=
  fun slot hslot ↦ h slot (hsub hslot)

/-! ## The hashes of the structure under the ideal answers -/

namespace SeededHashes

variable (seed : MasterSeed) (coins : Coins)

theorem hash_coinSeeded_chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (step : ChainStep) (digest : Digest) :
    (coinSeeded seed coins).hash (.chain lay tree leaf chain step) (bytesLE hashBytes digest) =
      rateDigest (coins (outputCoin (.chain lay tree leaf chain step) firstOccurrence)) :=
  hash_coinSeeded seed coins (fun _ _ _ h ↦ by cases h) (length_bytesLE_digest digest)

theorem hash_coinSeeded_leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    (coinSeeded seed coins).hash (.leaf lay tree leaf) (leafPayload endpoints) =
      rateDigest (coins (outputCoin (.leaf lay tree leaf) firstOccurrence)) :=
  hash_coinSeeded seed coins (fun _ _ _ h ↦ by cases h) (length_leafPayload endpoints)

theorem hash_coinSeeded_node (lay : Layer) (tree : TreeIndex) (level nodeIdx : ℕ)
    (left right : Digest) :
    (coinSeeded seed coins).hash (.node lay tree level nodeIdx) (nodePayload left right) =
      rateDigest (coins (outputCoin (.node lay tree level nodeIdx) firstOccurrence)) :=
  hash_coinSeeded seed coins (fun _ _ _ h ↦ by cases h) (length_nodePayload left right)

theorem hash_coinSeeded_forsLeaf (index : Index) (κ : FTree) (leaf : FLeaf) (digest : Digest) :
    (coinSeeded seed coins).hash (.forsLeaf index κ leaf) (bytesLE hashBytes digest) =
      rateDigest (coins (outputCoin (.forsLeaf index κ leaf) firstOccurrence)) :=
  hash_coinSeeded seed coins (fun _ _ _ h ↦ by cases h) (length_bytesLE_digest digest)

theorem hash_coinSeeded_forsNode (index : Index) (κ : FTree) (level : FLevel) (node : FLeaf)
    (left right : Digest) :
    (coinSeeded seed coins).hash (.forsNode index κ level node) (nodePayload left right) =
      rateDigest (coins (outputCoin (.forsNode index κ level node) firstOccurrence)) :=
  hash_coinSeeded seed coins (fun _ _ _ h ↦ by cases h) (length_nodePayload left right)

theorem hash_coinSeeded_forsRoots (index : Index) (roots : FTree → Digest) :
    (coinSeeded seed coins).hash (.forsRoots index) (rootsPayload roots) =
      rateDigest (coins (outputCoin (.forsRoots index) firstOccurrence)) :=
  hash_coinSeeded seed coins (fun _ _ _ h ↦ by cases h) (length_rootsPayload roots)

end SeededHashes

/-! ## The coins of a position -/

/-- **The coins of a chain position**: the derivation coins of the key at the chain start, the
output coin of the step below at any other position. -/
def chainCoins (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) :
    ℕ → Finset CoinName
  | 0 => derivationCoins (.ots lay tree leaf) .chains
  | step + 1 =>
    if hstep : step < chainLength - 1 then
      {outputCoin (.chain lay tree leaf chain ⟨step, hstep⟩) firstOccurrence}
    else ∅

/-- **The coins of a node of a layer's tree**: the output coin of the leaf hash at level `0`, of
the node hash above it (a kept node or a spine node alike). -/
def treeCoins (lay : Layer) (tree : TreeIndex) : ℕ → ℕ → Finset CoinName
  | 0, node => {outputCoin (.leaf lay tree (leafOfNat node)) firstOccurrence}
  | level + 1, node => {outputCoin (.node lay tree (level + 1) node) firstOccurrence}

/-- **The coins of a node of a FORS tree**: the output coin of the leaf hash at height `0`, of
the node hash above it. -/
def forsCoins (index : Index) (κ : FTree) : ℕ → ℕ → Finset CoinName
  | 0, node =>
    {outputCoin (.forsLeaf index κ ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
      firstOccurrence}
  | level + 1, node =>
    if hlevel : level < forsHeight then
      {outputCoin (.forsNode index κ ⟨level, hlevel⟩
          ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) firstOccurrence}
    else ∅

/-- **The coins of a position**: the coins its value under the ideal answers is read off. -/
def positionCoins : ValuePosition → Finset CoinName
  | .chain lay tree leaf chain step => chainCoins lay tree leaf chain step.val
  | .tree lay tree level node => treeCoins lay tree level.val node.val
  | .surrogate _ => derivationCoins .surrogates .surrogates
  | .forsSecret index κ _ => derivationCoins (.fors index κ) .leaves
  | .forsTree index κ height node => forsCoins index κ height.val node.val
  | .forsKey index => {outputCoin (.forsRoots index) firstOccurrence}

/-- **The base coins**: the key derivation and the root. -/
@[irreducible] def base : Finset CoinName :=
  derivationCoins .keys .keys ∪ treeCoins topLayer rootTree (layerHeight topLayer) 0

theorem derivationCoins_subset_base : derivationCoins .keys .keys ⊆ base := by
  unfold base
  exact Finset.subset_union_left

theorem rootCoins_subset_base : treeCoins topLayer rootTree (layerHeight topLayer) 0 ⊆ base := by
  unfold base
  exact Finset.subset_union_right

section agreement

variable (seed : MasterSeed) {coins coins' : Coins}

/-! ## The values agree on the coins of their positions -/

theorem chainValue_coinSeeded_eq_of_agreeOn (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (step : ℕ)
    (h : AgreeOn (chainCoins lay tree leaf chain step) coins coins') :
    (coinSeeded seed coins).chainValue lay tree leaf chain step =
      (coinSeeded seed coins').chainValue lay tree leaf chain step := by
  cases step with
  | zero =>
    simp only [SeededHashes.chainValue, SeededHashes.chainFrom, SeededHashes.chainStart]
    rw [SeededHashes.secrets_eq_of_agreeOn seed _ _ h]
  | succ step =>
    simp only [SeededHashes.chainValue, SeededHashes.chainFrom, Nat.zero_add]
    split_ifs with hstep
    · rw [SeededHashes.hash_coinSeeded_chain, SeededHashes.hash_coinSeeded_chain]
      congr 1
      exact h _ (by simp only [chainCoins, dite_eq_left hstep, Finset.mem_singleton])
    · rfl

theorem treeValue_coinSeeded_eq_of_agreeOn (lay : Layer) (tree : TreeIndex) (level node : ℕ)
    (h : AgreeOn (treeCoins lay tree level node) coins coins') :
    (coinSeeded seed coins).treeValue lay tree level node =
      (coinSeeded seed coins').treeValue lay tree level node := by
  cases level with
  | zero =>
    simp only [SeededHashes.treeValue, SeededHashes.hash_coinSeeded_leaf]
    congr 1
    exact h _ (by simp only [treeCoins, Finset.mem_singleton])
  | succ level =>
    simp only [SeededHashes.treeValue, SeededHashes.hash_coinSeeded_node]
    congr 1
    exact h _ (by simp only [treeCoins, Finset.mem_singleton])

theorem surrogates_coinSeeded_eq_of_agreeOn (lay : Layer) (level : ℕ)
    (h : AgreeOn (derivationCoins .surrogates .surrogates) coins coins') :
    (coinSeeded seed coins).surrogates lay level =
      (coinSeeded seed coins').surrogates lay level := by
  simp only [SeededHashes.surrogates]
  split_ifs <;> simp only [SeededHashes.secrets_eq_of_agreeOn seed _ _ h]

theorem spineValue_coinSeeded_eq_of_agreeOn (lay : Layer) (tree : TreeIndex) (steps : ℕ)
    (h : AgreeOn (treeCoins lay tree (keptHeight lay + steps) 0) coins coins') :
    (coinSeeded seed coins).spineValue lay tree steps =
      (coinSeeded seed coins').spineValue lay tree steps := by
  cases steps with
  | zero =>
    rw [Nat.add_zero] at h
    exact treeValue_coinSeeded_eq_of_agreeOn seed lay tree _ _ h
  | succ steps =>
    rw [← Nat.add_assoc] at h
    simp only [SeededHashes.spineValue, SeededHashes.hash_coinSeeded_node]
    congr 1
    exact h _ (by simp only [treeCoins, Finset.mem_singleton])

theorem treeRoot_coinSeeded_eq_of_agreeOn (lay : Layer) (tree : TreeIndex)
    (h : AgreeOn (treeCoins lay tree (layerHeight lay) 0) coins coins') :
    (coinSeeded seed coins).treeRoot lay tree = (coinSeeded seed coins').treeRoot lay tree := by
  have hk : keptHeight lay + (layerHeight lay - keptHeight lay) = layerHeight lay :=
    Nat.add_sub_of_le (Completeness.keptHeight_le lay)
  unfold SeededHashes.treeRoot
  exact spineValue_coinSeeded_eq_of_agreeOn seed lay tree _ (by rw [hk]; exact h)

theorem forsValue_coinSeeded_eq_of_agreeOn (index : Index) (κ : FTree) (level node : ℕ)
    (h : AgreeOn (forsCoins index κ level node) coins coins') :
    (coinSeeded seed coins).forsValue index κ level node =
      (coinSeeded seed coins').forsValue index κ level node := by
  cases level with
  | zero =>
    simp only [SeededHashes.forsValue, SeededHashes.hash_coinSeeded_forsLeaf]
    congr 1
    exact h _ (by simp only [forsCoins, Finset.mem_singleton])
  | succ level =>
    simp only [SeededHashes.forsValue]
    split_ifs with hlevel
    · rw [SeededHashes.hash_coinSeeded_forsNode, SeededHashes.hash_coinSeeded_forsNode]
      congr 1
      exact h _ (by simp only [forsCoins, dite_eq_left hlevel, Finset.mem_singleton])
    · rfl

theorem forsKey_coinSeeded_eq_of_agreeOn (index : Index)
    (h : AgreeOn {outputCoin (.forsRoots index) firstOccurrence} coins coins') :
    (coinSeeded seed coins).forsKey index = (coinSeeded seed coins').forsKey index := by
  simp only [SeededHashes.forsKey, SeededHashes.hash_coinSeeded_forsRoots]
  congr 1
  exact h _ (Finset.mem_singleton_self _)

/-- **The value at a position agrees on the position's coins.** -/
theorem valueAt_coinSeeded_eq_of_agreeOn (p : ValuePosition)
    (h : AgreeOn (positionCoins p) coins coins') :
    (coinSeeded seed coins).valueAt p = (coinSeeded seed coins').valueAt p := by
  cases p with
  | chain lay tree leaf chain step =>
    exact chainValue_coinSeeded_eq_of_agreeOn seed lay tree leaf chain step.val h
  | tree lay tree level node =>
    simp only [SeededHashes.valueAt]
    split_ifs with hkept hnode
    · exact treeValue_coinSeeded_eq_of_agreeOn seed lay tree _ _ h
    · have h' : AgreeOn (treeCoins lay tree (keptHeight lay + (level.val - keptHeight lay)) 0)
          coins coins' := by
        rw [Nat.add_sub_of_le (Nat.lt_of_not_le hkept).le, ← hnode]
        exact h
      exact spineValue_coinSeeded_eq_of_agreeOn seed lay tree _ h'
    · rfl
  | surrogate level => exact surrogates_coinSeeded_eq_of_agreeOn seed topLayer level.val h
  | forsSecret index κ leaf =>
    simp only [SeededHashes.valueAt, SeededHashes.forsSecret]
    rw [SeededHashes.secrets_eq_of_agreeOn seed _ _ h]
  | forsTree index κ height node =>
    exact forsValue_coinSeeded_eq_of_agreeOn seed index κ _ _ h
  | forsKey index => exact forsKey_coinSeeded_eq_of_agreeOn seed index h

/-- The coins of a key's message position: the coins of the root of the tree below, of the FORS
key at the bottom layer. -/
theorem positionCoins_keyMessagePosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    positionCoins (keyMessagePosition lay tree leaf) =
      if hbelow : lay.val + 1 < numLayers then
        treeCoins ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf)
          (layerHeight ⟨lay.val + 1, hbelow⟩) 0
      else {outputCoin (.forsRoots (childTree lay tree leaf)) firstOccurrence} := by
  unfold keyMessagePosition
  split_ifs with hbelow
  · have hle := layerHeight_le ⟨lay.val + 1, hbelow⟩
    simp only [treePosition, positionCoins, leafOfNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle),
      Nat.zero_mod]
  · rfl

/-- **A key's message agrees on the coins of its message position.** -/
theorem keyMessage_coinSeeded_eq_of_agreeOn (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (h : AgreeOn (positionCoins (keyMessagePosition lay tree leaf)) coins coins') :
    (coinSeeded seed coins).keyMessage lay tree leaf =
      (coinSeeded seed coins').keyMessage lay tree leaf := by
  rw [positionCoins_keyMessagePosition] at h
  unfold SeededHashes.keyMessage
  split_ifs at h ⊢ with hbelow
  · rw [treeRoot_coinSeeded_eq_of_agreeOn seed _ _ h]
  · rw [forsKey_coinSeeded_eq_of_agreeOn seed _ h]

/-! ## The keys agree on the base -/

theorem keysOutput_coinSeeded_eq_of_agreeOn (h : AgreeOn base coins coins') :
    (coinSeeded seed coins).keysOutput = (coinSeeded seed coins').keysOutput :=
  SeededHashes.keysOutput_eq_of_agreeOn seed (h.mono derivationCoins_subset_base)

theorem parameter_coinSeeded_eq_of_agreeOn (h : AgreeOn base coins coins') :
    (coinSeeded seed coins).parameter = (coinSeeded seed coins').parameter := by
  unfold SeededHashes.parameter
  rw [keysOutput_coinSeeded_eq_of_agreeOn seed h]

theorem prf_coinSeeded_eq_of_agreeOn (h : AgreeOn base coins coins') :
    (coinSeeded seed coins).prf = (coinSeeded seed coins').prf := by
  unfold SeededHashes.prf
  rw [keysOutput_coinSeeded_eq_of_agreeOn seed h]

theorem root_coinSeeded_eq_of_agreeOn (h : AgreeOn base coins coins') :
    (coinSeeded seed coins).root = (coinSeeded seed coins').root :=
  treeRoot_coinSeeded_eq_of_agreeOn seed _ _ (h.mono rootCoins_subset_base)

theorem publicKey_coinSeeded_eq_of_agreeOn (h : AgreeOn base coins coins') :
    (coinSeeded seed coins).publicKey = (coinSeeded seed coins').publicKey := by
  unfold SeededHashes.publicKey
  rw [root_coinSeeded_eq_of_agreeOn seed h, parameter_coinSeeded_eq_of_agreeOn seed h]

end agreement

/-! ## The label of a slot -/

/-- **The coins of the payload of a domain**: the coins of the values at its payload positions
(`slotPayloadFrom`), the coins of the key's message position for an encoding. -/
def payloadCoins : HashDomain → Finset CoinName
  | .chain lay tree leaf chain step => positionCoins (chainPosition lay tree leaf chain step.val)
  | .leaf lay tree leaf =>
    univ.biUnion fun chain ↦ positionCoins (chainPosition lay tree leaf chain (chainLength - 1))
  | .node lay tree level nodeIdx =>
    if level ≤ keptHeight lay then
      positionCoins (treePosition lay tree (level - 1) (2 * nodeIdx)) ∪
        positionCoins (treePosition lay tree (level - 1) (2 * nodeIdx + 1))
    else positionCoins (treePosition lay tree (level - 1) 0) ∪
      positionCoins (surrogatePosition (level - 1))
  | .encoding lay tree leaf => positionCoins (keyMessagePosition lay tree leaf)
  | .forsLeaf index κ leaf => positionCoins (.forsSecret index κ leaf)
  | .forsNode index κ level node =>
    positionCoins (forsPosition index κ level.val (2 * node.val)) ∪
      positionCoins (forsPosition index κ level.val (2 * node.val + 1))
  | .forsRoots index => univ.biUnion fun κ ↦ positionCoins (forsPosition index κ forsHeight 0)

/-- **The own coins of a slot**: every kind at every round, at the slot's fields and
occurrence. -/
@[irreducible] def ownCoins (fields : TweakFields) (occurrence : Fin maxVisits) :
    Finset CoinName :=
  (univ : Finset (SpongeKind × Fin maxRounds)).image fun kr ↦ ⟨kr.1, (fields, kr.2, occurrence)⟩

theorem mem_ownCoins (fields : TweakFields) (occurrence : Fin maxVisits) (kind : SpongeKind)
    (round : Fin maxRounds) :
    (⟨kind, (fields, round, occurrence)⟩ : CoinName) ∈ ownCoins fields occurrence := by
  unfold ownCoins
  exact Finset.mem_image.2 ⟨(kind, round), Finset.mem_univ _, rfl⟩

/-- **The label of a slot at an occurrence**: its own coins and its payload's coins. -/
@[irreducible] def slotLabel (domain : HashDomain) (occurrence : Fin maxVisits) :
    Finset CoinName :=
  ownCoins (hashDomainFields domain) occurrence ∪ payloadCoins domain

theorem ownCoins_subset_slotLabel (domain : HashDomain) (occurrence : Fin maxVisits) :
    ownCoins (hashDomainFields domain) occurrence ⊆ slotLabel domain occurrence := by
  unfold slotLabel
  exact Finset.subset_union_left

theorem payloadCoins_subset_slotLabel (domain : HashDomain) (occurrence : Fin maxVisits) :
    payloadCoins domain ⊆ slotLabel domain occurrence := by
  unfold slotLabel
  exact Finset.subset_union_right

theorem outputCoin_mem_slotLabel (domain : HashDomain) (occurrence : Fin maxVisits) :
    outputCoin domain occurrence ∈ slotLabel domain occurrence :=
  ownCoins_subset_slotLabel domain occurrence (mem_ownCoins _ _ _ _)

section inputs

variable (seed : MasterSeed) {coins coins' : Coins}

/-- The payload of a node slot agrees on its payload coins. -/
theorem slotPayloadFrom_node_coinSeeded_eq_of_agreeOn (lay : Layer) (tree : TreeIndex)
    (level nodeIdx : ℕ) (h : AgreeOn (payloadCoins (.node lay tree level nodeIdx)) coins coins') :
    slotPayloadFrom (coinSeeded seed coins).valueAt (.hash (.node lay tree level nodeIdx)) =
      slotPayloadFrom (coinSeeded seed coins').valueAt (.hash (.node lay tree level nodeIdx)) := by
  refine slotPayloadFrom_congr ?_
  simp only [PayloadIn, payloadCoins] at h ⊢
  split_ifs at h ⊢ with hlevel
  · exact ⟨valueAt_coinSeeded_eq_of_agreeOn seed (treePosition lay tree (level - 1) (2 * nodeIdx))
        (h.mono Finset.subset_union_left),
      valueAt_coinSeeded_eq_of_agreeOn seed (treePosition lay tree (level - 1) (2 * nodeIdx + 1))
        (h.mono Finset.subset_union_right)⟩
  · have hsurrogates : AgreeOn (derivationCoins .surrogates .surrogates) coins coins' :=
      fun name hname ↦ h name (Finset.mem_union_right _ hname)
    exact ⟨valueAt_coinSeeded_eq_of_agreeOn seed (treePosition lay tree (level - 1) 0)
        (h.mono Finset.subset_union_left),
      surrogates_coinSeeded_eq_of_agreeOn seed topLayer _ hsurrogates⟩

/-- **The payload of a slot agrees on its payload coins.** -/
theorem slotPayloadFrom_coinSeeded_eq_of_agreeOn (domain : HashDomain)
    (h : AgreeOn (payloadCoins domain) coins coins') :
    slotPayloadFrom (coinSeeded seed coins).valueAt (.hash domain) =
      slotPayloadFrom (coinSeeded seed coins').valueAt (.hash domain) := by
  cases domain with
  | chain lay tree leaf chain step =>
    exact slotPayloadFrom_congr (valueAt_coinSeeded_eq_of_agreeOn seed _ h)
  | leaf lay tree leaf =>
    refine slotPayloadFrom_congr fun chain ↦ valueAt_coinSeeded_eq_of_agreeOn seed _ (h.mono ?_)
    simp only [payloadCoins]
    exact Finset.subset_biUnion_of_mem
      (fun chain ↦ positionCoins (chainPosition lay tree leaf chain (chainLength - 1)))
      (Finset.mem_univ chain)
  | node lay tree level nodeIdx =>
    exact slotPayloadFrom_node_coinSeeded_eq_of_agreeOn seed lay tree level nodeIdx h
  | encoding lay tree leaf =>
    show ([] : HashInput) = []
    rfl
  | forsLeaf index κ leaf =>
    exact slotPayloadFrom_congr (valueAt_coinSeeded_eq_of_agreeOn seed _ h)
  | forsNode index κ level node =>
    exact slotPayloadFrom_congr
      ⟨valueAt_coinSeeded_eq_of_agreeOn seed (forsPosition index κ level.val (2 * node.val))
          (h.mono Finset.subset_union_left),
        valueAt_coinSeeded_eq_of_agreeOn seed (forsPosition index κ level.val (2 * node.val + 1))
          (h.mono Finset.subset_union_right)⟩
  | forsRoots index =>
    refine slotPayloadFrom_congr fun κ ↦ valueAt_coinSeeded_eq_of_agreeOn seed _ (h.mono ?_)
    simp only [payloadCoins]
    exact Finset.subset_biUnion_of_mem (fun κ ↦ positionCoins (forsPosition index κ forsHeight 0))
      (Finset.mem_univ κ)

/-- **The input of a slot agrees on the base and its payload coins.** -/
theorem slotInput_coinSeeded_eq_of_agreeOn (domain : HashDomain) (hbase : AgreeOn base coins coins')
    (h : AgreeOn (payloadCoins domain) coins coins') :
    slotInput (coinSeeded seed coins).parameter (coinSeeded seed coins).valueAt (.hash domain) =
      slotInput (coinSeeded seed coins').parameter (coinSeeded seed coins').valueAt
        (.hash domain) := by
  simp only [slotInput]
  rw [parameter_coinSeeded_eq_of_agreeOn seed hbase,
    slotPayloadFrom_coinSeeded_eq_of_agreeOn seed domain h]

/-- **A key's trial input agrees on the base and the coins of its message position.** -/
theorem trialInput_coinSeeded_eq_of_agreeOn (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (counter : ℕ) (hbase : AgreeOn base coins coins')
    (h : AgreeOn (payloadCoins (.encoding lay tree leaf)) coins coins') :
    (coinSeeded seed coins).trialInput lay tree leaf counter =
      (coinSeeded seed coins').trialInput lay tree leaf counter := by
  unfold SeededHashes.trialInput
  rw [parameter_coinSeeded_eq_of_agreeOn seed hbase,
    keyMessage_coinSeeded_eq_of_agreeOn seed _ _ _ h]

/-! ## The ideal ports agree on the own coins -/

theorem idealRound_eq_of_agree (π : Equiv.Perm SpongeState) (index : CoinSlot)
    (state : SpongeState) (block : RateBits)
    (h : ∀ kind, coins ⟨kind, index⟩ = coins' ⟨kind, index⟩) :
    idealRound π coins index state block = idealRound π coins' index state block := by
  unfold idealRound
  rw [h .capacityKeyIn, h .capacityKeyOut, h .rateKey]

theorem idealAbsorb_eq_of_agreeOn (π : Equiv.Perm SpongeState) (input : HashInput)
    (h : AgreeOn (ownCoins (slotFields input) (occurrenceOf input)) coins coins')
    (state : SpongeState) (round : ℕ) (blocks : List RateBits) :
    idealAbsorb π coins input state round blocks =
      idealAbsorb π coins' input state round blocks := by
  induction blocks generalizing state round with
  | nil => rfl
  | cons block rest ih =>
    simp only [idealAbsorb]
    split_ifs with hround
    · have hcoin : ∀ kind, coins ⟨kind, coinIndexOf input round hround⟩ =
          coins' ⟨kind, coinIndexOf input round hround⟩ :=
        fun kind ↦ h _ (mem_ownCoins _ _ kind ⟨round, hround⟩)
      rw [idealRound_eq_of_agree π _ state block hcoin]
      simp only [idealStateAfter, hcoin]
      rw [ih]
    · rfl

/-- **The ideal ports of an input agree on its own coins.** -/
theorem idealPorts_eq_of_agreeOn (π : Equiv.Perm SpongeState) (input : HashInput)
    (h : AgreeOn (ownCoins (slotFields input) (occurrenceOf input)) coins coins') :
    idealPorts π coins input = idealPorts π coins' input := by
  simp only [idealPorts, idealRecords]
  rw [idealAbsorb_eq_of_agreeOn π input h]

end inputs

/-! ## The label of the hardwired cells -/

/-- The address fields of a block, read as a Keccak-256 input's. -/
def cellFields (block : RateBits) : TweakFields := slotFields (blockBytes block)

/-- The occurrence of a block, read as a Keccak-256 input's. -/
def cellOccurrence (block : RateBits) : Fin maxVisits := occurrenceOf (blockBytes block)

/-- **The label of a `capacityKeyIn` cell**: the labels at the cell's occurrence of the domains
with the cell's address fields. -/
@[irreducible] noncomputable def cellLabel (block : RateBits) : Finset CoinName :=
  open scoped Classical in
  univ.filter fun name ↦ ∃ domain : HashDomain,
    hashDomainFields domain = cellFields block ∧ name ∈ slotLabel domain (cellOccurrence block)

theorem mem_cellLabel (block : RateBits) (name : CoinName) :
    name ∈ cellLabel block ↔ ∃ domain : HashDomain,
      hashDomainFields domain = cellFields block ∧
        name ∈ slotLabel domain (cellOccurrence block) := by
  unfold cellLabel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The label of the hardwired cells**: the base coins and the labels of the programmed
`capacityKeyIn` cells. -/
@[irreducible] noncomputable def coinLabel (W : HardwiredCells RateBits CapacityBits) :
    Finset CoinName :=
  open scoped Classical in
  base ∪ univ.filter fun name ↦ ∃ block,
    W.cell (.capacityKeyIn block) ≠ none ∧ name ∈ cellLabel block

theorem mem_coinLabel (W : HardwiredCells RateBits CapacityBits) (name : CoinName) :
    name ∈ coinLabel W ↔
      name ∈ base ∨ ∃ block, W.cell (.capacityKeyIn block) ≠ none ∧ name ∈ cellLabel block := by
  unfold coinLabel
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

theorem base_subset_coinLabel (W : HardwiredCells RateBits CapacityBits) : base ⊆ coinLabel W := by
  unfold coinLabel
  exact Finset.subset_union_left

/-- **The label is monotone in the domain order.** -/
theorem coinLabel_mono {W W' : HardwiredCells RateBits CapacityBits} (hW : DomainWithin W W') :
    coinLabel W ⊆ coinLabel W' := by
  intro name hname
  rw [mem_coinLabel] at hname ⊢
  rcases hname with hbase | ⟨block, hblock, hname⟩
  · exact Or.inl hbase
  · exact Or.inr ⟨block, hW (.capacityKeyIn block) hblock, hname⟩

theorem coinLabel_emptyHardwiredCells :
    coinLabel (emptyHardwiredCells RateBits CapacityBits) = base := by
  ext name
  rw [mem_coinLabel]
  constructor
  · rintro (hbase | ⟨block, hblock, _⟩)
    · exact hbase
    · exact absurd (cell_emptyHardwiredCells _) hblock
  · exact Or.inl

/-- **Programming a `capacityKeyIn` cell adds its label.** -/
theorem coinLabel_setCell_capacityKeyIn (W : HardwiredCells RateBits CapacityBits)
    (block : RateBits) (value : CapacityBits) :
    coinLabel (W.setCell (.capacityKeyIn block) (some value)) = coinLabel W ∪ cellLabel block := by
  ext name
  rw [Finset.mem_union, mem_coinLabel, mem_coinLabel]
  constructor
  · rintro (hbase | ⟨b, hb, hname⟩)
    · exact Or.inl (Or.inl hbase)
    · by_cases hbb : b = block
      · subst hbb
        exact Or.inr hname
      · rw [SpongeDatabaseRegister.cell_setCell_of_ne _
          (fun h ↦ hbb (SpongeCell.capacityKeyIn.inj h))] at hb
        exact Or.inl (Or.inr ⟨b, hb, hname⟩)
  · rintro ((hbase | ⟨b, hb, hname⟩) | hname)
    · exact Or.inl hbase
    · by_cases hbb : b = block
      · subst hbb
        refine Or.inr ⟨b, ?_, hname⟩
        rw [SpongeDatabaseRegister.cell_setCell_self]
        exact Option.some_ne_none _
      · refine Or.inr ⟨b, ?_, hname⟩
        rwa [SpongeDatabaseRegister.cell_setCell_of_ne _
          (fun h ↦ hbb (SpongeCell.capacityKeyIn.inj h))]
    · refine Or.inr ⟨block, ?_, hname⟩
      rw [SpongeDatabaseRegister.cell_setCell_self]
      exact Option.some_ne_none _

/-- Programming a cell that is not a `capacityKeyIn` cell leaves the label. -/
theorem coinLabel_setCell_of_ne (W : HardwiredCells RateBits CapacityBits)
    (cell : SpongeCell RateBits CapacityBits) (hcell : ∀ block, cell ≠ .capacityKeyIn block)
    (value : Option cell.Value) : coinLabel (W.setCell cell value) = coinLabel W := by
  ext name
  rw [mem_coinLabel, mem_coinLabel]
  refine or_congr_right (exists_congr fun block ↦ and_congr_left' ?_)
  rw [SpongeDatabaseRegister.cell_setCell_of_ne _ (hcell block).symm]

/-- Programming a `capacityKeyOut` cell leaves the label. -/
theorem coinLabel_setCell_capacityKeyOut (W : HardwiredCells RateBits CapacityBits)
    (rateMid : RateBits) (value : Option CapacityBits) :
    coinLabel (W.setCell (.capacityKeyOut rateMid) value) = coinLabel W :=
  coinLabel_setCell_of_ne W (.capacityKeyOut rateMid) (fun _ h ↦ by cases h) value

/-- Programming a `rateKey` cell leaves the label. -/
theorem coinLabel_setCell_rateKey (W : HardwiredCells RateBits CapacityBits)
    (capacity : CapacityBits) (value : Option RateBits) :
    coinLabel (W.setCell (.rateKey capacity) value) = coinLabel W :=
  coinLabel_setCell_of_ne W (.rateKey capacity) (fun _ h ↦ by cases h) value

/-- **A program port leaves the label exactly when it is a `capacityKeyIn` port at a cell whose
label is not disclosed**, once the base is disclosed. -/
theorem leavesLabel_coinLabel_iff {disclosed : Finset CoinName} (hbase : base ⊆ disclosed)
    (port : ProgramPort RateBits CapacityBits) :
    LeavesLabel coinLabel disclosed (.inr port : HardwiredSpec.Port) ↔
      ∃ block value, port = .programCapacityKeyIn block value ∧ ¬ cellLabel block ⊆ disclosed := by
  constructor
  · intro h
    cases port with
    | programCapacityKeyIn block value =>
      refine ⟨block, value, rfl, fun hsub ↦ h (emptyHardwiredCells _ _) ?_⟩
      show coinLabel ((emptyHardwiredCells RateBits CapacityBits).setCell (.capacityKeyIn block)
        (some value)) ⊆ disclosed
      rw [coinLabel_setCell_capacityKeyIn, coinLabel_emptyHardwiredCells]
      exact Finset.union_subset hbase hsub
    | programCapacityKeyOut rateMid value =>
      refine absurd ?_ (h (emptyHardwiredCells _ _))
      show coinLabel ((emptyHardwiredCells RateBits CapacityBits).setCell (.capacityKeyOut rateMid)
        (some value)) ⊆ disclosed
      rw [coinLabel_setCell_capacityKeyOut, coinLabel_emptyHardwiredCells]
      exact hbase
    | programRateKey capacity value =>
      refine absurd ?_ (h (emptyHardwiredCells _ _))
      show coinLabel ((emptyHardwiredCells RateBits CapacityBits).setCell (.rateKey capacity)
        (some value)) ⊆ disclosed
      rw [coinLabel_setCell_rateKey, coinLabel_emptyHardwiredCells]
      exact hbase
  · rintro ⟨block, value, rfl, hsub⟩ W
    show ¬ coinLabel (W.setCell (.capacityKeyIn block) (some value)) ⊆ disclosed
    rw [coinLabel_setCell_capacityKeyIn]
    exact fun h ↦ hsub (Finset.subset_union_right.trans h)

/-! ## The first block of an honest input -/

/-- **The head block of a Keccak-256 input**, the first block of its absorption: the padded
input when it is short, its first `rate` bytes otherwise. -/
def headBlock (input : HashInput) : RateBits :=
  if input.length < rate then blockBits (padBlock padFirst input) else blockBits (input.take rate)

theorem blocks_eq_headBlock_cons (input : HashInput) :
    ∃ rest, blocks padFirst input = headBlock input :: rest := by
  unfold headBlock
  split_ifs with h
  · exact ⟨[], blocks_of_lt padFirst input h⟩
  · obtain ⟨block, rest, hblocks⟩ := blocks_of_le padFirst input (Nat.le_of_not_lt h)
    exact ⟨block :: rest, hblocks⟩

theorem blockBytes_headBlock (input : HashInput) :
    blockBytes (headBlock input) =
      if input.length < rate then input ++ padTail padFirst input.length else input.take rate := by
  unfold headBlock
  split_ifs with h
  · rw [blockBytes_blockBits _ (length_padBlock _ _ h), padBlock_eq_append _ _ h]
  · rw [blockBytes_blockBits _ (List.length_take_of_le (Nat.le_of_not_lt h))]

/-- **The first ideal port of an input programs its first block** with the `capacityKeyIn` coin
of its first round. -/
theorem idealPorts_eq_cons (π : Equiv.Perm SpongeState) (coins : Coins) (input : HashInput) :
    ∃ rest, idealPorts π coins input =
      .programCapacityKeyIn (headBlock input)
        (coins ⟨.capacityKeyIn, coinIndexOf input 0 (Nat.succ_pos _)⟩) :: rest := by
  obtain ⟨blocks, hblocks⟩ := blocks_eq_headBlock_cons input
  have hzero : 0 < maxRounds := Nat.succ_pos _
  simp only [idealPorts, idealRecords, hblocks, idealAbsorb, dite_eq_left hzero, idealRound,
    List.map_append, List.map_cons, recordPort, Prod.fst_zero, Prod.snd_zero, zero_add, neg_zero,
    add_zero]
  exact ⟨_, rfl⟩

/-- Reading `count` bytes from `start` of a list sees only its first `start + count` bytes. -/
theorem extract_append (l rest : List UInt8) (start count : ℕ) (h : start + count ≤ l.length) :
    ((l ++ rest).drop start).take count = (l.drop start).take count := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  rw [List.length_drop]
  omega

/-- **The address fields of the first block of an honest input are the domain's.** -/
theorem cellFields_headBlock (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    cellFields (headBlock (tweakableHashInput parameter domain payload)) =
      hashDomainFields domain := by
  have h22 : (fieldBytes (hashDomainFields domain)).length ≤ rate - hashBytes := by
    rw [fieldBytes_length, hashBytes_eq]
    decide
  unfold cellFields slotFields
  rw [blockBytes_headBlock]
  split_ifs with h
  · simp only [tweakableHashInput, tweakBytes, List.append_assoc]
    rw [List.drop_left' (length_bytesLE_parameter parameter), fieldsOfBytes_fieldBytes]
  · rw [List.drop_take]
    simp only [tweakableHashInput, tweakBytes, List.append_assoc]
    rw [List.drop_left' (length_bytesLE_parameter parameter), List.take_append,
      List.take_of_length_le h22, fieldsOfBytes_fieldBytes]

/-- The occurrence of the head block of a structural input: `0`, the input's. -/
theorem cellOccurrence_headBlock_of_ne (parameter : PublicParameter) {domain : HashDomain}
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) (payload : HashInput) :
    cellOccurrence (headBlock (tweakableHashInput parameter domain payload)) =
      occurrenceOf (tweakableHashInput parameter domain payload) := by
  have hfields : slotFields (blockBytes (headBlock (tweakableHashInput parameter domain payload))) =
      hashDomainFields domain := cellFields_headBlock parameter domain payload
  unfold cellOccurrence
  rw [occurrenceOf_of_type_ne (by rw [hfields]; exact type_hashDomainFields_ne_seven hd),
    occurrenceOf_tweakableHashInput_ne _ hd]

/-- The occurrence of the head block of an encoding input: the counter, the input's. -/
theorem cellOccurrence_headBlock_encoding (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) {payload : HashInput}
    (hpayload : payload.length = payloadLength (.encoding lay tree leaf)) :
    cellOccurrence (headBlock (tweakableHashInput parameter (.encoding lay tree leaf) payload)) =
      occurrenceOf (tweakableHashInput parameter (.encoding lay tree leaf) payload) := by
  have hfields : slotFields (blockBytes
      (headBlock (tweakableHashInput parameter (.encoding lay tree leaf) payload))) =
      hashDomainFields (.encoding lay tree leaf) := cellFields_headBlock parameter _ payload
  have h7 : (hashDomainFields (.encoding lay tree leaf)).type = 7 := rfl
  have hlength : (tweakableHashInput parameter (.encoding lay tree leaf) payload).length =
      2 * hashBytes + 22 + 4 := by
    rw [length_tweakableHashInput, hpayload]
    simp only [payloadLength]
    omega
  have hshort : (tweakableHashInput parameter (.encoding lay tree leaf) payload).length < rate := by
    rw [hlength, hashBytes_eq]
    decide
  unfold cellOccurrence
  rw [occurrenceOf, occurrenceOf, hfields, slotFields_tweakableHashInput, ite_eq_left h7]
  apply Fin.ext
  show _ % maxVisits = _ % maxVisits
  rw [blockBytes_headBlock, ite_eq_left hshort, extract_append _ _ _ _ (le_of_eq hlength.symm)]

/-- **The occurrence of the head block of an honest input is the input's.** -/
theorem cellOccurrence_headBlock (parameter : PublicParameter) (domain : HashDomain)
    {payload : HashInput} (hpayload : payload.length = payloadLength domain) :
    cellOccurrence (headBlock (tweakableHashInput parameter domain payload)) =
      occurrenceOf (tweakableHashInput parameter domain payload) := by
  cases domain with
  | encoding lay tree leaf =>
    exact cellOccurrence_headBlock_encoding parameter lay tree leaf hpayload
  | chain => exact cellOccurrence_headBlock_of_ne parameter (fun _ _ _ h ↦ by cases h) payload
  | leaf => exact cellOccurrence_headBlock_of_ne parameter (fun _ _ _ h ↦ by cases h) payload
  | node => exact cellOccurrence_headBlock_of_ne parameter (fun _ _ _ h ↦ by cases h) payload
  | forsLeaf => exact cellOccurrence_headBlock_of_ne parameter (fun _ _ _ h ↦ by cases h) payload
  | forsNode => exact cellOccurrence_headBlock_of_ne parameter (fun _ _ _ h ↦ by cases h) payload
  | forsRoots => exact cellOccurrence_headBlock_of_ne parameter (fun _ _ _ h ↦ by cases h) payload

/-- **The label of a slot is in the label of the cell its first port programs.** -/
theorem slotLabel_subset_cellLabel_headBlock (parameter : PublicParameter) (domain : HashDomain)
    {payload : HashInput} (hpayload : payload.length = payloadLength domain) :
    slotLabel domain (occurrenceOf (tweakableHashInput parameter domain payload)) ⊆
      cellLabel (headBlock (tweakableHashInput parameter domain payload)) := by
  intro name hname
  rw [mem_cellLabel]
  refine ⟨domain, (cellFields_headBlock parameter domain payload).symm, ?_⟩
  rwa [cellOccurrence_headBlock parameter domain hpayload]

end leanSphincs.Quantum
