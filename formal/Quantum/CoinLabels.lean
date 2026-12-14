module

public import Quantum.WinCases
public import Quantum.CoinTargets

@[expose] public section

/-!
# The canonical graph under the coins' labels is the honest table

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the route of
`quantum-security/OPEN-DECISIONS.md` §2). The targets of a classified outcome are read off the
coin view of its read log (`answerTargets`, `Quantum/WinHits.lean`), which depends on the log.
At the positions of the canonical graph whose inputs the honest calls make, the coin view is the
coin hash: there the labels, the canonical inputs and the targets are the coins'.

* `SeededHashes.keccakAnswer`: the Keccak-256 answers of a seeded answering, as an answer
  function. With a SHAKE256 table that agrees with its SHAKE256 answers, the chain and FORS
  secrets and the surrogates of the canonical graph are its values (`otsSecrets_eq_chainStart`,
  `ftsSecrets_eq_forsSecret`, `surrogates_eq_surrogate`).
* `ForsLanded`, `PoolActive`: a FORS position of a landed index or a position outside FORS; an
  active one of those. A pool-active position is a structural slot of the table
  (`inTable_of_poolActive`), and the children of a position with `ForsLanded` have it
  (`forsLanded_of_mem_children`).
* `canonicalInput_eq_slotInput`: under the labels of `keccakAnswer`, the canonical input of a
  pool-active position is the honest input of its slot (`slotInput`), and its label is the value
  at the slot's output (`label_eq_valueAt`). By induction on the depth: the payloads are the
  children's labels, the chain and FORS secrets and, beside the spine, the surrogates.

**Status.** Deterministic bookkeeping; no security bound.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum

open Security Security.Graph Security.PrunedGraph
open Concrete (treeIndexAt leafIndexAt nodePayload leafPayload rootsPayload rootTree leafOfNat)

variable [Params]

/-! ## The answers of a seeded answering -/

namespace SeededHashes

variable (L : SeededHashes)

/-- **The Keccak-256 answers** of a seeded answering, as an answer function. -/
def keccakAnswer : QueryImpl HashSpec Id := fun input ↦ L.hashes (.inl input)

theorem keccakAnswer_apply (input : HashInput) : L.keccakAnswer input = L.keccakValue input :=
  rfl

variable [ShakeTable]
  (hshake : ∀ input read, shakePrefix read (ShakeTable.fn input) = L.shakeValue input read)

include hshake in
/-- The chain secrets of the canonical graph are the chain starts. -/
theorem otsSecrets_eq_chainStart (f : QueryImpl HashSpec Id) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chain : ChainIndex) :
    GraphCorrectness.otsSecrets f L.parameter L.seed lay tree leaf chain =
      L.chainStart lay tree leaf chain := by
  simp only [GraphCorrectness.otsSecrets, Completeness.otsSecret_eq, chainStart, secrets, ← hshake,
    secretOf_shakePrefix_chains]

include hshake in
/-- The FORS secrets of the canonical graph are the FORS secrets. -/
theorem ftsSecrets_eq_forsSecret (f : QueryImpl HashSpec Id) (index : Index) (κ : FTree)
    (leaf : FLeaf) :
    GraphCorrectness.ftsSecrets f L.parameter L.seed index κ leaf = L.forsSecret index κ leaf := by
  simp only [GraphCorrectness.ftsSecrets, Completeness.forsSecretValue_eq, forsSecret, secrets,
    ← hshake, secretOf_shakePrefix_leaves]

include hshake in
/-- The surrogates of the canonical graph are the surrogates, above the kept part. -/
theorem surrogates_eq_surrogate (level : Fin maxLayerHeight)
    (hlower : keptHeight topLayer ≤ level.val) :
    GraphCorrectness.surrogates L.parameter L.seed level = L.surrogate level.val := by
  have hmax := level.isLt
  have hsub := maxLayerHeight_sub_keptHeight
  have hkept : keptHeight topLayer < layerHeight topLayer := by
    rw [Completeness.layerHeight_top]
    omega
  simp only [GraphCorrectness.surrogates, Completeness.surrogateValue,
    surrogateSlot_of_le hlower hmax, surrogate, surrogates, ite_eq_left hkept, secrets, ← hshake]
  rw [secretOf_shakePrefix_surrogates _ (by omega)]

end SeededHashes

/-! ## The pool positions -/

/-- **A FORS position of a landed index, or a position outside FORS.** -/
def ForsLanded : Position → Prop
  | .chain .. => True
  | .leaf .. => True
  | .node .. => True
  | .fleaf index _ _ => Landed index
  | .fnode index _ _ _ => Landed index
  | .froots index => Landed index

/-- **An active position whose input the honest calls make**: an active position outside FORS,
or a FORS position of a landed index. -/
def PoolActive (position : Position) : Prop := active position ∧ ForsLanded position

theorem poolActive_of_forsLanded {position : Position} (hactive : active position)
    (hlanded : ForsLanded position) : PoolActive position :=
  ⟨hactive, hlanded⟩

/-- The children of a position with `ForsLanded` have it. -/
theorem forsLanded_of_mem_children {position child : Position} (hlanded : ForsLanded position)
    (hchild : child ∈ position.children) : ForsLanded child := by
  cases position with
  | chain lay tree leaf chain step =>
    simp only [Position.children] at hchild
    split at hchild
    · rw [List.mem_singleton] at hchild
      subst hchild
      trivial
    · simp at hchild
  | leaf lay tree leaf =>
    simp only [Position.children, List.mem_ofFn] at hchild
    obtain ⟨chain, rfl⟩ := hchild
    trivial
  | node lay tree level node =>
    simp only [Position.children] at hchild
    split at hchild
    · split at hchild
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
        rcases hchild with rfl | rfl <;> trivial
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
        rcases hchild with rfl | rfl <;> trivial
    · simp at hchild
  | fleaf index κ leaf => simp [Position.children] at hchild
  | fnode index κ level node =>
    simp only [Position.children] at hchild
    split at hchild
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
      rcases hchild with rfl | rfl <;> exact hlanded
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
      rcases hchild with rfl | rfl <;> exact hlanded
  | froots index =>
    simp only [Position.children, List.mem_ofFn] at hchild
    obtain ⟨κ, rfl⟩ := hchild
    exact hlanded

/-- A tree of an active key lies in the kept subtree, and the key is kept. -/
theorem treeBits_of_keyActive {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    (h : KeyActive lay tree leaf) : tree.val < 2 ^ treeBits lay ∧ Kept lay leaf := by
  obtain ⟨index, hland, rfl, rfl⟩ := h
  exact ⟨treeIndexAt_lt_of_landed hland lay, Completeness.kept_leafIndexAt index hland lay⟩

/-- **A pool-active position is a structural slot of the table.** -/
theorem inTable_of_poolActive {position : Position} (h : PoolActive position) :
    InTable (.hash position.domain) := by
  obtain ⟨hactive, hlanded⟩ := h
  cases position with
  | chain lay tree leaf chain step => exact treeBits_of_keyActive hactive
  | leaf lay tree leaf => exact treeBits_of_keyActive hactive
  | node lay tree level node =>
    change NodeActive lay tree (level.val + 1) node.val at hactive
    have hmax := level.isLt
    show tree.val < 2 ^ treeBits lay ∧ 1 ≤ level.val + 1 ∧ level.val + 1 ≤ layerHeight lay ∧
      (level.val + 1 ≤ keptHeight lay → node.val < 2 ^ (keptHeight lay - (level.val + 1))) ∧
      (keptHeight lay < level.val + 1 → node.val = 0)
    unfold NodeActive at hactive
    split_ifs at hactive with htop
    · subst htop
      obtain ⟨rfl, hkept⟩ := hactive
      unfold KeptNode at hkept
      refine ⟨rootTree_lt_treeBits _, by omega, by rw [Completeness.layerHeight_top]; omega,
        fun hle ↦ ?_, fun hlt ↦ ?_⟩
      · rw [ite_eq_left hle] at hkept
        exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 hkept
      · rw [ite_eq_right (by omega)] at hkept
        rw [hkept, spineIndex, Nat.zero_div]
    · obtain ⟨hlayer, leaf, hkey, hnode⟩ := hactive
      have hne : lay.val ≠ 0 := fun h ↦ htop (Fin.ext h)
      have hkh := Completeness.keptHeight_of_ne_top lay hne
      obtain ⟨htree, -⟩ := treeBits_of_keyActive hkey
      have hleaf : leaf.val < 2 ^ layerHeight lay := ((keyActive_iff lay tree leaf).1 hkey).2.2
      refine ⟨htree, by omega, hlayer, fun _ ↦ ?_, fun hlt ↦ by omega⟩
      rw [← hnode, hkh]
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      rw [← pow_add, Nat.sub_add_cancel hlayer]
      exact hleaf
  | fleaf index κ leaf => exact hlanded
  | fnode index κ level node => exact ⟨hlanded, node.isLt⟩
  | froots index => exact hlanded

/-! ## The canonical inputs under the labels of the honest answers -/

namespace SeededHashes

variable (L : SeededHashes) [ShakeTable]
  (hshake : ∀ input read, shakePrefix read (ShakeTable.fn input) = L.shakeValue input read)

/-- The canonical input of a position under the labels of `keccakAnswer`. -/
noncomputable abbrev answerInput (position : Position) : HashInput :=
  canonicalGraphInput L.parameter (GraphCorrectness.otsSecrets L.keccakAnswer L.parameter L.seed)
    (GraphCorrectness.ftsSecrets L.keccakAnswer L.parameter L.seed) position
    (graphLabels L.keccakAnswer L.parameter L.seed)

/-- **A label is the value at the slot's output** once the canonical input is the slot's. -/
theorem label_eq_valueAt_of_input {position : Position} (h : PoolActive position)
    (hinput : L.answerInput position = slotInput L.parameter L.valueAt (.hash position.domain)) :
    truncateHash (graphLabels L.keccakAnswer L.parameter L.seed position) =
      L.valueAt (slotOutput (.hash position.domain)) := by
  have hin := inTable_of_poolActive h
  rw [consistent_graphLabels L.keccakAnswer L.parameter L.seed position h.1]
  change truncateHash (L.keccakAnswer (L.answerInput position)) = _
  rw [hinput, keccakAnswer_apply]
  have htarget := L.target_eq_valueAt_slotOutput hin
  rw [L.target_of_inTable hin] at htarget
  exact Option.some.inj htarget

end SeededHashes

/-! ### The positions of a tree and of a FORS tree -/

theorem depth_treePosition (lay : Layer) (tree : TreeIndex) (level : ℕ)
    (hlevel : level ≤ maxLayerHeight) (node : LeafIndex) :
    (GraphCorrectness.treePosition lay tree level hlevel node).depth < chainLength + 1 + level := by
  cases level <;> simp only [GraphCorrectness.treePosition, Position.depth] <;> omega

theorem forsLanded_treePosition (lay : Layer) (tree : TreeIndex) (level : ℕ)
    (hlevel : level ≤ maxLayerHeight) (node : LeafIndex) :
    ForsLanded (GraphCorrectness.treePosition lay tree level hlevel node) := by
  cases level <;> trivial

theorem slotOutput_treePosition (lay : Layer) (tree : TreeIndex) (level : ℕ)
    (hlevel : level ≤ maxLayerHeight) (node : LeafIndex) :
    slotOutput (.hash (GraphCorrectness.treePosition lay tree level hlevel node).domain) =
      treePosition lay tree level node.val := by
  cases level <;> rfl

theorem depth_forsPosition (index : Index) (κ : FTree) (level : ℕ) (hlevel : level ≤ forsHeight)
    (node : FLeaf) : (GraphCorrectness.forsPosition index κ level hlevel node).depth ≤ level := by
  cases level <;> simp only [GraphCorrectness.forsPosition, Position.depth] <;> omega

theorem forsLanded_forsPosition {index : Index} (hland : Landed index) (κ : FTree) (level : ℕ)
    (hlevel : level ≤ forsHeight) (node : FLeaf) :
    ForsLanded (GraphCorrectness.forsPosition index κ level hlevel node) := by
  cases level <;> exact hland

theorem active_forsPosition (index : Index) (κ : FTree) (level : ℕ) (hlevel : level ≤ forsHeight)
    (node : FLeaf) : active (GraphCorrectness.forsPosition index κ level hlevel node) := by
  cases level <;> trivial

theorem slotOutput_forsPosition (index : Index) (κ : FTree) (level : ℕ)
    (hlevel : level ≤ forsHeight) (node : FLeaf) (hnode : node.val < 2 ^ (forsHeight - level)) :
    slotOutput (.hash (GraphCorrectness.forsPosition index κ level hlevel node).domain) =
      forsPosition index κ level node.val := by
  cases level with
  | zero => rfl
  | succ level =>
    simp only [GraphCorrectness.forsPosition, Position.domain, slotOutput, Nat.mod_eq_of_lt hnode]

/-- A tree with an active node is active. -/
theorem treeActive_of_nodeActive {lay : Layer} {tree : TreeIndex} {level node : ℕ}
    (h : NodeActive lay tree level node) : TreeActive lay tree := by
  unfold NodeActive at h
  split_ifs at h with htop
  · subst htop
    rw [h.1]
    exact treeActive_rootTree
  · obtain ⟨-, leaf, ⟨index, hland, htree, -⟩, -⟩ := h
    exact ⟨index, hland, htree⟩

/-- The off-spine sibling at a level above the kept part is a boundary position. -/
theorem boundary_treePosition_one (surrogates : Fin maxLayerHeight → Digest) (level : ℕ)
    (hlower : keptHeight topLayer ≤ level) (hmax : level < maxLayerHeight) (node : LeafIndex)
    (hnode : node.val = 1) :
    boundary surrogates (GraphCorrectness.treePosition topLayer rootTree level hmax.le node) =
      some (surrogates ⟨level, hmax⟩) := by
  have hb : boundaryIndex level = 1 := by
    simp only [boundaryIndex, spineIndex, Nat.zero_div]
    rfl
  cases level with
  | zero =>
    have h0 : keptHeight topLayer = 0 := by omega
    simp [GraphCorrectness.treePosition, boundary, hnode, hb, h0]
  | succ level =>
    simp [GraphCorrectness.treePosition, boundary, hmax, hlower, hnode, hb]

/-! ### The induction -/

namespace SeededHashes

variable (L : SeededHashes) [ShakeTable]
  (hshake : ∀ input read, shakePrefix read (ShakeTable.fn input) = L.shakeValue input read)

omit [ShakeTable] in
theorem flatMap_bytes_singleton (value : Digest) :
    List.flatMap (bytesLE hashBytes) [value] = bytesLE hashBytes value :=
  List.append_nil _

/-- The labels of `keccakAnswer`. -/
noncomputable abbrev honestLabels : CanonicalGraphLabels :=
  graphLabels L.keccakAnswer L.parameter L.seed

/-- The labels below a position are the values at their slots' outputs. -/
def LabelsBelow (position : Position) : Prop :=
  ∀ child : Position, child.depth < position.depth → PoolActive child →
    truncateHash (L.honestLabels child) = L.valueAt (slotOutput (.hash child.domain))

include hshake in
theorem answerInput_chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (step : ChainStep) (hkey : KeyActive lay tree leaf)
    (hbelow : L.LabelsBelow (.chain lay tree leaf chain step)) :
    L.answerInput (.chain lay tree leaf chain step) =
      slotInput L.parameter L.valueAt (.hash (.chain lay tree leaf chain step)) := by
  unfold answerInput canonicalGraphInput
  rw [slotInput, L.payload_chain]
  simp only [Position.domain]
  congr 1
  by_cases h0 : step.val = 0
  · simp only [canonicalGraphSlots, h0, ↓reduceIte]
    refine (flatMap_bytes_singleton _).trans ?_
    rw [L.otsSecrets_eq_chainStart hshake]
    simp [chainValue, chainFrom]
  · have hpos : 0 < step.val := Nat.pos_of_ne_zero h0
    have hstep := step.isLt
    simp only [canonicalGraphSlots, h0, ↓reduceIte, Position.children, hpos, ↓reduceDIte,
      List.map_cons, List.map_nil]
    refine (flatMap_bytes_singleton _).trans ?_
    rw [hbelow (.chain lay tree leaf chain ⟨step.val - 1, by omega⟩)
      (by simp only [Position.depth]; omega) ⟨hkey, trivial⟩]
    simp only [slotOutput, Position.domain]
    rw [Nat.sub_add_cancel hpos, L.valueAt_chainPosition lay tree leaf chain (by omega)]

theorem answerInput_leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hkey : KeyActive lay tree leaf) (hbelow : L.LabelsBelow (.leaf lay tree leaf)) :
    L.answerInput (.leaf lay tree leaf) =
      slotInput L.parameter L.valueAt (.hash (.leaf lay tree leaf)) := by
  unfold answerInput canonicalGraphInput canonicalGraphSlots
  simp only [Position.children, Position.domain, List.map_ofFn]
  rw [slotInput]
  congr 1
  simp only [slotPayloadFrom, leafPayload]
  apply congrArg (fun values : List Digest ↦ values.flatMap (bytesLE hashBytes))
  apply congrArg List.ofFn
  funext chain
  simp only [Function.comp_apply]
  have hlast : Position.lastChainStep.val + 1 = chainLength - 1 := by
    have := two_le_chainLength
    simp only [Position.lastChainStep]
    omega
  rw [hbelow (.chain lay tree leaf chain Position.lastChainStep)
    (by simp only [Position.depth, Position.lastChainStep]; omega) ⟨hkey, trivial⟩]
  simp only [slotOutput, Position.domain]
  rw [hlast]

include hshake in
theorem answerInput_node (lay : Layer) (tree : TreeIndex) (level : Fin maxLayerHeight)
    (node : LeafIndex) (hpool : PoolActive (.node lay tree level node))
    (hbelow : L.LabelsBelow (.node lay tree level node)) :
    L.answerInput (.node lay tree level node) =
      slotInput L.parameter L.valueAt (.hash (.node lay tree (level.val + 1) node.val)) := by
  have hin := inTable_of_poolActive hpool
  obtain ⟨-, -, hlayer, hkeptb, hspine⟩ := hin
  have hnodeActive : NodeActive lay tree (level.val + 1) node.val := hpool.1
  have htree := treeActive_of_nodeActive hnodeActive
  have hmax := level.isLt
  have hKL := Completeness.keptHeight_le lay
  have hidx : 2 * node.val + 1 < 2 ^ maxLayerHeight := by
    by_cases hle : level.val + 1 ≤ keptHeight lay
    · exact kept_node_lt (by omega) hle (hkeptb hle)
    · rw [hspine (by omega)]
      exact GraphCorrectness.one_lt_leaf_capacity
  rw [show (Position.node lay tree level node) =
    GraphCorrectness.treePosition lay tree (level.val + 1) (by omega) node from rfl] at hbelow ⊢
  have hdepth : (GraphCorrectness.treePosition lay tree (level.val + 1) (by omega) node).depth =
    chainLength + 1 + level.val := rfl
  unfold answerInput
  rw [GraphCorrectness.tree_input L.keccakAnswer L.parameter L.seed _ lay tree level.val
    (by omega) node hidx, slotInput]
  congr 1
  simp only [slotPayloadFrom, Nat.add_sub_cancel]
  split_ifs with hle
  · have hnode := hkeptb hle
    have hsub : keptHeight lay - level.val = keptHeight lay - (level.val + 1) + 1 := by omega
    have hchild : ∀ bit < 2, (2 * node.val + bit) / 2 ^ (keptHeight lay - level.val) = 0 := by
      intro bit hbit
      rw [hsub, GraphCorrectness.double_div_pow _ _ bit hbit]
      exact Nat.div_eq_of_lt hnode
    have hrange : ∀ bit < 2, 2 * node.val + bit < 2 ^ (layerHeight lay - level.val) := by
      intro bit hbit
      have h1 : 2 * node.val + bit < 2 ^ (keptHeight lay - level.val) := by
        rw [hsub, pow_succ]
        omega
      exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hleft := GraphCorrectness.treePosition_active_below lay tree htree level.val (by omega)
      (by omega) ⟨2 * node.val, by omega⟩ (by simpa using hrange 0 (by decide))
      (by simpa using hchild 0 (by decide))
    have hright := GraphCorrectness.treePosition_active_below lay tree htree level.val (by omega)
      (by omega) ⟨2 * node.val + 1, hidx⟩ (hrange 1 (by decide)) (hchild 1 (by decide))
    rw [hbelow _ (by rw [hdepth]; exact depth_treePosition ..)
        ⟨hleft, forsLanded_treePosition ..⟩,
      hbelow _ (by rw [hdepth]; exact depth_treePosition ..)
        ⟨hright, forsLanded_treePosition ..⟩,
      slotOutput_treePosition, slotOutput_treePosition]
  · have hlower : keptHeight lay ≤ level.val := by omega
    have hzero := hspine (by omega)
    have htop : lay = topLayer := by
      by_contra hne
      have := Completeness.keptHeight_of_ne_top lay fun h ↦ hne (Fin.ext h)
      omega
    subst htop
    have hroot : tree = rootTree := treeActive_top tree htree
    subst hroot
    have hspineActive := GraphCorrectness.spinePosition_active level.val hlower (by omega)
    have hleftEq : (⟨2 * node.val, by omega⟩ : LeafIndex) =
        ⟨spineIndex level.val, (GraphCorrectness.spineIndex_range level.val hlower
          (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩ :=
      Fin.ext (by simp only [hzero, spineIndex, Nat.zero_div])
    rw [hleftEq, hbelow _ (by rw [hdepth]; exact depth_treePosition ..)
        ⟨hspineActive, forsLanded_treePosition ..⟩, slotOutput_treePosition,
      boundaryCorrect_graphLabels L.keccakAnswer L.parameter L.seed _ _
        (boundary_treePosition_one _ level.val hlower hmax _ (by simp only [hzero])),
      L.surrogates_eq_surrogate hshake ⟨level.val, hmax⟩ hlower,
      L.valueAt_surrogatePosition hmax]
    simp only [spineIndex, Nat.zero_div]

include hshake in
theorem answerInput_fleaf (index : Index) (κ : FTree) (leaf : FLeaf) :
    L.answerInput (.fleaf index κ leaf) =
      slotInput L.parameter L.valueAt (.hash (.forsLeaf index κ leaf)) := by
  unfold answerInput
  rw [GraphCorrectness.fleaf_input, slotInput]
  exact congrArg (tweakableHashInput L.parameter (.forsLeaf index κ leaf))
    (congrArg (bytesLE hashBytes) (L.ftsSecrets_eq_forsSecret hshake _ index κ leaf))

theorem answerInput_fnode (index : Index) (κ : FTree) (level : FLevel)
    (node : Fin (2 ^ (forsHeight - (level.val + 1)))) (hland : Landed index)
    (hbelow : L.LabelsBelow (.fnode index κ level node)) :
    L.answerInput (.fnode index κ level node) =
      slotInput L.parameter L.valueAt (.hash (Position.fnode index κ level node).domain) := by
  have hl : level.val + 1 ≤ forsHeight := level.isLt
  have hnode : node.val < 2 ^ forsHeight :=
    node.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have hc := child_index_bound hl node.isLt
  have hdepth : (Position.fnode index κ level node).depth = 1 + level.val := rfl
  have heq : Position.fnode index κ level node =
      GraphCorrectness.forsPosition index κ (level.val + 1) hl ⟨node.val, hnode⟩ := by
    simp only [GraphCorrectness.forsPosition, Nat.mod_eq_of_lt node.isLt]
  rw [heq] at hbelow
  unfold answerInput
  rw [heq, GraphCorrectness.fnode_input L.keccakAnswer L.parameter L.seed _ index κ level.val hl
    ⟨node.val, hnode⟩ node.isLt, ← heq]
  simp only [Position.domain, slotInput, slotPayloadFrom]
  have hc0 : 2 * node.val < 2 ^ (forsHeight - level.val) := by omega
  have hleft : 2 * node.val < 2 ^ forsHeight :=
    Nat.lt_of_succ_lt (fors_child_lt_capacity hl node.isLt)
  have hright : 2 * node.val + 1 < 2 ^ forsHeight := fors_child_lt_capacity hl node.isLt
  have hd0 := depth_forsPosition index κ level.val (by omega) ⟨2 * node.val, hleft⟩
  have hd1 := depth_forsPosition index κ level.val (by omega) ⟨2 * node.val + 1, hright⟩
  rw [hbelow (GraphCorrectness.forsPosition index κ level.val (by omega) ⟨2 * node.val, hleft⟩)
      (by rw [← heq, hdepth]; omega)
      ⟨active_forsPosition .., forsLanded_forsPosition hland ..⟩,
    hbelow (GraphCorrectness.forsPosition index κ level.val (by omega)
        ⟨2 * node.val + 1, hright⟩)
      (by rw [← heq, hdepth]; omega)
      ⟨active_forsPosition .., forsLanded_forsPosition hland ..⟩,
    slotOutput_forsPosition _ _ _ _ _ hc0, slotOutput_forsPosition _ _ _ _ _ hc]

theorem answerInput_froots (index : Index) (hland : Landed index)
    (hbelow : L.LabelsBelow (.froots index)) :
    L.answerInput (.froots index) =
      slotInput L.parameter L.valueAt (.hash (.forsRoots index)) := by
  have ha := Params.forsHeight_ge
  unfold answerInput
  rw [GraphCorrectness.froots_input, slotInput]
  congr 1
  simp only [slotPayloadFrom]
  congr 1
  funext κ
  rw [hbelow (Position.froot index κ)
    (by simp only [Position.froot, Position.depth, Concrete.rootLevel]; omega)
    ⟨trivial, hland⟩]
  simp only [Position.froot, Position.domain, slotOutput, Concrete.rootLevel]
  rw [Nat.sub_add_cancel (by omega)]

include hshake in
/-- **Under the labels of the honest answers, the canonical input of a pool-active position is
the honest input of its slot.** -/
theorem answerInput_eq_slotInput :
    ∀ position, PoolActive position →
      L.answerInput position = slotInput L.parameter L.valueAt (.hash position.domain) := by
  intro position
  induction hk : position.depth using Nat.strong_induction_on generalizing position with
  | _ k ih =>
    intro hpool
    have hbelow : L.LabelsBelow position := fun child hchild hpool' ↦
      L.label_eq_valueAt_of_input hpool' (ih child.depth (hk ▸ hchild) child rfl hpool')
    cases position with
    | chain lay tree leaf chain step => exact L.answerInput_chain hshake _ _ _ _ _ hpool.1 hbelow
    | leaf lay tree leaf => exact L.answerInput_leaf _ _ _ hpool.1 hbelow
    | node lay tree level node => exact L.answerInput_node hshake _ _ _ _ hpool hbelow
    | fleaf index κ leaf => exact L.answerInput_fleaf hshake _ _ _
    | fnode index κ level node => exact L.answerInput_fnode _ _ _ _ hpool.2 hbelow
    | froots index => exact L.answerInput_froots _ hpool.2 hbelow

include hshake in
/-- **Under the labels of the honest answers, the label of a pool-active position is the value
at its slot's output.** -/
theorem label_eq_valueAt {position : Position} (h : PoolActive position) :
    truncateHash (L.honestLabels position) = L.valueAt (slotOutput (.hash position.domain)) :=
  L.label_eq_valueAt_of_input h (L.answerInput_eq_slotInput hshake position h)

end SeededHashes

end leanSphincs.Quantum

end
