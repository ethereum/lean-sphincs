module

public import Proof.V2.Front.H5.Ask
public import Proof.Classification.Tree
public import Proof.Classification.Accepted

@[expose] public section

/-!
# H5, the canonical folds of a layer tree (P1A Theorem 5.1, step 1; REVIEW-H5 §1.1)

The canonical fold of an active key: starting from the key's canonical WOTS+C public key and folding along the
public authentication path (`GraphView.publicData`), every level reaches the label of the node above the key
(`canonFold_value`) through that node's canonical input (`canonFold_input`). At the tree's height this is the
public root of the tree (`canonFold_root`).

`case_tree` compares the verifier's fold with the canonical one (`merkleFold_same_index`): a fold reaching the
public root from another leaf value or path has a non-canonical node input hitting the node's label, a structural
target (`target_of_noncanonical`), which a good path never answers (`structural_miss`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## Positions of a layer tree -/

/-- The position of the node at `level` and `index` of a layer tree. -/
abbrev treePos (lay : Layer) (tree : TreeIndex) (level : ℕ) (hlevel : level ≤ maxLayerHeight) (index : LeafIndex) :
    Position :=
  GraphCorrectness.treePosition lay tree level hlevel index

theorem treePos_congr {lay : Layer} {tree : TreeIndex} {level : ℕ} {h h' : level ≤ maxLayerHeight}
    {i j : LeafIndex} (hij : i.val = j.val) : treePos lay tree level h i = treePos lay tree level h' j := by
  rw [Fin.ext hij]

/-- The canonical input of a node of a layer tree is the node payload of its children's labels. -/
theorem canonInput_node (ω : Sample) (lay : Layer) (tree : TreeIndex) (level : ℕ)
    (hlevel : level + 1 ≤ maxLayerHeight) (index : LeafIndex) (hindex : 2 * index.val + 1 < 2 ^ maxLayerHeight) :
    canonInput ω (treePos lay tree (level + 1) hlevel index) =
      tweakableHashInput ω.parameter (.node lay tree (level + 1) index.val)
        (nodePayload (truncateHash (labels ω (treePos lay tree level (by omega) ⟨2 * index.val, by omega⟩)))
          (truncateHash (labels ω (treePos lay tree level (by omega) ⟨2 * index.val + 1, hindex⟩)))) := by
  -- V1's `tree_input`, at an arbitrary oracle, seed and SHAKE table: a node's slots read only the labels.
  exact @GraphCorrectness.tree_input _ ⟨fun _ => 0⟩ (fun _ => 0) ω.parameter 0 (labels ω) lay tree level hlevel
    index hindex

/-- The canonical input of a node, ordered by the bit of a child. -/
theorem canonInput_ordered (ω : Sample) (lay : Layer) (tree : TreeIndex) (level : ℕ)
    (hlevel : level + 1 ≤ maxLayerHeight) (current : LeafIndex) :
    canonInput ω (treePos lay tree (level + 1) hlevel
        ⟨current.val / 2, (Nat.div_le_self _ _).trans_lt current.isLt⟩) =
      tweakableHashInput ω.parameter (.node lay tree (level + 1) (current.val / 2))
        (orderedPayload (current.val.testBit 0)
          (truncateHash (labels ω (treePos lay tree level (by omega) current)))
          (truncateHash (labels ω (treePos lay tree level (by omega)
            ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt GraphCorrectness.one_lt_leaf_capacity⟩)))) := by
  have hglobal : 2 * (current.val / 2) + 1 < 2 ^ maxLayerHeight := by
    have hc := current.isLt
    have hpos : 0 < maxLayerHeight := by omega
    have h2 : 2 ^ maxLayerHeight = 2 * 2 ^ (maxLayerHeight - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    omega
  rw [canonInput_node ω lay tree level hlevel _ hglobal]
  have hparts := Nat.div_add_mod current.val 2
  cases hb : current.val.testBit 0 with
  | false =>
      have hm := Nat.mod_two_eq_zero_iff_testBit_zero.mpr hb
      have hcurrent : (⟨2 * (current.val / 2), by omega⟩ : LeafIndex) = current := Fin.ext (by dsimp only; omega)
      have hsibling : (⟨2 * (current.val / 2) + 1, hglobal⟩ : LeafIndex) =
          ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt GraphCorrectness.one_lt_leaf_capacity⟩ := by
        apply Fin.ext
        change 2 * (current.val / 2) + 1 = current.val ^^^ 1
        rw [Nat.xor_one_of_even (Nat.even_iff.mpr hm)]
        omega
      simp only [orderedPayload, Bool.false_eq_true, ↓reduceIte, hcurrent, hsibling]
  | true =>
      have hm := Nat.mod_two_eq_one_iff_testBit_zero.mpr hb
      have hcurrent : (⟨2 * (current.val / 2) + 1, hglobal⟩ : LeafIndex) = current :=
        Fin.ext (by dsimp only; omega)
      have hsibling : (⟨2 * (current.val / 2), by omega⟩ : LeafIndex) =
          ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt GraphCorrectness.one_lt_leaf_capacity⟩ := by
        apply Fin.ext
        change 2 * (current.val / 2) = current.val ^^^ 1
        rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr hm)]
        omega
      simp only [orderedPayload, ↓reduceIte, hcurrent, hsibling]

/-! ## Node inputs -/

/-- A tweakable input of the layer domains of WOTS+C public keys and tree nodes is structural, given a payload of
whole digests below the hidden rows' length. -/
theorem hashCase_layer (v : Virt) (dom : HashDomain) (hdom : (∃ lay tree leaf, dom = .leaf lay tree leaf) ∨
      ∃ lay tree level idx, dom = .node lay tree level idx) (hrange : dom.InRange)
    (payload : HashInput) (hlen : payload.length ≤ hashBytes * numChains)
    (hlen' : payload.length ≠ 2 * hashBytes + 56) :
    hashCase v (tweakableHashInput v.parameter dom payload) = .structural := by
  obtain ⟨-, -, hc, -⟩ := Params.code
  refine hashCase_tweakable v dom payload ?_ hrange ?_ ?_ ?_ hlen'
  · simp only [Short.IsShort, Short.bound, tweakableHashInput_length']
    omega
  · intro a
    rcases hdom with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases a <;> simp [Address.position, Position.domain]
  · intro I κ nd
    rcases hdom with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [pairPosition, Position.domain]
  · intro _ _ _
    rcases hdom with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp

theorem orderedPayload_length (bit : Bool) (a b : Digest) : (orderedPayload bit a b).length = 2 * hashBytes := by
  have ha := bytesLE_length hashBytes a
  have hb := bytesLE_length hashBytes b
  cases bit <;> simp only [orderedPayload, nodePayload, List.length_append, ha, hb, Bool.false_eq_true,
    ↓reduceIte] <;> ring

/-! ## The verifier's WOTS+C public key -/

/-- The leaf value a layer recovers is the truncated answer to its WOTS+C public-key input, a query of the run. -/
theorem otsLeaf_value (f : QueryImpl HashSpec Id) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (msg : HashInput) (ctr : Counter) (values : ChainIndex → Digest) (v : Digest)
    (h : evalWithAnswerFn f (otsLeaf P lay tree leaf msg ctr values : OracleComp HashSpec (Option Digest)) = some v) :
    ∃ w, evalWithAnswerFn f (encode P lay tree leaf msg ctr : OracleComp HashSpec (Option Encoding)) = some w ∧
      tweakableHashInput P (.leaf lay tree leaf) (leafPayload fun i =>
          evalWithAnswerFn f (recoverChain P lay tree leaf i (w i) (values i) : OracleComp HashSpec Digest)) ∈
        queriedInputs f (otsLeaf P lay tree leaf msg ctr values : OracleComp HashSpec (Option Digest)) ∧
      v = truncateHash (f (tweakableHashInput P (.leaf lay tree leaf) (leafPayload fun i =>
          evalWithAnswerFn f (recoverChain P lay tree leaf i (w i) (values i) : OracleComp HashSpec Digest)))) := by
  cases henc : evalWithAnswerFn f (encode P lay tree leaf msg ctr : OracleComp HashSpec (Option Encoding)) with
  | none =>
      simp only [otsLeaf, evalWithAnswerFn_bind, henc, evalWithAnswerFn_pure, reduceCtorEq] at h
  | some w =>
      refine ⟨w, rfl, ?_, ?_⟩
      · rw [otsLeaf]
        apply queriedInputs_mono_bind_right
        rw [henc]
        apply queriedInputs_mono_bind_right
        apply queriedInputs_mono_bind_left
        simp only [Completeness.eval_sequenceFin, leafHash, queriedInputs_tweakableHash, List.mem_singleton]
      · simp only [otsLeaf, evalWithAnswerFn_bind, henc, Completeness.eval_sequenceFin, evalWithAnswerFn_pure,
          leafHash, Completeness.eval_tweakableHash, Option.some.injEq] at h
        exact h.symm

theorem leafPayload_length (e : ChainIndex → Digest) : (leafPayload e).length = hashBytes * numChains := by
  simp [leafPayload, Graph.flatMap_digests_length]

/-! ## WOTS+C public keys -/

/-- The canonical input of a WOTS+C public key: the key's chain tops. -/
theorem canonInput_leaf (ω : Sample) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    canonInput ω (.leaf lay tree leaf) = tweakableHashInput ω.parameter (.leaf lay tree leaf)
      (leafPayload fun i => truncateHash (labels ω (.chain lay tree leaf i Position.lastChainStep))) := by
  simp only [canonInput, Graph.canonicalGraphInput, Graph.canonicalGraphSlots, Position.children, Position.domain,
    List.map_ofFn, leafPayload]
  rfl

/-- On a table extending the known coordinates, a chain coordinate above the secret is the truncated label of
the step below (`HiddenBridge.graphCoordinates_T`). -/
theorem table_chain (ω : Sample) (ht : TableOk ω) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (i : ChainIndex) (n : ℕ) (hn : n + 1 < chainLength) :
    ω.table (.chain lay tree leaf i ⟨n + 1, hn⟩) =
      truncateHash (labels ω (.chain lay tree leaf i ⟨n, by omega⟩)) := by
  have h := congrFun (graphCoordinates_T ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ht)
    (.chain lay tree leaf i ⟨n + 1, hn⟩)
  rw [← h]
  simp [Reduce.graphCoordinates, HiddenGraph.coordinates, labels]

/-- A fold queries its node input at every level below its height (V1 `merkleInput_mem`, which carries a SHAKE
table it does not use). -/
theorem merkleInput_queried (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : ℕ → ℕ → HashDomain) (index : ℕ) (path : ℕ → Digest) (value : Digest)
    (levels level : ℕ) (hlevel : level < levels) :
    merkleInput f parameter domain index path value level ∈
      queriedInputs f (merkleFold parameter domain index path levels value) := by
  induction levels with
  | zero => omega
  | succ levels ih =>
      rw [merkleFold, queriedInputs_bind, queriedInputs_tweakableHash, List.mem_append]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlevel with hlt | rfl
      · exact Or.inl (ih hlt)
      · exact Or.inr (by simp only [List.mem_singleton]; rfl)

/-! ## The canonical fold of an active key -/

/-- The public authentication path of a key, extended by zero above its tree's height. -/
noncomputable def canonPath (ω : Sample) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (level : ℕ) : Digest :=
  if h : level < layerHeight lay then ω.data.treePath lay tree leaf ⟨level, h⟩ else 0

/-- The node domains of a layer tree, as `merkleFold` reads them. -/
abbrev nodeDom (lay : Layer) (tree : TreeIndex) : ℕ → ℕ → HashDomain := fun level index => .node lay tree level index

theorem leafIndex_div_lt (L : LeafIndex) (n : ℕ) : L.val / 2 ^ n < 2 ^ maxLayerHeight :=
  (Nat.div_le_self _ _).trans_lt L.isLt

/-- A kept leaf of a layer sits below `2 ^ keptHeight`. -/
theorem keyActive_lt {lay : Layer} {tree : TreeIndex} {L : LeafIndex} (hka : PrunedGraph.KeyActive lay tree L) :
    L.val < 2 ^ keptHeight lay := by
  obtain ⟨I, hI, -, rfl⟩ := hka
  have h := Completeness.kept_leafIndexAt I hI lay
  unfold Kept at h
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 h

/-- The nodes above an active key are active (`PrunedGraph.NodeActive`; the spine of the top tree). -/
theorem node_active {lay : Layer} {tree : TreeIndex} {L : LeafIndex} (hka : PrunedGraph.KeyActive lay tree L)
    (level : ℕ) (hlevel : level + 1 ≤ layerHeight lay) :
    PrunedGraph.active (treePos lay tree (level + 1) (hlevel.trans (layerHeight_le lay))
      ⟨L.val / 2 ^ (level + 1), leafIndex_div_lt L _⟩) := by
  change PrunedGraph.NodeActive lay tree (level + 1) (L.val / 2 ^ (level + 1))
  have hlt := keyActive_lt hka
  unfold PrunedGraph.NodeActive
  split_ifs with htop
  · subst htop
    obtain ⟨I, -, htree, -⟩ := hka
    refine ⟨htree ▸ treeIndexAt_top I, ?_⟩
    unfold KeptNode
    split_ifs with hle
    · rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hle]
      exact Nat.div_eq_of_lt hlt
    · simp only [spineIndex, Nat.zero_div]
      exact Nat.div_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · exact ⟨hlevel, L, hka, rfl⟩

/-- The fold's input at `level` is the canonical input of the node above, once its value at `level` is the label
below. -/
theorem canonFold_input (ω : Sample) {lay : Layer} {tree : TreeIndex} {L : LeafIndex} (value : Digest)
    (level : ℕ) (hl : level < layerHeight lay)
    (hv : merkleValue (impl ω) ω.parameter (nodeDom lay tree) L.val (canonPath ω lay tree L) value level =
      truncateHash (labels ω (treePos lay tree level (hl.le.trans (layerHeight_le lay))
        ⟨L.val / 2 ^ level, leafIndex_div_lt L _⟩))) :
    merkleInput (impl ω) ω.parameter (nodeDom lay tree) L.val (canonPath ω lay tree L) value level =
      canonInput ω (treePos lay tree (level + 1) (hl.trans_le (layerHeight_le lay))
        ⟨L.val / 2 ^ (level + 1), leafIndex_div_lt L _⟩) := by
  set current : LeafIndex := ⟨L.val / 2 ^ level, leafIndex_div_lt L _⟩ with hcur
  have hdiv : current.val / 2 = L.val / 2 ^ (level + 1) := by
    simp only [hcur, Nat.div_div_eq_div_mul, pow_succ]
  rw [treePos_congr (h := hl.trans_le (layerHeight_le lay)) (h' := hl.trans_le (layerHeight_le lay))
      (i := ⟨L.val / 2 ^ (level + 1), leafIndex_div_lt L _⟩)
      (j := ⟨current.val / 2, (Nat.div_le_self _ _).trans_lt current.isLt⟩) hdiv.symm,
    canonInput_ordered ω lay tree level (hl.trans_le (layerHeight_le lay)) current, merkleInput, hv]
  have hbit : current.val.testBit 0 = L.val.testBit level := by
    simp only [hcur, Nat.testBit_div_two_pow, Nat.zero_add]
  have hpath : canonPath ω lay tree L level = truncateHash (labels ω (treePos lay tree level
      (hl.le.trans (layerHeight_le lay))
      ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt GraphCorrectness.one_lt_leaf_capacity⟩)) := by
    simp only [canonPath, hl, ↓reduceDIte, data_eq_publicData]
    rfl
  rw [hpath, hbit, ← hdiv]

/-- **The canonical fold of an active key** (P1A Theorem 5.1, step 1): from the key's canonical public key along
the public path, the fold reaches the label of the node above the key at each level. -/
theorem canonFold_value (ω : Sample) (ht : TableOk ω) {lay : Layer} {tree : TreeIndex} {L : LeafIndex}
    (hka : PrunedGraph.KeyActive lay tree L) :
    ∀ level (h : level ≤ layerHeight lay),
      merkleValue (impl ω) ω.parameter (nodeDom lay tree) L.val (canonPath ω lay tree L)
          (truncateHash (labels ω (.leaf lay tree L))) level =
        truncateHash (labels ω (treePos lay tree level (h.trans (layerHeight_le lay))
          ⟨L.val / 2 ^ level, leafIndex_div_lt L _⟩))
  | 0, _ => by
      rw [merkleValue_zero]
      exact congrArg (fun i => truncateHash (labels ω (.leaf lay tree i))) (Fin.ext (by simp))
  | level + 1, h => by
      rw [merkleValue_succ, canonFold_input ω _ level h (canonFold_value ω ht hka level (by omega))]
      exact answer_canonical ω ht _ (node_active hka level h)

/-- The canonical fold of an active key reaches the public root of its tree. -/
theorem canonFold_root (ω : Sample) (ht : TableOk ω) {lay : Layer} {tree : TreeIndex} {L : LeafIndex}
    (hka : PrunedGraph.KeyActive lay tree L) :
    merkleValue (impl ω) ω.parameter (nodeDom lay tree) L.val (canonPath ω lay tree L)
        (truncateHash (labels ω (.leaf lay tree L))) (layerHeight lay) = ω.data.treeRoot lay tree := by
  rw [canonFold_value ω ht hka _ le_rfl, data_eq_publicData]
  have h0 : L.val / 2 ^ layerHeight lay = 0 :=
    Nat.div_eq_of_lt ((keyActive_lt hka).trans_le
      (Nat.pow_le_pow_right (by norm_num) (Completeness.keptHeight_le lay)))
  exact congrArg (fun p => truncateHash (labels ω p)) (treePos_congr h0)

/-! ## Matches against the canonical fold -/

/-- **A match against the canonical fold is a structural hit** (P1A Theorem 5.1, step 1; `target_of_noncanonical`):
a queried node input at the canonical fold's address, different from its canonical input, whose answer is the
node's label, is a structural target, which a good path never answers. -/
theorem merkleMatch_false {ω : Sample} (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) {s : World} {F : SignedMessage}
    {log : QueryLog SigningSpec} (W : WinWitness ω s F log) (hg : PathGood s) {lay : Layer} {tree : TreeIndex}
    {L0 : LeafIndex} (hka : PrunedGraph.KeyActive lay tree L0) (L : ℕ) (path : ℕ → Digest) (value : Digest)
    (level : ℕ) (hlt : level < layerHeight lay)
    (hmem : merkleInput (impl ω) ω.parameter (nodeDom lay tree) L path value level ∈
      queriedInputs (impl ω) (verifyRun ω F))
    (hm : MerkleMatch (impl ω) ω.parameter (nodeDom lay tree) L L0.val path (canonPath ω lay tree L0) value
      (truncateHash (labels ω (.leaf lay tree L0))) level) : False := by
  obtain ⟨hpar, hne, hhit⟩ := hm
  have hcan := canonFold_input ω _ level hlt (canonFold_value ω ht hka level hlt.le)
  have hsucc := canonFold_value ω ht hka (level + 1) hlt
  have hp := node_active hka level hlt
  set p := treePos lay tree (level + 1) (hlt.trans_le (layerHeight_le lay))
    ⟨L0.val / 2 ^ (level + 1), leafIndex_div_lt L0 _⟩ with hpdef
  set y := merkleInput (impl ω) ω.parameter (nodeDom lay tree) L path value level with hy
  set payload := orderedPayload (L.testBit level)
    (merkleValue (impl ω) ω.parameter (nodeDom lay tree) L path value level) (path level)
  have hyp : y = tweakableHashInput ω.parameter p.domain payload := by
    simp only [hy, merkleInput, nodeDom, hpar]
    rfl
  have hlen : payload.length ≠ 2 * hashBytes + 56 := by
    rw [orderedPayload_length]; omega
  have htarget := target_of_noncanonical ω p hp payload hlen (by rw [← hyp, ← hcan]; exact hne)
  have hcase : hashCase ω.virt y = .structural := by
    rw [hyp]
    refine hashCase_layer ω.virt _ (Or.inr ⟨_, _, _, _, rfl⟩) (Position.domain_inRange p) payload ?_ hlen
    obtain ⟨-, -, hc, -⟩ := Params.code
    rw [orderedPayload_length, hc]
    omega
  refine structural_miss W hg hω (W.trace y hmem) hcase ?_
  have hh : truncateHash (ω.answerFn y) = truncateHash (labels ω p) := hhit.trans hsucc
  rw [hh, hyp]
  exact htarget

/-! ## The unlanded index -/

/-- The first key of the top tree is active. -/
theorem keyActive_top_zero : PrunedGraph.KeyActive topLayer rootTree ⟨0, Nat.two_pow_pos _⟩ := by
  refine ⟨⟨0, Nat.two_pow_pos _⟩, by simp [Landed], treeIndexAt_top _, Fin.ext ?_⟩
  simp [leafIndexAt]

/-- A boundary hit is a structural hit: an input at a boundary node of the top tree whose answer is the node's
surrogate label is a target (`target_boundary`). -/
theorem boundary_false {ω : Sample} (hω : ¬ ω.virt.Bad₀) {s : World} {F : SignedMessage}
    {log : QueryLog SigningSpec} (W : WinWitness ω s F log) (hg : PathGood s) (h : ℕ)
    (hh : keptHeight topLayer ≤ h) (hlt : h < layerHeight topLayer) (hb : boundaryIndex h < 2 ^ maxLayerHeight)
    (payload : HashInput) (hlen : payload.length ≤ hashBytes * numChains) (hlen' : payload.length ≠ 2 * hashBytes + 56)
    (hmem : tweakableHashInput ω.parameter (treePos topLayer rootTree h (hlt.le.trans (layerHeight_le _))
        ⟨boundaryIndex h, hb⟩).domain payload ∈ queriedInputs (impl ω) (verifyRun ω F))
    (hans : truncateHash (ω.answerFn (tweakableHashInput ω.parameter (treePos topLayer rootTree h
        (hlt.le.trans (layerHeight_le _)) ⟨boundaryIndex h, hb⟩).domain payload)) =
      truncateHash (labels ω (treePos topLayer rootTree h (hlt.le.trans (layerHeight_le _))
        ⟨boundaryIndex h, hb⟩))) : False := by
  set p := treePos topLayer rootTree h (hlt.le.trans (layerHeight_le _)) ⟨boundaryIndex h, hb⟩
  have htarget := target_boundary ω h hh hlt hb p rfl payload hlen'
  have hcase : hashCase ω.virt (tweakableHashInput ω.parameter p.domain payload) = .structural := by
    refine hashCase_layer ω.virt _ ?_ (Position.domain_inRange p) payload hlen hlen'
    cases h with
    | zero => exact Or.inl ⟨_, _, _, rfl⟩
    | succ h => exact Or.inr ⟨_, _, _, _, rfl⟩
  exact structural_miss W hg hω (W.trace _ hmem) hcase (hans ▸ htarget)

/-- **§1.1, unlanded index** (P1A Theorem 5.1, step 1): a fold of the top tree from an unkept leaf reaching the
public root crosses a boundary node with a hit on its surrogate, or matches the canonical fold; on a good path
neither happens. -/
theorem unlanded_false {ω : Sample} (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) {s : World} {F : SignedMessage}
    {log : QueryLog SigningSpec} (W : WinWitness ω s F log) (hg : PathGood s) (L : LeafIndex)
    (hL : ¬ Kept topLayer L) (hLlt : L.val < 2 ^ layerHeight topLayer) (path : ℕ → Digest) (value : Digest)
    (hfold : merkleValue (impl ω) ω.parameter (nodeDom topLayer rootTree) L.val path value (layerHeight topLayer) =
      ω.data.root)
    (hmem : ∀ level < layerHeight topLayer, merkleInput (impl ω) ω.parameter (nodeDom topLayer rootTree) L.val path
      value level ∈ queriedInputs (impl ω) (verifyRun ω F))
    (payload : HashInput) (hplen : payload.length = hashBytes * numChains)
    (hleaf : tweakableHashInput ω.parameter (.leaf topLayer rootTree L) payload ∈
      queriedInputs (impl ω) (verifyRun ω F))
    (hvalue : value = truncateHash (ω.answerFn (tweakableHashInput ω.parameter (.leaf topLayer rootTree L) payload))) :
    False := by
  obtain ⟨hc0, -, hc, -⟩ := Params.code
  set L0 : LeafIndex := ⟨0, Nat.two_pow_pos _⟩ with hL0
  have hka := keyActive_top_zero
  have hkept0 : Kept topLayer L0 := by simp [Kept, hL0]
  have hroot := canonFold_root ω ht hka
  rw [show ω.data.treeRoot topLayer rootTree = ω.data.root by
    rw [← treeIndexAt_top ⟨0, Nat.two_pow_pos _⟩]; exact treeRoot_top ω _] at hroot
  have hpar : L.val / 2 ^ layerHeight topLayer = L0.val / 2 ^ layerHeight topLayer := by
    simp [hL0, Nat.div_eq_of_lt hLlt]
  rcases merkleFold_classification (impl ω) ω.parameter (nodeDom topLayer rootTree) L.val L0.val path
      (canonPath ω topLayer rootTree L0) value (truncateHash (labels ω (.leaf topLayer rootTree L0)))
      (layerHeight topLayer) hpar (hfold.trans hroot.symm) with
    hgood | ⟨level, hlevel, hpl, hbit, hcross⟩ | ⟨level, hlt, hm⟩
  · exact hL (by unfold Kept; rw [hgood.1]; simp [hL0])
  · have hlower : keptHeight topLayer ≤ level := by
      by_contra hnot
      exact hL ((quotient_eq_above (by omega : level + 1 ≤ keptHeight topLayer) hpl).trans hkept0)
    have hbI := SignatureWitness.crossing_boundary L L0 hkept0 level hlower hpl hbit
    have hb : boundaryIndex level < 2 ^ maxLayerHeight := hbI ▸ leafIndex_div_lt L level
    have hcanon : canonPath ω topLayer rootTree L0 level = truncateHash (labels ω (treePos topLayer rootTree level
        (hlevel.le.trans (layerHeight_le _)) ⟨boundaryIndex level, hb⟩)) := by
      simp only [canonPath, hlevel, ↓reduceDIte]
      rw [data_eq_publicData]
      exact congrArg (fun p => truncateHash (labels ω p))
        (treePos_congr (by simp [hL0, boundaryIndex, spineIndex]))
    rw [hcanon] at hcross
    cases level with
    | zero =>
        have hLb : L = ⟨boundaryIndex 0, hb⟩ := Fin.ext (by simpa using hbI)
        subst hLb
        rw [merkleValue_zero, hvalue] at hcross
        exact boundary_false hω W hg 0 hlower hlevel hb payload (by omega) (by rw [hplen, hc0, hc]; omega)
          hleaf hcross
    | succ l =>
        rw [merkleValue_succ] at hcross
        set pl := orderedPayload (L.val.testBit l)
          (merkleValue (impl ω) ω.parameter (nodeDom topLayer rootTree) L.val path value l) (path l)
        have hyp : merkleInput (impl ω) ω.parameter (nodeDom topLayer rootTree) L.val path value l =
            tweakableHashInput ω.parameter (treePos topLayer rootTree (l + 1) (hlevel.le.trans (layerHeight_le _))
              ⟨boundaryIndex (l + 1), hb⟩).domain pl := by
          simp only [merkleInput, nodeDom, hbI]
          rfl
        rw [hyp] at hcross
        have hm := hmem l (by omega)
        rw [hyp] at hm
        exact boundary_false hω W hg (l + 1) hlower hlevel hb pl
          (by rw [orderedPayload_length, hc]; omega) (by rw [orderedPayload_length]; omega) hm hcross
  · exact merkleMatch_false ht hω W hg hka _ _ _ level hlt (hmem level hlt) hm

end H5

end leanSphincs.V2
