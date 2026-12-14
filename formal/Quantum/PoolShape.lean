module

public import Quantum.SlotCoverage
public import Quantum.HardwiredGame

@[expose] public section

/-!
# The shape of the honest pool

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
`Quantum/SlotCoverage.lean` proves that the honest calls (`honestCallsOf`,
`Quantum/SignerCalls.lean`) make the call of every structural slot of the table and of every
trial of the counter search of every reachable key. This file proves the converse: **every query
of the honest calls is the honest input of a structural slot of the table, a trial of the counter
search of a reachable key, or the SHAKE256 derivation of a domain at its read**
(`PoolShape`, `poolShape_of_mem_honestCallsOf`), so that the honest pool of the hardwired game
(`honestPool`, `Quantum/HardwiredGame.lean`) consists of the slot inputs and the trials alone
(`poolInput_of_mem_honestPool`). The proof follows the honest computations with the shape
predicate of `Quantum/HonestQueries.lean` (`Shaped`), evaluating every computation whose value
the next calls use (`Quantum/HonestValues.lean`).

The shape is parametrized by whether trials are allowed (`PoolShapeAt`): every part of the honest
calls outside the counter searches has the shape without trials, which
`Quantum/HonestStructure.lean` uses to order the trials.

The characterization serves the sources of the payload-keyed head cells: the payload of a slot
input or a trial is determined by the value positions of the table, so the head cell of every
pool input spells digests of the table.

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Concrete (leafPayload rootsPayload nodePayload treeIndexAt leafIndexAt childTree
  leafOfNat rootTree)

namespace leanSphincs.Quantum

variable [Params]

namespace SeededHashes

variable (L : SeededHashes)

/-! ## The shape -/

/-- The read of a seed derivation: the chain starts of a one-time key, the secrets of a FORS
tree, the surrogates, the key derivation. -/
def derivationRead : KeygenDomain → ShakeRead
  | .ots _ _ _ => .chains
  | .fors _ _ => .leaves
  | .surrogates => .surrogates
  | .keys => .keys

/-- The parameter of a seed derivation: `T` for the key derivation, `P` for the others. -/
def derivationParameter : KeygenDomain → PublicParameter
  | .keys => keyTag
  | _ => L.parameter

/-- **The shape of a query of the honest calls**: the honest input of a structural slot of the
table, a trial of the counter search of a reachable key (when `allow` holds), or the SHAKE256
derivation of a domain at its parameter, the seed and its read. -/
inductive PoolShapeAt (allow : Prop) : SchemeHashSpec.Domain → Prop
  | slot (domain : HashDomain) (hs : InTable (.hash domain)) :
      PoolShapeAt allow (.inl (slotInput L.parameter L.valueAt (.hash domain)))
  | trial (hallow : allow) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (counter : ℕ)
      (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf)
      (hcounter : counter < L.trialCount lay tree leaf) :
      PoolShapeAt allow (.inl (L.trialInput lay tree leaf counter))
  | derivation (domain : KeygenDomain) :
      PoolShapeAt allow
        (.inr (keygenHashInput (L.derivationParameter domain) domain L.seed, derivationRead domain))

/-- The shape of a query of the honest calls, trials allowed. -/
abbrev PoolShape : SchemeHashSpec.Domain → Prop := L.PoolShapeAt True

/-- **A computation whose queries against the answering all have the pool shape**, trials
allowed when `allow` holds. -/
abbrev PoolShapedAt (allow : Prop) {α : Type} (computation : OracleComp SchemeHashSpec α) : Prop :=
  Shaped L.hashes (L.PoolShapeAt allow) computation

/-- **A computation whose queries against the answering all have the pool shape.** -/
abbrev PoolShaped {α : Type} (computation : OracleComp SchemeHashSpec α) : Prop :=
  L.PoolShapedAt True computation

variable {allow : Prop}

/-- The continuation at the value the computation evaluates to. -/
theorem poolShaped_bind_run {α β : Type} {computation : OracleComp SchemeHashSpec α}
    {continuation : α → OracleComp SchemeHashSpec β} {value : α}
    (hrun : L.run computation = value) (h : L.PoolShapedAt allow computation)
    (h' : L.PoolShapedAt allow (continuation value)) :
    L.PoolShapedAt allow (computation >>= continuation) := by
  refine shaped_bind_of_run h ?_
  rwa [show (simulateQ L.hashes computation).run = value from hrun]

theorem poolShaped_deriveSecrets (read : ShakeRead) (domain : KeygenDomain)
    (hread : read = derivationRead domain)
    (hparameter : L.parameter = L.derivationParameter domain) :
    L.PoolShapedAt allow
      (deriveSecrets read L.parameter domain L.seed : OracleComp SchemeHashSpec _) := by
  subst hread
  rw [hparameter]
  exact shaped_deriveSecrets (.derivation domain)

/-! ## The one-time keys -/

theorem poolShaped_otsSecrets (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.PoolShapedAt allow (Seeded.otsSecrets L.parameter lay tree leaf L.seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.otsSecrets]
  exact shaped_bind (L.poolShaped_deriveSecrets _ _ rfl rfl) fun _ ↦ shaped_pure _

/-- A chain walk from position `0` of a key of the table queries chain slots of the table. -/
theorem poolShaped_chainWalk (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) (chain : ChainIndex) :
    ∀ steps : ℕ,
      L.PoolShapedAt allow (Concrete.chainWalk L.parameter lay tree leaf chain 0 steps
        (L.chainStart lay tree leaf chain) : OracleComp SchemeHashSpec Digest)
  | 0 => shaped_pure _
  | steps + 1 => by
    simp only [Concrete.chainWalk]
    refine L.poolShaped_bind_run (L.run_chainWalk lay tree leaf chain 0 steps _)
      (poolShaped_chainWalk lay htree hkept chain steps) ?_
    refine shaped_dite _ (fun hstep ↦ ?_) fun _ ↦ shaped_pure _
    have h := PoolShapeAt.slot (L := L) (allow := allow)
      (.chain lay tree leaf chain ⟨0 + steps, hstep⟩) ⟨htree, hkept⟩
    simp only [slotInput, payload_chain] at h
    refine shaped_tweakableHash ?_
    simpa only [Nat.zero_add, chainValue] using h

theorem poolShaped_oneTimePublicKey (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    L.PoolShapedAt allow (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.oneTimePublicKey]
  refine L.poolShaped_bind_run (L.run_otsSecrets lay tree leaf)
    (L.poolShaped_otsSecrets lay tree leaf) ?_
  exact shaped_sequenceFin fun chain ↦ L.poolShaped_chainWalk lay htree hkept chain _

/-- A counter search tries at least one counter. -/
theorem trialsFrom_pos (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (attempts counter : ℕ) :
    0 < L.trialsFrom lay tree leaf message (attempts + 1) counter := by
  simp only [trialsFrom]
  split <;> omega

/-- **The counter search of a key of the table at its message queries trials of the key**, when
the counters it tries are below the count of the search from `0`. -/
theorem poolShaped_otsSignFrom (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    ∀ attempts counter : ℕ,
      (∀ k < L.trialsFrom lay tree leaf (L.keyMessage lay tree leaf) attempts counter,
        counter + k < L.trialCount lay tree leaf) →
      L.PoolShaped (Seeded.otsSignFrom L.parameter lay tree leaf L.seed
        (L.keyMessage lay tree leaf) attempts counter : OracleComp SchemeHashSpec _)
  | 0, _, _ => shaped_pure _
  | attempts + 1, counter, hinv => by
    simp only [Seeded.otsSignFrom]
    have hcounter : counter < L.trialCount lay tree leaf := by
      have h := hinv 0 (L.trialsFrom_pos lay tree leaf _ attempts counter)
      rwa [Nat.add_zero] at h
    refine L.poolShaped_bind_run (L.run_encode lay tree leaf _ _) ?_ ?_
    · simp only [Concrete.encode]
      exact shaped_bind (shaped_oracleHash (PoolShapeAt.trial (L := L) trivial lay tree leaf
        counter htree hkept hcounter)) fun _ ↦ shaped_pure _
    simp only [trialsFrom] at hinv
    revert hinv
    cases L.encoding lay tree leaf (L.keyMessage lay tree leaf) (BitVec.ofNat counterBits counter)
      with
    | none =>
      intro hinv
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hinv
      exact poolShaped_otsSignFrom lay htree hkept attempts (counter + 1) fun k hk ↦ by
        have h := hinv (k + 1) (by omega)
        omega
    | some digits =>
      intro _
      refine L.poolShaped_bind_run (L.run_otsSecrets lay tree leaf)
        (L.poolShaped_otsSecrets lay tree leaf) ?_
      exact shaped_bind (shaped_sequenceFin fun chain ↦ L.poolShaped_chainWalk lay htree hkept
        chain _) fun _ ↦ shaped_pure _

theorem poolShaped_otsSign (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    L.PoolShaped (Seeded.otsSign L.parameter lay tree leaf L.seed (L.keyMessage lay tree leaf) :
      OracleComp SchemeHashSpec _) :=
  L.poolShaped_otsSignFrom lay htree hkept encodingAttemptLimit 0 fun k hk ↦ by
    rw [Nat.zero_add]
    exact hk

/-! ## The trees -/

/-- **A node of the kept part of a tree of the kept subtree queries slots of the table.** -/
theorem poolShaped_treeNode (lay : Layer) {tree : TreeIndex} (htree : tree.val < 2 ^ treeBits lay) :
    ∀ level nodeIdx : ℕ, level ≤ keptHeight lay → nodeIdx < 2 ^ (keptHeight lay - level) →
      L.PoolShapedAt allow (Seeded.treeNode L.parameter lay tree L.seed level nodeIdx :
        OracleComp SchemeHashSpec _)
  | 0, nodeIdx, _, hnode => by
    simp only [Seeded.treeNode]
    rw [Nat.sub_zero] at hnode
    have hkept : Kept lay (leafOfNat nodeIdx) := kept_leafOfNat_of_lt lay hnode
    refine L.poolShaped_bind_run (L.run_oneTimePublicKey lay tree _)
      (L.poolShaped_oneTimePublicKey lay htree hkept) ?_
    have h := PoolShapeAt.slot (L := L) (allow := allow)
      (.leaf lay tree (leafOfNat nodeIdx)) ⟨htree, hkept⟩
    simp only [slotInput, payload_leaf] at h
    simp only [Concrete.leafHash]
    exact shaped_tweakableHash h
  | level + 1, nodeIdx, hlevel, hnode => by
    simp only [Seeded.treeNode]
    have hchild : 2 * nodeIdx + 1 < 2 ^ (keptHeight lay - level) := by
      have h2 : 2 ^ (keptHeight lay - level) = 2 * 2 ^ (keptHeight lay - (level + 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      omega
    refine L.poolShaped_bind_run (L.run_treeNode lay tree level _)
      (poolShaped_treeNode lay htree level (2 * nodeIdx) (by omega) (by omega)) ?_
    refine L.poolShaped_bind_run (L.run_treeNode lay tree level _)
      (poolShaped_treeNode lay htree level (2 * nodeIdx + 1) (by omega) hchild) ?_
    have h := PoolShapeAt.slot (L := L) (allow := allow) (.node lay tree (level + 1) nodeIdx)
      ⟨htree, by omega, by have := Completeness.keptHeight_le lay; omega, fun _ ↦ hnode,
        fun h ↦ absurd hlevel (Nat.not_le.mpr h)⟩
    simp only [slotInput, L.payload_node_kept lay tree hlevel hnode] at h
    exact shaped_tweakableHash h

/-- The stored kept part of a tree makes the calls of its node. -/
theorem poolShaped_treeNodes (lay : Layer) {tree : TreeIndex} (htree : tree.val < 2 ^ treeBits lay)
    (level nodeIdx : ℕ) (hlevel : level ≤ keptHeight lay)
    (hnode : nodeIdx < 2 ^ (keptHeight lay - level)) :
    L.PoolShapedAt allow (Seeded.treeNodes L.parameter lay tree L.seed level nodeIdx :
      OracleComp SchemeHashSpec _) := fun t ht ↦ by
  rw [L.queries_treeNodes lay tree level nodeIdx] at ht
  exact L.poolShaped_treeNode lay htree level nodeIdx hlevel hnode t ht

theorem poolShaped_surrogates (lay : Layer) :
    L.PoolShapedAt allow
      (Seeded.surrogates L.parameter L.seed lay : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.surrogates]
  exact shaped_ite _
    (fun _ ↦ shaped_bind (L.poolShaped_deriveSecrets _ _ rfl rfl) fun _ ↦ shaped_pure _)
    fun _ ↦ shaped_pure _

/-- **The spine of the top tree queries its node slots.** -/
theorem poolShaped_spineNode {tree : TreeIndex} (htree : tree.val < 2 ^ treeBits topLayer) :
    ∀ steps : ℕ, keptHeight topLayer + steps ≤ layerHeight topLayer →
      L.PoolShapedAt allow (Seeded.spineNode L.parameter topLayer tree (L.surrogates topLayer)
        (L.treeValue topLayer tree (keptHeight topLayer) 0) steps : OracleComp SchemeHashSpec _)
  | 0, _ => shaped_pure _
  | steps + 1, hsteps => by
    simp only [Seeded.spineNode]
    refine L.poolShaped_bind_run (L.run_spineNode topLayer tree steps)
      (poolShaped_spineNode htree steps (by omega)) ?_
    have hmax := Completeness.layerHeight_top
    have hpayload := L.payload_node_spine topLayer tree (level := keptHeight topLayer + steps)
      (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hpayload
    have h := PoolShapeAt.slot (L := L) (allow := allow)
      (.node topLayer tree (keptHeight topLayer + steps + 1) 0)
      ⟨htree, by omega, by omega, fun h ↦ absurd h (by omega), fun _ ↦ rfl⟩
    simp only [slotInput, hpayload] at h
    exact shaped_tweakableHash h

/-- **The root of a tree of the kept subtree queries slots of the table.** -/
theorem poolShaped_treeRoot (lay : Layer) {tree : TreeIndex} (htree : tree.val < 2 ^ treeBits lay) :
    L.PoolShapedAt allow
      (Seeded.treeRoot L.parameter lay tree L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treeRoot]
  refine L.poolShaped_bind_run (L.run_surrogates lay) (L.poolShaped_surrogates lay) ?_
  refine L.poolShaped_bind_run (L.run_treeNode lay tree _ _)
    (L.poolShaped_treeNode lay htree _ 0 le_rfl (Nat.two_pow_pos _)) ?_
  by_cases htop : lay.val = 0
  · have hl : lay = topLayer := Fin.ext htop
    subst hl
    exact L.poolShaped_spineNode htree _ (by have := Completeness.keptHeight_le topLayer; omega)
  · rw [Completeness.keptHeight_of_ne_top lay htop, Nat.sub_self]
    exact shaped_pure _

/-- **The path of a kept leaf of a tree of the kept subtree queries slots of the table.** -/
theorem poolShaped_treePath (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    L.PoolShapedAt allow (Seeded.treePath L.parameter lay tree L.seed leaf :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treePath]
  refine L.poolShaped_bind_run (L.run_surrogates lay) (L.poolShaped_surrogates lay) ?_
  refine shaped_sequenceFin fun level ↦ shaped_ite _ (fun hlevel ↦ ?_) fun _ ↦ shaped_pure _
  refine L.poolShaped_treeNode lay htree level.val _ hlevel.le ?_
  have h0 : 0 < keptHeight lay - level.val := by omega
  have hdiv : leaf.val / 2 ^ level.val / 2 ^ (keptHeight lay - level.val) = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hlevel.le]
    exact hkept
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 (Completeness.xor_one_div _ _ h0 hdiv)

theorem poolShaped_layerPath (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    L.PoolShapedAt allow
      (Seeded.layerPath L.secretKey lay tree leaf : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.layerPath]
  exact shaped_ite _ (fun _ ↦ shaped_pure _) fun _ ↦ L.poolShaped_treePath lay htree hkept

/-- **The rest of key generation queries slots of the table**, at any `SK.prf` stored. -/
theorem poolShaped_keygenRest (prf : HashOutput) :
    L.PoolShapedAt allow (keygenRest L.parameter L.seed prf) := by
  simp only [keygenRest]
  refine L.poolShaped_bind_run (L.run_surrogates topLayer) (L.poolShaped_surrogates topLayer) ?_
  refine L.poolShaped_bind_run (L.run_treeNodes topLayer rootTree _ _)
    (L.poolShaped_treeNodes topLayer (rootTree_lt_treeBits _) _ 0 le_rfl (Nat.two_pow_pos _)) ?_
  rw [treeValues_fst]
  refine shaped_bind (L.poolShaped_spineNode (rootTree_lt_treeBits _) _
    (by have := Completeness.keptHeight_le topLayer; omega)) fun _ ↦ shaped_pure _

/-- **Every query of key generation but the key derivation has the pool shape**, and the key
derivation is a SHAKE256 derivation. -/
theorem poolShaped_keygenFromSeed :
    L.PoolShapedAt allow (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _) := by
  intro t ht
  rw [queries_keygenFromSeed, List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact .derivation .keys
  · exact L.poolShaped_keygenRest _ t ht

/-! ## The FORS trees -/

theorem poolShaped_forsSecrets (index : Index) (κ : FTree) :
    L.PoolShapedAt allow (Seeded.forsSecrets L.parameter index κ L.seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsSecrets]
  exact shaped_bind (L.poolShaped_deriveSecrets _ _ rfl rfl) fun _ ↦ shaped_pure _

/-- **A node of a FORS tree of a landed index queries slots of the table.** -/
theorem poolShaped_forsNode {index : Index} (hland : Landed index) (κ : FTree) :
    ∀ level node : ℕ, level ≤ forsHeight → node < 2 ^ (forsHeight - level) →
      L.PoolShapedAt allow (Seeded.forsNode L.parameter index κ (L.forsSecret index κ) level node :
        OracleComp SchemeHashSpec _)
  | 0, node, _, hnode => by
    simp only [Seeded.forsNode, Concrete.forsLeafHash]
    have h := PoolShapeAt.slot (L := L) (allow := allow) (.forsLeaf index κ ⟨node % 2 ^ forsHeight,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩) hland
    simp only [slotInput, payload_forsLeaf] at h
    exact shaped_tweakableHash h
  | level + 1, node, hlevel, hnode => by
    simp only [Seeded.forsNode]
    have hchild : 2 * node + 1 < 2 ^ (forsHeight - level) := by
      have h2 : 2 ^ (forsHeight - level) = 2 * 2 ^ (forsHeight - (level + 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      omega
    refine L.poolShaped_bind_run (L.run_forsNode index κ level _)
      (poolShaped_forsNode hland κ level (2 * node) (by omega) (by omega)) ?_
    refine L.poolShaped_bind_run (L.run_forsNode index κ level _)
      (poolShaped_forsNode hland κ level (2 * node + 1) (by omega) hchild) ?_
    refine shaped_dite _ (fun hlt ↦ ?_) fun _ ↦ shaped_pure _
    have hlt' : node < 2 ^ forsHeight :=
      hnode.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have hnode' : (⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : FLeaf) =
        ⟨node, hlt'⟩ := Fin.ext (Nat.mod_eq_of_lt hlt')
    rw [hnode']
    have h := PoolShapeAt.slot (L := L) (allow := allow)
      (.forsNode index κ ⟨level, hlt⟩ ⟨node, hlt'⟩) ⟨hland, hnode⟩
    simp only [slotInput, L.payload_forsNode index κ ⟨level, hlt⟩ (node := ⟨node, hlt'⟩) hnode]
      at h
    exact shaped_tweakableHash h

theorem poolShaped_forsRoot {index : Index} (hland : Landed index) (κ : FTree) :
    L.PoolShapedAt allow
      (Seeded.forsRoot L.parameter index κ L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsRoot]
  refine L.poolShaped_bind_run (L.run_forsSecrets index κ) (L.poolShaped_forsSecrets index κ) ?_
  exact L.poolShaped_forsNode hland κ forsHeight 0 le_rfl (Nat.two_pow_pos _)

theorem poolShaped_forsKey {index : Index} (hland : Landed index) :
    L.PoolShapedAt allow
      (Seeded.forsKey L.parameter index L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsKey]
  refine L.poolShaped_bind_run
    ((L.run_sequenceFin _).trans (funext fun κ ↦ L.run_forsRoot index κ))
    (shaped_sequenceFin fun κ ↦ L.poolShaped_forsRoot hland κ) ?_
  have h := PoolShapeAt.slot (L := L) (allow := allow) (.forsRoots index) hland
  simp only [slotInput, payload_forsRoots] at h
  simp only [Concrete.forsRootsHash]
  exact shaped_tweakableHash h

theorem poolShaped_treeOpen {index : Index} (hland : Landed index) (κ : FTree) (leaf : FLeaf) :
    L.PoolShapedAt allow (Seeded.treeOpen L.parameter index κ leaf L.seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treeOpen]
  refine L.poolShaped_bind_run (L.run_forsSecrets index κ) (L.poolShaped_forsSecrets index κ) ?_
  refine shaped_bind (shaped_sequenceFin fun level ↦ ?_) fun _ ↦ shaped_pure _
  refine L.poolShaped_forsNode hland κ level.val _ level.isLt.le ?_
  have h0 : 0 < forsHeight - level.val := by omega
  have hdiv : leaf.val / 2 ^ level.val / 2 ^ (forsHeight - level.val) = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' level.isLt.le]
    exact Nat.div_eq_of_lt leaf.isLt
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 (Completeness.xor_one_div _ _ h0 hdiv)

theorem poolShaped_forsOpen {index : Index} (hland : Landed index) (leaves : FTree → FLeaf) :
    L.PoolShapedAt allow (Seeded.forsOpen L.parameter index leaves L.seed :
      OracleComp SchemeHashSpec _) :=
  shaped_sequenceFin fun κ ↦ L.poolShaped_treeOpen hland κ (leaves κ)

/-! ## The signer -/

/-- **What a key of the kept subtree signs queries slots of the table.** -/
theorem poolShaped_keyMessage (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    L.PoolShapedAt allow (Seeded.keyMessage L.parameter L.seed lay tree leaf :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.keyMessage]
  refine shaped_dite _ (fun hbelow ↦ ?_) fun hbelow ↦ ?_
  · exact shaped_bind (L.poolShaped_treeRoot _ (childTree_lt_treeBits hbelow htree hkept))
      fun _ ↦ shaped_pure _
  · have hl := eq_bottomLayer_of_not_lt lay hbelow
    subst hl
    exact shaped_bind (L.poolShaped_forsKey (landed_childTree_bottom htree hkept)) fun _ ↦
      shaped_pure _

theorem poolShaped_layerMessage {index : Index} (hland : Landed index) (lay : Layer) :
    L.PoolShapedAt allow
      (Seeded.layerMessage L.secretKey index lay : OracleComp SchemeHashSpec _) :=
  L.poolShaped_keyMessage lay (treeIndexAt_lt_of_landed hland lay)
    (Completeness.kept_leafIndexAt index hland lay)

/-- **A layer's signature at a landed index queries slots of the table and trials of the
layer's key.** -/
theorem poolShaped_signLayer {index : Index} (hland : Landed index) (lay : Layer) :
    L.PoolShaped (Seeded.signLayer L.secretKey index lay : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.signLayer]
  refine L.poolShaped_bind_run (L.run_layerMessage index lay)
    (L.poolShaped_layerMessage hland lay) ?_
  refine shaped_bind (L.poolShaped_otsSign lay (treeIndexAt_lt_of_landed hland lay)
    (Completeness.kept_leafIndexAt index hland lay)) fun opened ↦ ?_
  cases opened with
  | none => exact shaped_pure _
  | some opened =>
    obtain ⟨counter, values⟩ := opened
    exact shaped_bind (L.poolShaped_layerPath lay (treeIndexAt_lt_of_landed hland lay)
      (Completeness.kept_leafIndexAt index hland lay)) fun _ ↦ shaped_pure _

theorem poolShaped_indexCalls {index : Index} (hland : Landed index) :
    L.PoolShaped (indexCalls L.secretKey index) :=
  shaped_bind (shaped_sequenceFin fun κ ↦ L.poolShaped_forsRoot hland κ) fun _ ↦
    shaped_bind (shaped_sequenceFin fun lay ↦ shaped_map _ (L.poolShaped_signLayer hland lay))
      fun _ ↦ shaped_pure _

theorem poolShaped_signerCalls : L.PoolShaped (signerCalls L.secretKey) :=
  shaped_bind (shaped_sequenceFin fun j ↦ L.poolShaped_indexCalls (landed_landedIndex j))
    fun _ ↦ shaped_pure _

/-- **Every query of the honest calls has the pool shape.** -/
theorem poolShape_of_mem_honestCallsOf {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (honestCallsOf L.seed)) : L.PoolShape t := by
  rw [queries_honestCallsOf, List.mem_append] at ht
  rcases ht with ht | ht
  · exact L.poolShaped_keygenFromSeed t ht
  · exact L.poolShaped_signerCalls t ht

/-- **Every input of the honest pool is the honest input of a structural slot of the table or a
trial of the counter search of a reachable key.** -/
theorem poolInput_of_mem_honestPool {input : HashInput} (hin : input ∈ SufCma.honestPool L) :
    (∃ domain : HashDomain, InTable (.hash domain) ∧
        input = slotInput L.parameter L.valueAt (.hash domain)) ∨
      ∃ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (counter : ℕ),
        tree.val < 2 ^ treeBits lay ∧ Kept lay leaf ∧ counter < L.trialCount lay tree leaf ∧
          input = L.trialInput lay tree leaf counter := by
  obtain ⟨t, ht, hkeccak⟩ := List.mem_filterMap.1 hin
  have hshape := L.poolShape_of_mem_honestCallsOf ht
  cases hshape with
  | slot domain hs =>
    exact Or.inl ⟨domain, hs, (Option.some.inj hkeccak).symm⟩
  | trial _ lay tree leaf counter htree hkept hcounter =>
    exact Or.inr ⟨lay, tree, leaf, counter, htree, hkept, hcounter, (Option.some.inj hkeccak).symm⟩
  | derivation domain => exact absurd hkeccak (by simp [SufCma.keccakInputOf])

end SeededHashes

end leanSphincs.Quantum

end
