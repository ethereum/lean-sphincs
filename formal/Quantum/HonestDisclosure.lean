module

public import Quantum.HonestValues
public import Proof.Scheme.Layout
public import Proof.Scheme.DigestView

@[expose] public section

/-!
# Value positions, slot inputs and disclosures of the honest table

Slice S2 of `quantum-security/qrpm-design.md` (§3.1, §3.4), part 3 of 3. The hiding hybrid of
§3.4 programs a cell of the honest table when its input has become computable from public data,
and the event classification of §3.5 names the hidden values a forgery must hit. Both speak of
*positions* of honest values and of which positions a signature discloses. This file fixes that
vocabulary for leanSphincs.

* `ValuePosition`: a position of an honest `n`-byte value: a chain position of a one-time key
  (`chain`, position `0` the chain start), a node of a layer's tree (`tree`, level `0` the
  one-time leaves, index `0` of a level above `keptHeight lay` the spine node, see
  `SeededHashes.spineValue`), a surrogate sibling of the pruned top tree (`surrogate`), a FORS
  secret (`forsSecret`), a FORS tree node (`forsTree`, height `0` the leaf hashes, height
  `forsHeight` the root), a FORS key (`forsKey`). `chainPosition`, `treePosition`,
  `surrogatePosition`, `forsPosition` build positions from natural indices, reduced into range;
  `rootPosition` is the position of `PK.root`.
* `SeededHashes.valueAt L`: the value at a position (`valueAt_rootPosition`: the root).
* `InTable s`: the structural slots of the table, the hash calls key generation makes for the
  kept part of the hypertree (the trees on the paths of the kept indices, `treeBits`, the kept
  leaves, the kept nodes and the spine) and for the landed FORS instances. `slotOutput s` is the
  position a structural slot's value sits at; `PayloadIn K s` says the positions its payload
  reads satisfy `K`; `slotPayloadFrom f s` and `slotInput parameter f s` build its payload and
  input from values `f` at the positions (`slotPayloadFrom_congr`: only the payload positions
  matter).
* `SeededHashes.honestInput L s`: the honest input of a slot: a structural slot's input from the
  table's values; a seed derivation's `P ‖ ADRS ‖ S` (`keyTag` for the key derivation); the
  randomizer hash of a message; the digest call of a randomness and a message (every attempt of
  the walk, landing or not). An encoding slot has one input per counter and gets none.
  `honestCell L s`: its cells, the sponge tail of its padded input (`slotPadding`); `target L s`:
  the first `n` bytes of Keccak-256 of its input. `target_eq_valueAt_slotOutput`: a structural
  slot's target is the value at its output position; `slotOf_honestCell`: the slot parser of
  `Quantum/KeccakSlots.lean` reads the slot off its cells at the table's public key, so
  `honestCell_injective`: distinct slots have distinct cells.
* `Known D`: the positions computable from the disclosed positions `D`: the least set containing
  `D` and the output of every structural slot whose payload it contains (`known_iff`,
  `known_subset`, `known_mono`). `Public D`: the structural slots whose payload is computable:
  the slots the hybrid programs. The seed derivations, the randomizer hashes and the encoding
  cells are never in `Public D` (§3.4: their inputs name the seed, `SK.prf`, or a counter).
* `SeededHashes.layerSelect L index lay`: the counter and the digits the counter search of the
  key of layer `lay` on the path of `index` selects (`layerSignature_eq`). `forsDisclosed`,
  `layerDisclosed`: the positions a FORS opening and a layer's signature disclose (the secrets at
  the selected leaves and their paths; the opened chain positions and the path, the surrogates
  included). `SeededHashes.disclosedBy L message`: the positions the signature of a message
  discloses; `disclosures L messages`: the root and the disclosures of a list of messages.
  `signature_eq_some`: a returned signature is the table's values at the selected positions
  (the signer's stored path at the top layer is the tree's path, `layerPath_of_landed`, since
  the index of a landing is landed, `landed_index_of_landing`); `signature_values_disclosed`:
  every value in it sits at a position in `disclosedBy`.

**Status.** This file states no security bound; it completes the bookkeeping of slice S2.
-/

open OracleComp OracleSpec
open leanSphincs.Concrete (leafOfNat leafPayload nodePayload rootTree rootsPayload treeIndexAt
  leafIndexAt childTree blockIndex digestIndex_truncate)
open leanSphincs.Completeness (keptHeight_le layerHeight_top keptHeight_of_ne_top kept_leafIndexAt
  treeIndexAt_top)
open leanSphincs.Keccak (padFirst shakePadFirst)
open leanSphincs.Quantum.SeededHashes

namespace leanSphincs.Quantum

variable [Params]

/-! ## Value positions -/

/-- **A position of an honest value.** -/
inductive ValuePosition where
  /-- Position `step` of chain `chain` of the one-time key at `leaf` of `tree` of `lay`;
  `step = 0` is the chain start. -/
  | chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
      (step : Fin chainLength)
  /-- The node at `level`, index `node`, of `tree` of `lay`: the one-time leaf of key `node` at
  level `0`, a kept node up to level `keptHeight lay`, the spine node (index `0`) above it. -/
  | tree (lay : Layer) (tree : TreeIndex) (level : Fin (maxLayerHeight + 1)) (node : LeafIndex)
  /-- The surrogate sibling at `level` of the pruned top tree. -/
  | surrogate (level : Fin maxLayerHeight)
  /-- The secret of leaf `leaf` of FORS tree `κ` of instance `index`. -/
  | forsSecret (index : Index) (κ : FTree) (leaf : FLeaf)
  /-- The node at `height`, index `node`, of FORS tree `κ` of instance `index`: the leaf hash at
  height `0`, the root at height `forsHeight`. -/
  | forsTree (index : Index) (κ : FTree) (height : Fin (forsHeight + 1)) (node : FLeaf)
  /-- The FORS key of instance `index`. -/
  | forsKey (index : Index)
deriving DecidableEq

theorem chainLength_pos : 0 < chainLength := by
  unfold chainLength
  exact Nat.two_pow_pos _

/-- Chain position `step`, reduced into range. -/
def chainPosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (step : ℕ) : ValuePosition :=
  .chain lay tree leaf chain ⟨step % chainLength, Nat.mod_lt _ chainLength_pos⟩

/-- Tree position `(level, node)`, reduced into range. -/
def treePosition (lay : Layer) (tree : TreeIndex) (level node : ℕ) : ValuePosition :=
  .tree lay tree ⟨level % (maxLayerHeight + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ (leafOfNat node)

/-- The surrogate at `level`, reduced into range. -/
def surrogatePosition (level : ℕ) : ValuePosition :=
  .surrogate ⟨level % maxLayerHeight, Nat.mod_lt _ maxLayerHeight_pos⟩

/-- FORS position `(height, node)`, reduced into range. -/
def forsPosition (index : Index) (κ : FTree) (height node : ℕ) : ValuePosition :=
  .forsTree index κ ⟨height % (forsHeight + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The position of `PK.root`: the top of the top layer's tree. -/
def rootPosition : ValuePosition := treePosition topLayer rootTree maxLayerHeight 0

namespace SeededHashes

variable (L : SeededHashes)

/-- **The value at a position.** A tree position above `keptHeight lay` holds the spine node at
index `0` and nothing (`0`) elsewhere. -/
def valueAt : ValuePosition → Digest
  | .chain lay tree leaf chain step => L.chainValue lay tree leaf chain step.val
  | .tree lay tree level node =>
    if level.val ≤ keptHeight lay then L.treeValue lay tree level.val node.val
    else if node.val = 0 then L.spineValue lay tree (level.val - keptHeight lay) else 0
  | .surrogate level => L.surrogate level.val
  | .forsSecret index κ leaf => L.forsSecret index κ leaf
  | .forsTree index κ height node => L.forsValue index κ height.val node.val
  | .forsKey index => L.forsKey index

theorem valueAt_chainPosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) {step : ℕ} (hstep : step < chainLength) :
    L.valueAt (chainPosition lay tree leaf chain step) = L.chainValue lay tree leaf chain step := by
  simp only [chainPosition, valueAt, Nat.mod_eq_of_lt hstep]

theorem valueAt_treePosition_kept (lay : Layer) (tree : TreeIndex) {level node : ℕ}
    (hlevel : level ≤ keptHeight lay) (hnode : node < 2 ^ maxLayerHeight) :
    L.valueAt (treePosition lay tree level node) = L.treeValue lay tree level node := by
  have hmax : level < maxLayerHeight + 1 := by
    have := keptHeight_le lay
    have := layerHeight_le lay
    omega
  simp only [treePosition, valueAt, leafOfNat, Nat.mod_eq_of_lt hmax, Nat.mod_eq_of_lt hnode,
    hlevel, ite_true]

theorem valueAt_treePosition_spine (lay : Layer) (tree : TreeIndex) {level : ℕ}
    (hkept : keptHeight lay < level) (hlevel : level ≤ maxLayerHeight) :
    L.valueAt (treePosition lay tree level 0) = L.spineValue lay tree (level - keptHeight lay) := by
  have hmax : level < maxLayerHeight + 1 := by omega
  simp only [treePosition, valueAt, leafOfNat, Nat.mod_eq_of_lt hmax, Nat.zero_mod,
    Nat.not_le.mpr hkept, ite_false, ite_true]

theorem valueAt_surrogatePosition {level : ℕ} (hlevel : level < maxLayerHeight) :
    L.valueAt (surrogatePosition level) = L.surrogate level := by
  simp only [surrogatePosition, valueAt, Nat.mod_eq_of_lt hlevel]

theorem valueAt_forsPosition (index : Index) (κ : FTree) {height node : ℕ}
    (hheight : height ≤ forsHeight) (hnode : node < 2 ^ forsHeight) :
    L.valueAt (forsPosition index κ height node) = L.forsValue index κ height node := by
  have hmax : height < forsHeight + 1 := by omega
  simp only [forsPosition, valueAt, Nat.mod_eq_of_lt hmax, Nat.mod_eq_of_lt hnode]

/-- **The root sits at `rootPosition`.** -/
theorem valueAt_rootPosition : L.valueAt rootPosition = L.root := by
  have hkept := keptHeight_le topLayer
  rw [layerHeight_top] at hkept
  unfold rootPosition root treeRoot
  rw [layerHeight_top]
  rcases Nat.lt_or_ge (keptHeight topLayer) maxLayerHeight with hlt | hge
  · rw [L.valueAt_treePosition_spine topLayer rootTree hlt le_rfl]
  · have heq : keptHeight topLayer = maxLayerHeight := le_antisymm hkept hge
    rw [L.valueAt_treePosition_kept topLayer rootTree heq.ge (Nat.two_pow_pos _),
      Nat.sub_eq_zero_of_le hge, spineValue, heq]

end SeededHashes

/-! ## The structural slots -/

/-- The trees of a layer on the paths of the landed indices: `2^treeBits lay` of them, the
first ones (`subtreeHeight - heightBelow lay - layerHeight lay` bits; `0` at the top layer). -/
def treeBits (lay : Layer) : ℕ := subtreeHeight - heightBelow lay - layerHeight lay

instance (lay : Layer) (leaf : LeafIndex) : Decidable (Kept lay leaf) :=
  inferInstanceAs (Decidable (leaf.val / 2 ^ keptHeight lay = 0))

/-- **The structural slots of the table**: the chain steps and one-time leaves of the kept keys
of the trees on the kept paths, the kept nodes (level `1` to `keptHeight lay`, in the kept
subtree) and the spine nodes (above `keptHeight lay`, index `0`) of those trees, and the FORS
leaves, nodes (in the range of their level) and roots compressions of the landed instances. -/
def InTable : Slot → Prop
  | .hash (.chain lay tree leaf _ _) => tree.val < 2 ^ treeBits lay ∧ Kept lay leaf
  | .hash (.leaf lay tree leaf) => tree.val < 2 ^ treeBits lay ∧ Kept lay leaf
  | .hash (.node lay tree level nodeIdx) =>
    tree.val < 2 ^ treeBits lay ∧ 1 ≤ level ∧ level ≤ layerHeight lay ∧
      (level ≤ keptHeight lay → nodeIdx < 2 ^ (keptHeight lay - level)) ∧
      (keptHeight lay < level → nodeIdx = 0)
  | .hash (.forsLeaf index _ _) => Landed index
  | .hash (.forsNode index _ level node) =>
    Landed index ∧ node.val < 2 ^ (forsHeight - (level.val + 1))
  | .hash (.forsRoots index) => Landed index
  | _ => False

instance instDecidablePredInTable : DecidablePred InTable := fun s ↦ by
  cases s with
  | hash domain => cases domain <;> unfold InTable <;> infer_instance
  | _ => unfold InTable; infer_instance

/-- **The output position of a slot**: the value a structural slot computes (`rootPosition` for
the others). -/
def slotOutput : Slot → ValuePosition
  | .hash (.chain lay tree leaf chain step) => chainPosition lay tree leaf chain (step.val + 1)
  | .hash (.leaf lay tree leaf) => treePosition lay tree 0 leaf.val
  | .hash (.node lay tree level nodeIdx) => treePosition lay tree level nodeIdx
  | .hash (.forsLeaf index κ leaf) => forsPosition index κ 0 leaf.val
  | .hash (.forsNode index κ level node) => forsPosition index κ (level.val + 1) node.val
  | .hash (.forsRoots index) => .forsKey index
  | _ => rootPosition

/-- **The payload positions of a slot satisfy `K`**: the previous chain position, the chain ends,
the two children (the left spine node and the surrogate for a spine node), the FORS secret, the
two FORS children, the FORS roots. Never for the other slots. -/
def PayloadIn (K : ValuePosition → Prop) : Slot → Prop
  | .hash (.chain lay tree leaf chain step) => K (chainPosition lay tree leaf chain step.val)
  | .hash (.leaf lay tree leaf) => ∀ chain, K (chainPosition lay tree leaf chain (chainLength - 1))
  | .hash (.node lay tree level nodeIdx) =>
    if level ≤ keptHeight lay then
      K (treePosition lay tree (level - 1) (2 * nodeIdx)) ∧
        K (treePosition lay tree (level - 1) (2 * nodeIdx + 1))
    else K (treePosition lay tree (level - 1) 0) ∧ K (surrogatePosition (level - 1))
  | .hash (.forsLeaf index κ leaf) => K (.forsSecret index κ leaf)
  | .hash (.forsNode index κ level node) =>
    K (forsPosition index κ level.val (2 * node.val)) ∧
      K (forsPosition index κ level.val (2 * node.val + 1))
  | .hash (.forsRoots index) => ∀ κ, K (forsPosition index κ forsHeight 0)
  | _ => False

theorem PayloadIn.mono {K K' : ValuePosition → Prop} (h : ∀ p, K p → K' p) {s : Slot}
    (hs : PayloadIn K s) : PayloadIn K' s := by
  cases s with
  | hash domain =>
    cases domain with
    | chain => exact h _ hs
    | leaf => exact fun chain ↦ h _ (hs chain)
    | node lay tree level nodeIdx =>
      simp only [PayloadIn] at hs ⊢
      split_ifs at hs ⊢ <;> exact ⟨h _ hs.1, h _ hs.2⟩
    | encoding => exact hs.elim
    | forsLeaf => exact h _ hs
    | forsNode => exact ⟨h _ hs.1, h _ hs.2⟩
    | forsRoots => exact fun κ ↦ h _ (hs κ)
  | keygen => exact hs.elim
  | randomizer => exact hs.elim
  | digest => exact hs.elim

/-- **The payload of a structural slot from values `f` at the positions.** -/
def slotPayloadFrom (f : ValuePosition → Digest) : Slot → HashInput
  | .hash (.chain lay tree leaf chain step) =>
    bytesLE hashBytes (f (chainPosition lay tree leaf chain step.val))
  | .hash (.leaf lay tree leaf) =>
    leafPayload fun chain ↦ f (chainPosition lay tree leaf chain (chainLength - 1))
  | .hash (.node lay tree level nodeIdx) =>
    if level ≤ keptHeight lay then
      nodePayload (f (treePosition lay tree (level - 1) (2 * nodeIdx)))
        (f (treePosition lay tree (level - 1) (2 * nodeIdx + 1)))
    else nodePayload (f (treePosition lay tree (level - 1) 0)) (f (surrogatePosition (level - 1)))
  | .hash (.forsLeaf index κ leaf) => bytesLE hashBytes (f (.forsSecret index κ leaf))
  | .hash (.forsNode index κ level node) =>
    nodePayload (f (forsPosition index κ level.val (2 * node.val)))
      (f (forsPosition index κ level.val (2 * node.val + 1)))
  | .hash (.forsRoots index) => rootsPayload fun κ ↦ f (forsPosition index κ forsHeight 0)
  | _ => []

/-- **The input of a structural slot from values `f`**: its tweakable-hash input at `parameter`
with its payload (the empty input for a slot that is not a hash call). -/
def slotInput (parameter : PublicParameter) (f : ValuePosition → Digest) : Slot → HashInput
  | .hash domain => tweakableHashInput parameter domain (slotPayloadFrom f (.hash domain))
  | _ => []

/-- **The payload depends on `f` only at the payload positions.** -/
theorem slotPayloadFrom_congr {f g : ValuePosition → Digest} {s : Slot}
    (h : PayloadIn (fun p ↦ f p = g p) s) : slotPayloadFrom f s = slotPayloadFrom g s := by
  cases s with
  | hash domain =>
    cases domain with
    | chain => exact congrArg (bytesLE hashBytes) h
    | leaf =>
      simp only [slotPayloadFrom]
      congr 1
      funext chain
      exact h chain
    | node lay tree level nodeIdx =>
      simp only [PayloadIn] at h
      simp only [slotPayloadFrom]
      split_ifs at h ⊢ <;> rw [h.1, h.2]
    | encoding => rfl
    | forsLeaf => exact congrArg (bytesLE hashBytes) h
    | forsNode =>
      simp only [slotPayloadFrom]
      rw [h.1, h.2]
    | forsRoots =>
      simp only [slotPayloadFrom]
      congr 1
      funext κ
      exact h κ
  | keygen => rfl
  | randomizer => rfl
  | digest => rfl

theorem slotInput_congr (parameter : PublicParameter) {f g : ValuePosition → Digest} {s : Slot}
    (h : PayloadIn (fun p ↦ f p = g p) s) : slotInput parameter f s = slotInput parameter g s := by
  cases s with
  | hash domain => simp only [slotInput, slotPayloadFrom_congr h]
  | keygen => rfl
  | randomizer => rfl
  | digest => rfl

/-- The padding byte of a slot's call: SHAKE256's for the seed derivations (the secrets, the
surrogates and the key derivation), Keccak-256's for every other call. -/
def slotPadding : Slot → UInt8
  | .keygen _ => shakePadFirst
  | _ => padFirst

namespace SeededHashes

variable (L : SeededHashes)

/-- The honest payload of a structural slot: from the table's values. -/
def payload (s : Slot) : HashInput := slotPayloadFrom L.valueAt s

/-- **The honest input of a slot**: a structural slot's input from the table's values; a seed
derivation's `P ‖ ADRS ‖ S` (`keyTag ‖ ADRS ‖ S` for the key derivation); the randomizer hash of a
message; the digest call of a randomness and a message. An encoding slot and a hash slot outside
the table have none. -/
def honestInput : Slot → Option HashInput
  | .hash domain =>
    if InTable (.hash domain) then some (slotInput L.parameter L.valueAt (.hash domain)) else none
  | .keygen .keys => some (keygenHashInput keyTag .keys L.seed)
  | .keygen domain => some (keygenHashInput L.parameter domain L.seed)
  | .randomizer message => some (randomizerHashInput L.prf L.parameter message)
  | .digest randomness message => some (messageDigestInput L.parameter L.root message randomness)

/-- **The target of a slot**: the first `n` bytes of Keccak-256 of its honest input (meaningful
for the Keccak-256 slots: every slot but the secrets and the key derivation). -/
def target (s : Slot) : Option Digest :=
  (L.honestInput s).map fun input ↦ truncateHash (L.keccakValue input)

theorem honestInput_of_inTable {s : Slot} (hs : InTable s) :
    L.honestInput s = some (slotInput L.parameter L.valueAt s) := by
  cases s with
  | hash domain => simp only [honestInput, hs, ite_true]
  | keygen domain => exact hs.elim
  | randomizer => exact hs.elim
  | digest => exact hs.elim

theorem target_of_inTable {s : Slot} (hs : InTable s) :
    L.target s = some (truncateHash (L.keccakValue (slotInput L.parameter L.valueAt s))) := by
  rw [target, honestInput_of_inTable L hs, Option.map_some]

/-! ### The target of a structural slot is the value at its output -/

theorem valueAt_chain_succ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) :
    L.chainValue lay tree leaf chain (step.val + 1) =
      L.hash (.chain lay tree leaf chain step)
        (bytesLE hashBytes (L.chainValue lay tree leaf chain step.val)) := by
  have hstep : 0 + step.val < chainLength - 1 := by have := step.isLt; omega
  simp only [chainValue, chainFrom, hstep, dite_true]
  congr 2
  exact Fin.ext (Nat.zero_add _)

theorem chainStep_lt (step : ChainStep) : step.val + 1 < chainLength := by
  have := step.isLt
  omega

theorem leafOfNat_val (leaf : LeafIndex) : leafOfNat leaf.val = leaf :=
  Fin.ext (Nat.mod_eq_of_lt leaf.isLt)

theorem kept_node_lt {lay : Layer} {level nodeIdx : ℕ} (hone : 1 ≤ level)
    (hlevel : level ≤ keptHeight lay) (hnode : nodeIdx < 2 ^ (keptHeight lay - level)) :
    2 * nodeIdx + 1 < 2 ^ maxLayerHeight := by
  have h1 : 2 * nodeIdx + 1 < 2 * 2 ^ (keptHeight lay - level) := by omega
  have h2 : 2 * 2 ^ (keptHeight lay - level) ≤ 2 ^ maxLayerHeight := by
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    have := keptHeight_le lay
    have := layerHeight_le lay
    omega
  omega

theorem valueAt_forsKey (index : Index) : L.valueAt (.forsKey index) = L.forsKey index :=
  rfl

/-! The honest payloads of the structural slots. -/

theorem payload_chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) :
    slotPayloadFrom L.valueAt (.hash (.chain lay tree leaf chain step)) =
      bytesLE hashBytes (L.chainValue lay tree leaf chain step.val) := by
  simp only [slotPayloadFrom]
  rw [L.valueAt_chainPosition lay tree leaf chain (by have := step.isLt; omega)]

theorem payload_leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    slotPayloadFrom L.valueAt (.hash (.leaf lay tree leaf)) =
      leafPayload (L.endpoints lay tree leaf) := by
  simp only [slotPayloadFrom]
  congr 1
  funext chain
  rw [L.valueAt_chainPosition lay tree leaf chain (by have := chainLength_pos; omega)]
  rfl

theorem payload_node_kept (lay : Layer) (tree : TreeIndex) {level nodeIdx : ℕ}
    (hlevel : level + 1 ≤ keptHeight lay) (hnode : nodeIdx < 2 ^ (keptHeight lay - (level + 1))) :
    slotPayloadFrom L.valueAt (.hash (.node lay tree (level + 1) nodeIdx)) =
      nodePayload (L.treeValue lay tree level (2 * nodeIdx))
        (L.treeValue lay tree level (2 * nodeIdx + 1)) := by
  have hchild := kept_node_lt (Nat.le_add_left 1 level) hlevel hnode
  simp only [slotPayloadFrom, ite_eq_left hlevel, Nat.add_sub_cancel]
  rw [L.valueAt_treePosition_kept lay tree (by omega) (by omega),
    L.valueAt_treePosition_kept lay tree (by omega) hchild]

theorem payload_node_spine (lay : Layer) (tree : TreeIndex) {level : ℕ}
    (hkept : keptHeight lay < level + 1) (hlevel : level + 1 ≤ maxLayerHeight) :
    slotPayloadFrom L.valueAt (.hash (.node lay tree (level + 1) 0)) =
      nodePayload (L.spineValue lay tree (level - keptHeight lay)) (L.surrogate level) := by
  simp only [slotPayloadFrom, ite_eq_right (Nat.not_le.mpr hkept), Nat.add_sub_cancel]
  rw [L.valueAt_surrogatePosition (by omega)]
  rcases Nat.lt_or_ge (keptHeight lay) level with hlt | hge
  · rw [L.valueAt_treePosition_spine lay tree hlt (by omega)]
  · have heq : level = keptHeight lay := by omega
    rw [L.valueAt_treePosition_kept lay tree hge (Nat.two_pow_pos _), heq, Nat.sub_self,
      spineValue]

theorem payload_forsLeaf (index : Index) (κ : FTree) (leaf : FLeaf) :
    slotPayloadFrom L.valueAt (.hash (.forsLeaf index κ leaf)) =
      bytesLE hashBytes (L.forsSecret index κ leaf) :=
  rfl

theorem payload_forsNode (index : Index) (κ : FTree) (level : FLevel) {node : FLeaf}
    (hnode : node.val < 2 ^ (forsHeight - (level.val + 1))) :
    slotPayloadFrom L.valueAt (.hash (.forsNode index κ level node)) =
      nodePayload (L.forsValue index κ level.val (2 * node.val))
        (L.forsValue index κ level.val (2 * node.val + 1)) := by
  have hchild : 2 * node.val + 1 < 2 ^ forsHeight :=
    Security.fors_child_lt_capacity level.isLt hnode
  simp only [slotPayloadFrom]
  rw [L.valueAt_forsPosition index κ level.isLt.le (by omega),
    L.valueAt_forsPosition index κ level.isLt.le hchild]

theorem payload_forsRoots (index : Index) :
    slotPayloadFrom L.valueAt (.hash (.forsRoots index)) = rootsPayload (L.forsRoot index) := by
  simp only [slotPayloadFrom]
  congr 1
  funext κ
  rw [L.valueAt_forsPosition index κ le_rfl (Nat.two_pow_pos _)]
  rfl

theorem fin_mod_eq (leaf : FLeaf) :
    (⟨leaf.val % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : FLeaf) = leaf :=
  Fin.ext (Nat.mod_eq_of_lt leaf.isLt)

/-- **A structural slot's target is the value at its output position.** -/
theorem target_eq_valueAt_slotOutput {s : Slot} (hs : InTable s) :
    L.target s = some (L.valueAt (slotOutput s)) := by
  rw [target_of_inTable L hs]
  congr 1
  cases s with
  | hash domain =>
    cases domain with
    | chain lay tree leaf chain step =>
      rw [slotInput, payload_chain, slotOutput,
        L.valueAt_chainPosition lay tree leaf chain (chainStep_lt step), valueAt_chain_succ]
      rfl
    | leaf lay tree leaf =>
      rw [slotInput, payload_leaf, slotOutput,
        L.valueAt_treePosition_kept lay tree (Nat.zero_le _) leaf.isLt, treeValue, leafOfNat_val]
      rfl
    | node lay tree level nodeIdx =>
      obtain ⟨-, hone, hlayer, hkept, hspine⟩ := hs
      obtain ⟨level', rfl⟩ : ∃ level', level = level' + 1 := ⟨level - 1, by omega⟩
      have hmax : level' + 1 ≤ maxLayerHeight := hlayer.trans (layerHeight_le lay)
      by_cases hlevel : level' + 1 ≤ keptHeight lay
      · have hnode := hkept hlevel
        have := keptHeight_le lay
        have := layerHeight_le lay
        rw [slotInput, L.payload_node_kept lay tree hlevel hnode, slotOutput,
          L.valueAt_treePosition_kept lay tree hlevel
            (lt_of_lt_of_le hnode (Nat.pow_le_pow_right (by decide) (by omega))),
          treeValue]
        rfl
      · have hlt := Nat.not_le.mp hlevel
        have hzero := hspine hlt
        subst hzero
        have hlay : lay = topLayer := by
          by_contra hne
          rw [keptHeight_of_ne_top lay fun h ↦ hne (Fin.ext h)] at hlt
          omega
        rw [slotInput, L.payload_node_spine lay tree hlt hmax, slotOutput,
          L.valueAt_treePosition_spine lay tree hlt hmax]
        obtain ⟨steps, hsteps⟩ : ∃ steps, level' + 1 - keptHeight lay = steps + 1 :=
          ⟨level' - keptHeight lay, by omega⟩
        rw [hsteps, spineValue, show level' - keptHeight lay = steps by omega,
          show keptHeight lay + steps + 1 = level' + 1 by omega,
          show keptHeight lay + steps = level' by omega, SeededHashes.surrogate, hlay]
        rfl
    | encoding => exact hs.elim
    | forsLeaf index κ leaf =>
      rw [slotInput, payload_forsLeaf, slotOutput,
        L.valueAt_forsPosition index κ (Nat.zero_le _) leaf.isLt, forsValue, fin_mod_eq]
      rfl
    | forsNode index κ level node =>
      obtain ⟨-, hnode⟩ := hs
      rw [slotInput, L.payload_forsNode index κ level hnode, slotOutput,
        L.valueAt_forsPosition index κ level.isLt node.isLt, forsValue, dite_eq_left level.isLt,
        fin_mod_eq]
      rfl
    | forsRoots index =>
      rw [slotInput, payload_forsRoots, slotOutput, valueAt_forsKey, forsKey]
      rfl
  | keygen => exact hs.elim
  | randomizer => exact hs.elim
  | digest => exact hs.elim

/-! ### The cells of a slot parse to the slot -/

theorem inRange_of_inTable {domain : HashDomain} (hs : InTable (.hash domain)) :
    domain.InRange := by
  cases domain with
  | node lay tree level nodeIdx =>
    obtain ⟨-, -, hlayer, hkept, hspine⟩ := hs
    have hmax := layerHeight_le lay
    have h32 := maxLayerHeight_le_32
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (hlayer.trans hmax) (lt_of_le_of_lt h32 (by decide))
    · by_cases hlevel : level ≤ keptHeight lay
      · have := keptHeight_le lay
        exact lt_of_lt_of_le (hkept hlevel) (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [hspine (Nat.not_le.mp hlevel)]
        exact Nat.two_pow_pos _
  | forsNode index κ level node => exact hs.2
  | _ => trivial

theorem length_leafPayload (endpoints : ChainIndex → Digest) :
    (leafPayload endpoints).length = numChains * hashBytes :=
  digest_vector_length endpoints

theorem length_rootsPayload (roots : FTree → Digest) :
    (rootsPayload roots).length = forsTrees * hashBytes :=
  digest_vector_length roots

theorem length_nodePayload (left right : Digest) :
    (nodePayload left right).length = 2 * hashBytes := by
  simp only [nodePayload, List.length_append, length_bytesLE_digest]
  omega

/-- The payload of a structural slot is `n`, `2 n`, `v n` or `k n` bytes: never 88 or 92, the
lengths that mark a randomizer or a digest call. -/
theorem length_payload_ne {s : Slot} (hs : InTable s) (f : ValuePosition → Digest) :
    (slotPayloadFrom f s).length ≠ 88 ∧ (slotPayloadFrom f s).length ≠ 92 := by
  have h18 := hashBytes_eq
  cases s with
  | hash domain =>
    cases domain with
    | chain => simp only [slotPayloadFrom, length_bytesLE_digest, h18]; constructor <;> omega
    | leaf => simp only [slotPayloadFrom, length_leafPayload, h18]; constructor <;> omega
    | node =>
      simp only [slotPayloadFrom]
      split_ifs <;> simp only [length_nodePayload, h18] <;> constructor <;> omega
    | encoding => exact hs.elim
    | forsLeaf => simp only [slotPayloadFrom, length_bytesLE_digest, h18]; constructor <;> omega
    | forsNode => simp only [slotPayloadFrom, length_nodePayload, h18]; constructor <;> omega
    | forsRoots => simp only [slotPayloadFrom, length_rootsPayload, h18]; constructor <;> omega
  | keygen => exact hs.elim
  | randomizer => exact hs.elim
  | digest => exact hs.elim

theorem publicKey_parameter : L.publicKey.parameter = L.parameter := rfl

theorem publicKey_root : L.publicKey.root = L.root := rfl

end SeededHashes

namespace HonestTable

variable (L : HonestTable)

/-- **The cells of a slot's honest call**: the sponge tail of its padded input. -/
def honestCell (s : Slot) : Option (List RateBits) :=
  (L.honestInput s).map fun input ↦ L.cell (slotPadding s) input

/-- **The slot parser reads a slot off its honest cells**, at the table's public key. -/
theorem slotOf_honestCell {s : Slot} {tail : List RateBits} (h : L.honestCell s = some tail) :
    slotOf L.publicKey tail = some s := by
  cases s with
  | hash domain =>
    have hs : InTable (.hash domain) := by
      by_contra hnot
      simp only [honestCell, honestInput, hnot, ite_false, Option.map_none] at h
      exact Option.some_ne_none tail h.symm
    rw [honestCell, honestInput_of_inTable L.toSeededHashes hs, Option.map_some,
      Option.some.injEq] at h
    subst h
    simp only [slotPadding, slotInput, cell]
    rw [← publicKey_parameter]
    exact slotOf_tweakableHashInput L.view L.publicKey domain (inRange_of_inTable hs) _
      (length_payload_ne hs _).1 (length_payload_ne hs _).2
  | keygen domain =>
    cases domain with
    | ots lay tree leaf =>
      simp only [honestCell, honestInput, slotPadding, Option.map_some, Option.some.injEq] at h
      subst h
      exact slotOf_keygenHashInput L.view L.publicKey shakePadFirst_ne_zero _ (by simp) _
    | fors index κ =>
      simp only [honestCell, honestInput, slotPadding, Option.map_some, Option.some.injEq] at h
      subst h
      exact slotOf_keygenHashInput L.view L.publicKey shakePadFirst_ne_zero _ (by simp) _
    | surrogates =>
      simp only [honestCell, honestInput, slotPadding, Option.map_some, Option.some.injEq] at h
      subst h
      exact slotOf_keygenHashInput L.view L.publicKey shakePadFirst_ne_zero _ (by simp) _
    | keys =>
      simp only [honestCell, honestInput, slotPadding, Option.map_some, Option.some.injEq] at h
      subst h
      exact slotOf_keygenHashInput_keys L.view L.publicKey shakePadFirst_ne_zero _
  | randomizer message =>
    simp only [honestCell, honestInput, slotPadding, Option.map_some, Option.some.injEq] at h
    subst h
    exact slotOf_randomizerHashInput L.view L.publicKey L.prf message
  | digest randomness message =>
    simp only [honestCell, honestInput, slotPadding, Option.map_some, Option.some.injEq] at h
    subst h
    exact slotOf_messageDigestInput L.view L.publicKey message randomness

/-- **Distinct slots have distinct cells.** -/
theorem honestCell_injective {s s' : Slot} {tail : List RateBits} (h : L.honestCell s = some tail)
    (h' : L.honestCell s' = some tail) : s = s' := by
  have := (L.slotOf_honestCell h).symm.trans (L.slotOf_honestCell h')
  exact Option.some.inj this

end HonestTable

/-! ## Computable positions and public slots -/

/-- **The positions computable from the disclosed positions `D`**: the least set containing `D`
and the output of every structural slot whose payload it contains, one constructor per slot kind
(`known_iff`, `known_subset`). -/
inductive Known (D : Set ValuePosition) : ValuePosition → Prop
  /-- A disclosed position. -/
  | disclosed (p : ValuePosition) : p ∈ D → Known D p
  /-- A chain step's output, from the previous position. -/
  | chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
      (step : ChainStep) : InTable (.hash (.chain lay tree leaf chain step)) →
        Known D (chainPosition lay tree leaf chain step.val) →
          Known D (chainPosition lay tree leaf chain (step.val + 1))
  /-- A one-time leaf, from the chain ends. -/
  | leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
      InTable (.hash (.leaf lay tree leaf)) →
        (∀ chain, Known D (chainPosition lay tree leaf chain (chainLength - 1))) →
        Known D (treePosition lay tree 0 leaf.val)
  /-- A kept node, from its two children. -/
  | nodeKept (lay : Layer) (tree : TreeIndex) (level nodeIdx : ℕ) :
      InTable (.hash (.node lay tree level nodeIdx)) → level ≤ keptHeight lay →
        Known D (treePosition lay tree (level - 1) (2 * nodeIdx)) →
          Known D (treePosition lay tree (level - 1) (2 * nodeIdx + 1)) →
            Known D (treePosition lay tree level nodeIdx)
  /-- A spine node, from the node below and the surrogate. -/
  | nodeSpine (lay : Layer) (tree : TreeIndex) (level nodeIdx : ℕ) :
      InTable (.hash (.node lay tree level nodeIdx)) → keptHeight lay < level →
        Known D (treePosition lay tree (level - 1) 0) → Known D (surrogatePosition (level - 1)) →
          Known D (treePosition lay tree level nodeIdx)
  /-- A FORS leaf, from its secret. -/
  | forsLeaf (index : Index) (κ : FTree) (leaf : FLeaf) :
      InTable (.hash (.forsLeaf index κ leaf)) → Known D (.forsSecret index κ leaf) →
        Known D (forsPosition index κ 0 leaf.val)
  /-- A FORS node, from its two children. -/
  | forsNode (index : Index) (κ : FTree) (level : FLevel) (node : FLeaf) :
      InTable (.hash (.forsNode index κ level node)) →
        Known D (forsPosition index κ level.val (2 * node.val)) →
          Known D (forsPosition index κ level.val (2 * node.val + 1)) →
            Known D (forsPosition index κ (level.val + 1) node.val)
  /-- A FORS key, from the roots. -/
  | forsRoots (index : Index) : InTable (.hash (.forsRoots index)) →
      (∀ κ, Known D (forsPosition index κ forsHeight 0)) → Known D (.forsKey index)

/-- **The fixed point**: a position is computable when it is disclosed or the output of a
structural slot whose payload is computable. -/
theorem known_iff {D : Set ValuePosition} {p : ValuePosition} :
    Known D p ↔ p ∈ D ∨ ∃ s, InTable s ∧ slotOutput s = p ∧ PayloadIn (Known D) s := by
  constructor
  · intro h
    cases h with
    | disclosed p hp => exact Or.inl hp
    | chain lay tree leaf chain step hs h => exact Or.inr ⟨_, hs, rfl, h⟩
    | leaf lay tree leaf hs h => exact Or.inr ⟨_, hs, rfl, h⟩
    | nodeKept lay tree level nodeIdx hs hlevel h1 h2 =>
      refine Or.inr ⟨.hash (.node lay tree level nodeIdx), hs, rfl, ?_⟩
      simp only [PayloadIn, ite_eq_left hlevel]
      exact ⟨h1, h2⟩
    | nodeSpine lay tree level nodeIdx hs hlevel h1 h2 =>
      refine Or.inr ⟨.hash (.node lay tree level nodeIdx), hs, rfl, ?_⟩
      simp only [PayloadIn, ite_eq_right (Nat.not_le.mpr hlevel)]
      exact ⟨h1, h2⟩
    | forsLeaf index κ leaf hs h => exact Or.inr ⟨_, hs, rfl, h⟩
    | forsNode index κ level node hs h1 h2 => exact Or.inr ⟨_, hs, rfl, h1, h2⟩
    | forsRoots index hs h => exact Or.inr ⟨_, hs, rfl, h⟩
  · rintro (h | ⟨s, hs, rfl, hpayload⟩)
    · exact .disclosed p h
    · cases s with
      | hash domain =>
        cases domain with
        | chain lay tree leaf chain step => exact .chain lay tree leaf chain step hs hpayload
        | leaf lay tree leaf => exact .leaf lay tree leaf hs hpayload
        | node lay tree level nodeIdx =>
          simp only [PayloadIn] at hpayload
          by_cases hlevel : level ≤ keptHeight lay
          · rw [ite_eq_left hlevel] at hpayload
            exact .nodeKept lay tree level nodeIdx hs hlevel hpayload.1 hpayload.2
          · rw [ite_eq_right hlevel] at hpayload
            exact .nodeSpine lay tree level nodeIdx hs (Nat.not_le.mp hlevel) hpayload.1
              hpayload.2
        | encoding => exact hs.elim
        | forsLeaf index κ leaf => exact .forsLeaf index κ leaf hs hpayload
        | forsNode index κ level node => exact .forsNode index κ level node hs hpayload.1 hpayload.2
        | forsRoots index => exact .forsRoots index hs hpayload
      | keygen => exact hs.elim
      | randomizer => exact hs.elim
      | digest => exact hs.elim

/-- **Least**: every set containing `D` and closed under the outputs of structural slots whose
payload it contains contains the computable positions. -/
theorem known_subset {D K : Set ValuePosition} (hD : D ⊆ K)
    (hK : ∀ s, InTable s → PayloadIn (· ∈ K) s → slotOutput s ∈ K) {p : ValuePosition}
    (h : Known D p) : p ∈ K := by
  induction h with
  | disclosed p hp => exact hD hp
  | chain lay tree leaf chain step hs _ ih => exact hK _ hs ih
  | leaf lay tree leaf hs _ ih => exact hK _ hs ih
  | nodeKept lay tree level nodeIdx hs hlevel _ _ ih1 ih2 =>
    refine hK (.hash (.node lay tree level nodeIdx)) hs ?_
    simp only [PayloadIn, ite_eq_left hlevel]
    exact ⟨ih1, ih2⟩
  | nodeSpine lay tree level nodeIdx hs hlevel _ _ ih1 ih2 =>
    refine hK (.hash (.node lay tree level nodeIdx)) hs ?_
    simp only [PayloadIn, ite_eq_right (Nat.not_le.mpr hlevel)]
    exact ⟨ih1, ih2⟩
  | forsLeaf index κ leaf hs _ ih => exact hK _ hs ih
  | forsNode index κ level node hs _ _ ih1 ih2 => exact hK _ hs ⟨ih1, ih2⟩
  | forsRoots index hs _ ih => exact hK _ hs ih

theorem known_mono {D D' : Set ValuePosition} (h : D ⊆ D') {p : ValuePosition}
    (hp : Known D p) : Known D' p :=
  known_subset (K := {p | Known D' p}) (fun _ hq ↦ .disclosed _ (h hq))
    (fun s hs hpayload ↦ known_iff.2 (Or.inr ⟨s, hs, rfl, hpayload⟩)) hp

/-- **The public slots**: the structural slots whose payload is computable from the disclosed
positions `D`. The hybrid of §3.4 programs exactly these. -/
def Public (D : Set ValuePosition) : Set Slot :=
  {s | InTable s ∧ PayloadIn (Known D) s}

theorem public_mono {D D' : Set ValuePosition} (h : D ⊆ D') : Public D ⊆ Public D' :=
  fun _ hs ↦ ⟨hs.1, hs.2.mono fun _ ↦ known_mono h⟩

theorem inTable_of_mem_public {D : Set ValuePosition} {s : Slot} (hs : s ∈ Public D) : InTable s :=
  hs.1

/-- A seed derivation, a randomizer hash, a digest call or an encoding cell is never public. -/
theorem not_mem_public {D : Set ValuePosition} {s : Slot} (hs : ¬ InTable s) : s ∉ Public D :=
  fun h ↦ hs h.1

/-! ## Disclosures -/

/-- The positions a FORS opening of an instance at the leaves `leaves` discloses: the secrets at
the leaves and the siblings on their paths. -/
def forsDisclosed (index : Index) (leaves : FTree → FLeaf) : Set ValuePosition :=
  {p | ∃ κ, p = .forsSecret index κ (leaves κ) ∨
    ∃ z : Fin forsHeight, p = forsPosition index κ z.val (Nat.xor ((leaves κ).val / 2 ^ z.val) 1)}

/-- The positions the signature of a layer by the key at `leaf` of `tree` with the digits
`digits` discloses: the opened chain positions and the path (the kept siblings below
`keptHeight lay`, the surrogates from it on). -/
def layerDisclosed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (digits : Encoding) :
    Set ValuePosition :=
  {p | (∃ chain, p = chainPosition lay tree leaf chain (digits chain).val) ∨
    ∃ z : Fin (layerHeight lay),
      p = if z.val < keptHeight lay then
          treePosition lay tree z.val (Nat.xor (leaf.val / 2 ^ z.val) 1)
        else surrogatePosition z.val}

namespace SeededHashes

variable (L : SeededHashes)

/-- The counter search, returning the digits rather than the chain values
(`counterSearch_eq_counterSelect`). -/
def counterSelect (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    ℕ → ℕ → Option (Counter × Encoding)
  | 0, _ => none
  | attempts + 1, counter =>
    match L.encoding lay tree leaf message (BitVec.ofNat counterBits counter) with
    | some digits => some (BitVec.ofNat counterBits counter, digits)
    | none => counterSelect lay tree leaf message attempts (counter + 1)

theorem counterSearch_eq_counterSelect (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) : ∀ attempts counter : ℕ,
      L.counterSearch lay tree leaf message attempts counter =
        (L.counterSelect lay tree leaf message attempts counter).map fun selected ↦
          (selected.1, fun chain ↦ L.chainValue lay tree leaf chain (selected.2 chain).val)
  | 0, _ => rfl
  | attempts + 1, counter => by
    simp only [counterSearch, counterSelect]
    cases L.encoding lay tree leaf message (BitVec.ofNat counterBits counter) with
    | none => exact counterSearch_eq_counterSelect lay tree leaf message attempts (counter + 1)
    | some digits => rfl

/-- The counter and the digits the one-time signature of a message selects. -/
def otsSelect (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    Option (Counter × Encoding) :=
  L.counterSelect lay tree leaf message encodingAttemptLimit 0

theorem otsSignature_eq (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    L.otsSignature lay tree leaf message =
      (L.otsSelect lay tree leaf message).map fun selected ↦
        (selected.1, fun chain ↦ L.chainValue lay tree leaf chain (selected.2 chain).val) :=
  L.counterSearch_eq_counterSelect lay tree leaf message encodingAttemptLimit 0

/-- **The selection of the key of a layer on the path of an index**: the counter and the digits
of its signature of the layer's message. -/
def layerSelect (index : Index) (lay : Layer) : Option (Counter × Encoding) :=
  L.otsSelect lay (treeIndexAt index lay) (leafIndexAt index lay) (L.layerMessage index lay)

/-- A layer's signature is its selection, with the chain values at the digits and the path the
signer attaches. -/
theorem layerSignature_eq (index : Index) (lay : Layer) :
    L.layerSignature index lay = (L.layerSelect index lay).map fun selected ↦
      ⟨selected.1,
        fun chain ↦ L.chainValue lay (treeIndexAt index lay) (leafIndexAt index lay) chain
          (selected.2 chain).val,
        L.layerPath lay (treeIndexAt index lay) (leafIndexAt index lay)⟩ := by
  rw [layerSignature, otsSignature_eq, Option.map_map]
  rfl

/-- At a landed index, the path the signer attaches at a layer is the tree's path: the top
layer's leaf is in the kept part. -/
theorem layerPath_of_landed {index : Index} (hland : Landed index) (lay : Layer) :
    L.layerPath lay (treeIndexAt index lay) (leafIndexAt index lay) =
      L.treePath lay (treeIndexAt index lay) (leafIndexAt index lay) := by
  apply L.layerPath_eq_treePath
  · intro htop
    have hlay : lay = topLayer := Fin.ext htop
    subst hlay
    exact treeIndexAt_top index
  · intro _
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp (kept_leafIndexAt index hland lay)

/-- The index of a landing is landed: the walk stops at an attempt whose index is in the kept
subtree. -/
theorem landed_of_walkSearch (message : Message) :
    ∀ (attempts : ℕ) (randomness : Randomness) {landedAt : Randomness} {landedIndex : Index},
      L.walkSearch message attempts randomness = some (landedAt, landedIndex) →
        Landed (blockIndex (L.digestOutput message landedAt)) ∧
          landedIndex = L.index message landedAt
  | 0, _, _, _, h => by
    unfold walkSearch at h
    exact (Option.some_ne_none _ h.symm).elim
  | attempts + 1, randomness, landedAt, landedIndex, h => by
    unfold walkSearch at h
    cases hattempt : L.attemptIndex message randomness with
    | none =>
      rw [hattempt] at h
      exact landed_of_walkSearch message attempts (randomness + 1) h
    | some attempted =>
      rw [hattempt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold attemptIndex at hattempt
      split_ifs at hattempt with hlanded
      rw [Option.some.injEq] at hattempt
      subst hattempt
      refine ⟨hlanded, ?_⟩
      rw [SeededHashes.index, SeededHashes.messageDigest, digestIndex_truncate]

/-- The index the digest selects at a landing's randomness is landed. -/
theorem landed_index_of_landing {message : Message} {randomness : Randomness}
    {landedIndex : Index} (hland : L.landing message = some (randomness, landedIndex)) :
    Landed (L.index message randomness) := by
  obtain ⟨hlanded, heq⟩ := L.landed_of_walkSearch message _ _ hland
  rw [SeededHashes.index, SeededHashes.messageDigest, digestIndex_truncate]
  exact hlanded

/-- **The positions the signature of a message discloses**: when the walk lands and every
counter search succeeds, the FORS opening's positions at the digest's leaves and each layer's
opened chain positions and path; nothing otherwise. -/
def disclosedBy (message : Message) : Set ValuePosition :=
  match L.landing message with
  | none => ∅
  | some (randomness, _) =>
    if hlayers : ∀ lay, (L.layerSelect (L.index message randomness) lay).isSome then
      forsDisclosed (L.index message randomness) (L.leaves message randomness) ∪
        ⋃ lay, layerDisclosed lay (treeIndexAt (L.index message randomness) lay)
          (leafIndexAt (L.index message randomness) lay)
          ((L.layerSelect (L.index message randomness) lay).get (hlayers lay)).2
    else ∅

/-- The positions disclosed after signing `messages`: the root and each message's
disclosures. -/
def disclosures (messages : List Message) : Set ValuePosition :=
  {rootPosition} ∪ ⋃ message ∈ messages, L.disclosedBy message

theorem disclosures_mono {messages messages' : List Message} (h : messages ⊆ messages') :
    L.disclosures messages ⊆ L.disclosures messages' := by
  rintro p (hp | hp)
  · exact Or.inl hp
  · obtain ⟨message, hmessage, hp⟩ := Set.mem_iUnion₂.mp hp
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨message, h hmessage, hp⟩)

theorem rootPosition_mem_disclosures (messages : List Message) :
    rootPosition ∈ L.disclosures messages :=
  Or.inl rfl

theorem disclosedBy_subset_disclosures {message : Message} {messages : List Message}
    (h : message ∈ messages) : L.disclosedBy message ⊆ L.disclosures messages :=
  fun _ hp ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨message, h, hp⟩)

/-! ### A returned signature -/

/-- **A returned signature is the table's values at the selected positions**: the walk lands at
its randomness, its FORS opening is the table's at the digest's leaves, and each layer's part is
the selected counter, the chain values at the selected digits and the path. -/
theorem signature_eq_some {message : Message} {sig : Signature}
    (h : L.signature message = some sig) :
    ∃ randomness landedIndex, L.landing message = some (randomness, landedIndex) ∧
      sig.randomness = randomness ∧
      sig.fors = L.forsOpening (L.index message randomness) (L.leaves message randomness) ∧
      ∀ lay, ∃ counter digits,
        L.layerSelect (L.index message randomness) lay = some (counter, digits) ∧
        sig.layers lay = ⟨counter,
          fun chain ↦ L.chainValue lay (treeIndexAt (L.index message randomness) lay)
            (leafIndexAt (L.index message randomness) lay) chain (digits chain).val,
          L.treePath lay (treeIndexAt (L.index message randomness) lay)
            (leafIndexAt (L.index message randomness) lay)⟩ := by
  unfold signature at h
  cases hland : L.landing message with
  | none => simp only [hland] at h; exact (Option.some_ne_none sig h.symm).elim
  | some landed =>
    obtain ⟨randomness, landedIndex⟩ := landed
    simp only [hland] at h
    by_cases hlayers : ∀ lay, (L.layerSignature (L.index message randomness) lay).isSome
    · rw [dite_eq_left hlayers, Option.some.injEq] at h
      subst h
      refine ⟨randomness, landedIndex, rfl, rfl, rfl, fun lay ↦ ?_⟩
      have hlay := hlayers lay
      rw [layerSignature_eq, Option.isSome_map] at hlay
      obtain ⟨selected, hselected⟩ := Option.isSome_iff_exists.mp hlay
      refine ⟨selected.1, selected.2, hselected, ?_⟩
      show (L.layerSignature (L.index message randomness) lay).get _ = _
      simp only [layerSignature_eq, hselected, Option.map_some, Option.get_some,
        L.layerPath_of_landed (L.landed_index_of_landing hland) lay]
    · rw [dite_eq_right hlayers] at h
      exact (Option.some_ne_none sig h.symm).elim

/-- A signature is returned exactly when the walk lands and every counter search succeeds. -/
theorem signature_isSome_iff (message : Message) :
    (L.signature message).isSome ↔ ∃ randomness landedIndex,
      L.landing message = some (randomness, landedIndex) ∧
        ∀ lay, (L.layerSelect (L.index message randomness) lay).isSome := by
  constructor
  · intro h
    obtain ⟨sig, hsig⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨randomness, landedIndex, hland, -, -, hlayers⟩ := L.signature_eq_some hsig
    refine ⟨randomness, landedIndex, hland, fun lay ↦ ?_⟩
    obtain ⟨counter, digits, hselect, -⟩ := hlayers lay
    rw [hselect]
    rfl
  · rintro ⟨randomness, landedIndex, hland, hlayers⟩
    have hsome : ∀ lay, (L.layerSignature (L.index message randomness) lay).isSome := by
      intro lay
      rw [layerSignature_eq, Option.isSome_map]
      exact hlayers lay
    unfold signature
    simp only [hland]
    rw [dite_eq_left hsome]
    rfl

/-- The positions a landed, fully signed message discloses, spelled out. -/
theorem disclosedBy_eq {message : Message} {randomness : Randomness} {landedIndex : Index}
    (hland : L.landing message = some (randomness, landedIndex))
    (hlayers : ∀ lay, (L.layerSelect (L.index message randomness) lay).isSome) :
    L.disclosedBy message =
      forsDisclosed (L.index message randomness) (L.leaves message randomness) ∪
        ⋃ lay, layerDisclosed lay (treeIndexAt (L.index message randomness) lay)
          (leafIndexAt (L.index message randomness) lay)
          ((L.layerSelect (L.index message randomness) lay).get (hlayers lay)).2 := by
  unfold disclosedBy
  simp only [hland]
  rw [dite_eq_left hlayers]

theorem forsSecret_mem_disclosedBy {message : Message} {randomness : Randomness}
    {landedIndex : Index} (hland : L.landing message = some (randomness, landedIndex))
    (hlayers : ∀ lay, (L.layerSelect (L.index message randomness) lay).isSome) (κ : FTree) :
    ValuePosition.forsSecret (L.index message randomness) κ (L.leaves message randomness κ) ∈
      L.disclosedBy message := by
  rw [L.disclosedBy_eq hland hlayers]
  exact Or.inl ⟨κ, Or.inl rfl⟩

/-- The positions of a FORS opening's path nodes are disclosed. -/
theorem forsPath_mem_disclosedBy {message : Message} {randomness : Randomness}
    {landedIndex : Index} (hland : L.landing message = some (randomness, landedIndex))
    (hlayers : ∀ lay, (L.layerSelect (L.index message randomness) lay).isSome) (κ : FTree)
    (z : Fin forsHeight) :
    forsPosition (L.index message randomness) κ z.val
        (Nat.xor ((L.leaves message randomness κ).val / 2 ^ z.val) 1) ∈
      L.disclosedBy message := by
  rw [L.disclosedBy_eq hland hlayers]
  exact Or.inl ⟨κ, Or.inr ⟨z, rfl⟩⟩

/-- The opened chain positions of a layer are disclosed. -/
theorem chainPosition_mem_disclosedBy {message : Message} {randomness : Randomness}
    {landedIndex : Index} (hland : L.landing message = some (randomness, landedIndex))
    (hlayers : ∀ lay, (L.layerSelect (L.index message randomness) lay).isSome) (lay : Layer)
    {counter : Counter} {digits : Encoding}
    (hselect : L.layerSelect (L.index message randomness) lay = some (counter, digits))
    (chain : ChainIndex) :
    chainPosition lay (treeIndexAt (L.index message randomness) lay)
        (leafIndexAt (L.index message randomness) lay) chain (digits chain).val ∈
      L.disclosedBy message := by
  rw [L.disclosedBy_eq hland hlayers]
  refine Or.inr (Set.mem_iUnion.mpr ⟨lay, Or.inl ⟨chain, ?_⟩⟩)
  simp only [hselect, Option.get_some]

/-- The path positions of a layer are disclosed. -/
theorem pathPosition_mem_disclosedBy {message : Message} {randomness : Randomness}
    {landedIndex : Index} (hland : L.landing message = some (randomness, landedIndex))
    (hlayers : ∀ lay, (L.layerSelect (L.index message randomness) lay).isSome) (lay : Layer)
    (z : Fin (layerHeight lay)) :
    (if z.val < keptHeight lay then
        treePosition lay (treeIndexAt (L.index message randomness) lay) z.val
          (Nat.xor ((leafIndexAt (L.index message randomness) lay).val / 2 ^ z.val) 1)
      else surrogatePosition z.val) ∈ L.disclosedBy message := by
  rw [L.disclosedBy_eq hland hlayers]
  exact Or.inr (Set.mem_iUnion.mpr ⟨lay, Or.inr ⟨z, rfl⟩⟩)

/-- A FORS path node is the value at its position. -/
theorem treeOpening_path_eq_valueAt (index : Index) (κ : FTree) (leaf : FLeaf)
    (z : Fin forsHeight) :
    (L.treeOpening index κ leaf).path z =
      L.valueAt (forsPosition index κ z.val (Nat.xor (leaf.val / 2 ^ z.val) 1)) := by
  rw [L.valueAt_forsPosition index κ z.isLt.le]
  · rfl
  · exact lt_of_lt_of_le (xor_one_lt (div_pow_lt leaf.isLt) (by have := z.isLt; omega))
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

/-- A hypertree path node is the value at its position. -/
theorem treePath_eq_valueAt (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (z : Fin (layerHeight lay)) :
    L.treePath lay tree leaf z =
      L.valueAt (if z.val < keptHeight lay then
        treePosition lay tree z.val (Nat.xor (leaf.val / 2 ^ z.val) 1)
      else surrogatePosition z.val) := by
  have hz : z.val < maxLayerHeight := lt_of_lt_of_le z.isLt (layerHeight_le lay)
  unfold treePath
  by_cases hkept : z.val < keptHeight lay
  · rw [ite_eq_left hkept, ite_eq_left hkept, L.valueAt_treePosition_kept lay tree hkept.le]
    exact lt_of_lt_of_le (xor_one_lt (div_pow_lt leaf.isLt) (by omega))
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  · have hlay : lay = topLayer := by
      by_contra hne
      rw [keptHeight_of_ne_top lay fun h ↦ hne (Fin.ext h)] at hkept
      exact hkept z.isLt
    rw [ite_eq_right hkept, ite_eq_right hkept, L.valueAt_surrogatePosition hz,
      SeededHashes.surrogate]
    exact congrArg (fun l ↦ L.surrogates l z.val) hlay

/-- **Every value in a returned signature sits at a disclosed position**: each FORS secret and
path node, each opened chain value and each path node of each layer is `valueAt` of a position in
`disclosedBy`. -/
theorem signature_values_disclosed {message : Message} {sig : Signature}
    (hsig : L.signature message = some sig) :
    (∀ κ, ∃ p ∈ L.disclosedBy message, (sig.fors κ).secret = L.valueAt p) ∧
    (∀ κ (z : Fin forsHeight), ∃ p ∈ L.disclosedBy message, (sig.fors κ).path z = L.valueAt p) ∧
    (∀ lay chain, ∃ p ∈ L.disclosedBy message,
      (sig.layers lay).chainValues chain = L.valueAt p) ∧
    (∀ lay (z : Fin (layerHeight lay)), ∃ p ∈ L.disclosedBy message,
      (sig.layers lay).path z = L.valueAt p) := by
  obtain ⟨randomness, landedIndex, hland, -, hfors, hlayers⟩ := L.signature_eq_some hsig
  have hselect : ∀ lay, (L.layerSelect (L.index message randomness) lay).isSome := by
    intro lay
    obtain ⟨counter, digits, hsel, -⟩ := hlayers lay
    rw [hsel]
    rfl
  refine ⟨fun κ ↦ ?_, fun κ z ↦ ?_, fun lay chain ↦ ?_, fun lay z ↦ ?_⟩
  · exact ⟨_, L.forsSecret_mem_disclosedBy hland hselect κ, by rw [hfors]; rfl⟩
  · exact ⟨_, L.forsPath_mem_disclosedBy hland hselect κ z,
      by rw [hfors]; exact L.treeOpening_path_eq_valueAt _ κ _ z⟩
  · obtain ⟨counter, digits, hsel, hlayer⟩ := hlayers lay
    refine ⟨_, L.chainPosition_mem_disclosedBy hland hselect lay hsel chain, ?_⟩
    rw [hlayer, L.valueAt_chainPosition _ _ _ _ (digits chain).isLt]
  · obtain ⟨counter, digits, hsel, hlayer⟩ := hlayers lay
    refine ⟨_, L.pathPosition_mem_disclosedBy hland hselect lay z, ?_⟩
    rw [hlayer]
    exact L.treePath_eq_valueAt lay _ _ z

end SeededHashes

end leanSphincs.Quantum
