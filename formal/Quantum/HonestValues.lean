module

public import Quantum.HonestTable
public import Proof.Scheme.Pruning

@[expose] public section

/-!
# The honest values: what key generation and signing compute

Slice S2 of `quantum-security/qrpm-design.md` (§3.1), part 2 of 3. A seeded answering of the
two hashes (`SeededHashes`, `Quantum/HonestTable.lean`: the honest table, whose hashes are the
sponges over a fixed permutation, or the public evaluation of the seed stage) evaluates the
scheme's seeded algorithms; this file names what they compute, value by value, so that the later
slices can speak of "the chain value at this position" or "the FORS key of this instance" without
unfolding an algorithm, and proves that the algorithms return these values (`run_keygenFromSeed`,
`run_sign`, with one `run_*` lemma per seeded algorithm along the way). Every value is a
function of the answering `L : SeededHashes`, written `L.value`; for the honest table the
answering is the table itself.

The values, all at the table's public parameter `parameter` and seed `seed`:

* the key derivation `keysOutput` (one SHAKE256 call at `keyTag`, read to `n + 32` bytes), its
  first `n` bytes the parameter and the next 32 bytes `prf`, the secret of the randomizer;
* `hash domain payload`, a tweakable hash at the parameter; `secrets read domain`, a SHAKE256
  derivation of the seed at the parameter, read to the bytes of `read`: one call per object
  (the `v` chain starts of a one-time key, the `2^a` secrets of a FORS tree, the surrogates of
  the pruned top tree);
* WOTS+C: `chainStart`, the start of a chain (part `chain` of the derivation of its key);
  `chainFrom`, `chainValue`, the chain walked `steps` steps from its start; `endpoints`, the
  chain ends; `encoding`, the target-sum encoding at a counter; `counterSearch`, `otsSignature`,
  the search for the least admissible counter and the opened chain values;
* the hypertree: `treeValue lay tree level node`, the kept tree nodes (level `0` the one-time
  leaves); `treeValues`, a node with every node under it, as key generation stores them, and
  `kept`, the stored nodes of the top tree's kept part; `surrogates lay level`, the surrogate
  siblings of a layer's tree above its kept part (parts of one derivation; a layer kept whole has
  none), `surrogate level` those of the top tree; `spineValue`, the nodes above the kept part,
  node `0` of its level, the kept root folded with surrogates as right siblings; `treeRoot`,
  `treePath` (kept nodes below `keptHeight lay`, surrogates from it on), `layerPath` (the path
  the signer attaches: read from the stored nodes at the top layer, `treePath` below;
  `layerPath_eq_treePath`: the same path at a leaf of the kept part); `root`, `publicKey`,
  `secretKey`;
* FORS: `forsSecret`, `forsValue index κ level node` (level `0` the leaf hashes, `forsHeight` the
  root), `forsRoot`, `forsKey` (`T_k` of the roots), `treeOpening`, `forsOpening`;
* the randomizer walk: `walkOutput message` (`PRF_msg`), `walkStart` (`R_0`, its first `n` bytes
  as a big-endian integer); `digestOutput message randomness` (`H_msg`, one call);
  `attemptIndex`, the index of an attempt when it lands in the kept subtree; `walkSearch`,
  `landing`, the walk `R_0, R_0 + 1, …` up to `digestAttemptLimit` attempts;
  `randomizer message`, the randomness of the signature;
* the signature: `messageDigest`, `index`, `leaves`; `keyMessage`, `layerMessage`, what the
  WOTS+C key of a layer signs (the root of the tree below, the FORS key at the bottom);
  `layerSignature`, `signature`.

The naming follows the design note: `R_0` is `walkStart`, `kept_height` is the scheme's
`keptHeight`.

**The values depend on the answering through its hashes and its derivations alone.** `Agree L
L'`: two answerings that answer every query alike and derive the same key and the same secrets;
`Agree.publicKey`, `Agree.signature`, …, one lemma per value: they have the same values,
whatever their seeds (the secret keys differ in the seed alone, `Agree.secretKey`).

**Status.** This file states no security bound; it is the second part of the deterministic
bookkeeping of the honest party.
-/

open OracleComp OracleSpec
open leanSphincs.Concrete (leafOfNat leafPayload nodePayload rootTree rootsPayload blockIndex
  digestIndex digestLeaves rootPayload treeIndexAt leafIndexAt childTree)

namespace leanSphincs.Quantum

variable [Params]

theorem xor_one_lt {value bits : ℕ} (hvalue : value < 2 ^ bits) (hbits : 0 < bits) :
    Nat.xor value 1 < 2 ^ bits :=
  Nat.xor_lt_two_pow hvalue (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hbits))

theorem div_pow_lt {value bits z : ℕ} (hvalue : value < 2 ^ bits) :
    value / 2 ^ z < 2 ^ (bits - z) := by
  rcases Nat.lt_or_ge z bits with hz | hz
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hz.le]
    exact hvalue
  · rw [Nat.sub_eq_zero_of_le hz, pow_zero, Nat.lt_one_iff, Nat.div_eq_zero_iff_lt
      (Nat.two_pow_pos _)]
    exact lt_of_lt_of_le hvalue (Nat.pow_le_pow_right (by decide) hz)

namespace SeededHashes

variable (L : SeededHashes)

/-! ## The key derivation and the hashes at the key -/

/-- The key derivation: SHAKE256 at `keyTag` and the `.keys` address of the seed, read to
`n + 32` bytes. -/
def keysOutput : ShakeOutput := L.shakeValue (keygenHashInput keyTag .keys L.seed) .keys

/-- `P`, the public parameter: the first `n` bytes of the key derivation. -/
def parameter : PublicParameter := keyParameter L.keysOutput

/-- `SK.prf`, the secret of the randomizer: the 32 bytes after `P` of the key derivation. -/
def prf : HashOutput := keyPrf L.keysOutput

/-- A tweakable hash at the key's parameter: `Th(P, tw, M)`. -/
def hash (domain : HashDomain) (payload : HashInput) : Digest :=
  truncateHash (L.keccakValue (tweakableHashInput L.parameter domain payload))

/-- A SHAKE256 derivation of the seed at the key's parameter, read to the bytes of `read`: the
secrets of one object, `n` bytes each in order (`secretOf`). -/
def secrets (read : ShakeRead) (domain : KeygenDomain) : ShakeOutput :=
  L.shakeValue (keygenHashInput L.parameter domain L.seed) read

/-! ## WOTS+C -/

/-- The start of chain `chain` of the one-time key at a leaf: part `chain` of the derivation of
the key, read to `n v` bytes. -/
def chainStart (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) : Digest :=
  secretOf chain.val (L.secrets .chains (.ots lay tree leaf))

/-- `steps` chain steps from position `start` on a value (`Concrete.chainWalk`). -/
def chainFrom (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) :
    ℕ → ℕ → Digest → Digest
  | _, 0, value => value
  | start, steps + 1, value =>
    if hstep : start + steps < chainLength - 1 then
      L.hash (.chain lay tree leaf chain ⟨start + steps, hstep⟩)
        (bytesLE hashBytes (chainFrom lay tree leaf chain start steps value))
    else 0

/-- Position `steps` of a chain: its start walked `steps` steps. -/
def chainValue (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (steps : ℕ) : Digest :=
  L.chainFrom lay tree leaf chain 0 steps (L.chainStart lay tree leaf chain)

/-- The chain ends of a one-time key, its public key. -/
def endpoints (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : ChainIndex → Digest :=
  fun chain ↦ L.chainValue lay tree leaf chain (chainLength - 1)

/-- The target-sum encoding of a message at a counter under a key's encoding address. -/
def encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) : Option Encoding :=
  TargetSum.decodeOutput (L.keccakValue (tweakableHashInput L.parameter (.encoding lay tree leaf)
    (message ++ bytesBE 4 counter)))

/-- The counter search from `counter` with `attempts` attempts left: the first admissible counter
and the chain values at its digits (`Seeded.otsSignFrom`). -/
def counterSearch (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    ℕ → ℕ → Option (Counter × (ChainIndex → Digest))
  | 0, _ => none
  | attempts + 1, counter =>
    match L.encoding lay tree leaf message (BitVec.ofNat counterBits counter) with
    | some digits =>
      some (BitVec.ofNat counterBits counter,
        fun chain ↦ L.chainValue lay tree leaf chain (digits chain).val)
    | none => counterSearch lay tree leaf message attempts (counter + 1)

/-- The one-time signature of a message: the counter search from `0` with
`encodingAttemptLimit` attempts. -/
def otsSignature (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    Option (Counter × (ChainIndex → Digest)) :=
  L.counterSearch lay tree leaf message encodingAttemptLimit 0

/-! ## The hypertree -/

/-- The node at `level`, index `node`, of a layer's tree, from the one-time keys below it: level
`0` is the one-time leaf of key `node`, the hash of its chain ends. -/
def treeValue (lay : Layer) (tree : TreeIndex) : ℕ → ℕ → Digest
  | 0, node =>
    L.hash (.leaf lay tree (leafOfNat node)) (leafPayload (L.endpoints lay tree (leafOfNat node)))
  | level + 1, node =>
    L.hash (.node lay tree (level + 1) node)
      (nodePayload (treeValue lay tree level (2 * node)) (treeValue lay tree level (2 * node + 1)))

/-- A node with every node under it, as key generation stores the kept part
(`Seeded.treeNodes`): the node, and `fun z i ↦` node `i` at level `z` below it. -/
def treeValues (lay : Layer) (tree : TreeIndex) : ℕ → ℕ → Digest × (ℕ → ℕ → Digest)
  | 0, node => (L.treeValue lay tree 0 node, fun _ _ ↦ L.treeValue lay tree 0 node)
  | level + 1, node =>
    let left := treeValues lay tree level (2 * node)
    let right := treeValues lay tree level (2 * node + 1)
    let value := L.hash (.node lay tree (level + 1) node) (nodePayload left.1 right.1)
    (value, fun z i ↦ if z = level + 1 then value
      else if i / 2 ^ (level - z) = 2 * node then left.2 z i else right.2 z i)

/-- The node of `treeValues` is the tree node. -/
theorem treeValues_fst (lay : Layer) (tree : TreeIndex) :
    ∀ level node, (L.treeValues lay tree level node).1 = L.treeValue lay tree level node
  | 0, _ => rfl
  | level + 1, node => by
    simp only [treeValues, treeValues_fst lay tree level, treeValue]

/-- The nodes `treeValues` stores under a node are the tree nodes under it. -/
theorem treeValues_snd (lay : Layer) (tree : TreeIndex) :
    ∀ level node z i, z ≤ level → i / 2 ^ (level - z) = node →
      (L.treeValues lay tree level node).2 z i = L.treeValue lay tree z i
  | 0, node, z, i, hz, hi => by
    obtain rfl : z = 0 := by omega
    simp only [Nat.sub_zero, pow_zero, Nat.div_one] at hi
    subst hi
    rfl
  | level + 1, node, z, i, hz, hi => by
    by_cases hzl : z = level + 1
    · subst hzl
      simp only [Nat.sub_self, pow_zero, Nat.div_one] at hi
      subst hi
      show (if level + 1 = level + 1 then _ else _) = _
      rw [ite_eq_left rfl, ← treeValues_fst]
      rfl
    · have hz' : z ≤ level := by omega
      have hpow : 2 ^ (level + 1 - z) = 2 ^ (level - z) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow, ← Nat.div_div_eq_div_mul] at hi
      show (if z = level + 1 then _ else if i / 2 ^ (level - z) = 2 * node then
        (L.treeValues lay tree level (2 * node)).2 z i
        else (L.treeValues lay tree level (2 * node + 1)).2 z i) = _
      rw [ite_eq_right hzl]
      by_cases hleft : i / 2 ^ (level - z) = 2 * node
      · rw [ite_eq_left hleft]
        exact treeValues_snd lay tree level (2 * node) z i hz' hleft
      · rw [ite_eq_right hleft]
        exact treeValues_snd lay tree level (2 * node + 1) z i hz' (by omega)

/-- The surrogate siblings of a layer's tree above its kept part, by level: parts of one
derivation of the seed (`SURROGATE`), part `level - keptHeight lay` at `level`; none (`0`) for a
layer kept whole (`Seeded.surrogates`). -/
def surrogates (lay : Layer) : ℕ → Digest :=
  if keptHeight lay < layerHeight lay then
    fun level ↦ secretOf (level - keptHeight lay) (L.secrets .surrogates .surrogates)
  else fun _ ↦ 0

/-- The surrogate sibling at `level` of the pruned top tree. -/
def surrogate (level : ℕ) : Digest := L.surrogates topLayer level

/-- The node `steps` levels above the kept part of a layer's tree, node `0` of its level: the kept
root folded with the first `steps` surrogates, each the right sibling. -/
def spineValue (lay : Layer) (tree : TreeIndex) : ℕ → Digest
  | 0 => L.treeValue lay tree (keptHeight lay) 0
  | steps + 1 =>
    L.hash (.node lay tree (keptHeight lay + steps + 1) 0)
      (nodePayload (spineValue lay tree steps) (L.surrogates lay (keptHeight lay + steps)))

/-- The root of a layer's tree: the top of the spine. -/
def treeRoot (lay : Layer) (tree : TreeIndex) : Digest :=
  L.spineValue lay tree (layerHeight lay - keptHeight lay)

/-- The authentication path of a kept leaf: the kept nodes below `keptHeight lay`, the surrogates
from it on. -/
def treePath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : Fin (layerHeight lay) → Digest :=
  fun level ↦
    if level.val < keptHeight lay then
      L.treeValue lay tree level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
    else L.surrogates lay level.val

/-- The stored nodes of the kept part of the top tree: node `i` at level `z` is `kept z i`
(`Seeded.SecretKey.kept`). -/
def kept : ℕ → ℕ → Digest := (L.treeValues topLayer rootTree (keptHeight topLayer) 0).2

/-- A stored node of the kept part is the tree node. -/
theorem kept_eq {z i : ℕ} (hz : z ≤ keptHeight topLayer) (hi : i < 2 ^ (keptHeight topLayer - z)) :
    L.kept z i = L.treeValue topLayer rootTree z i :=
  L.treeValues_snd topLayer rootTree _ 0 z i hz (Nat.div_eq_of_lt hi)

/-- The path the signer attaches at a leaf of a layer's tree: read from the stored nodes and
surrogates at the top layer, `treePath` below (`Seeded.layerPath`). -/
def layerPath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    Fin (layerHeight lay) → Digest :=
  if lay.val = 0 then Seeded.keptPath L.kept (L.surrogates topLayer) lay leaf
  else L.treePath lay tree leaf

/-- At a leaf of the kept part of the top tree (the top layer's one tree, `rootTree`), the stored
path is the tree's path. -/
theorem layerPath_eq_treePath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (htree : lay.val = 0 → tree = rootTree) (hleaf : lay.val = 0 → leaf.val < 2 ^ keptHeight lay) :
    L.layerPath lay tree leaf = L.treePath lay tree leaf := by
  unfold layerPath
  split_ifs with htop
  · have hlay : lay = topLayer := Fin.ext htop
    subst hlay
    obtain rfl := htree rfl
    funext level
    unfold Seeded.keptPath treePath
    split_ifs with hkept
    · exact L.kept_eq hkept.le
        (xor_one_lt (div_pow_lt (hleaf rfl)) (by omega))
    · rfl
  · rfl

/-- `PK.root`: the root of the top layer's tree. -/
def root : Digest := L.treeRoot topLayer rootTree

/-- The public key `(root, P)`. -/
def publicKey : PublicKey := ⟨L.root, L.parameter⟩

/-- The secret key: the seed with what key generation derives from it, the stored nodes of the
kept part of the top tree and its surrogates. -/
def secretKey : Seeded.SecretKey :=
  ⟨L.seed, L.parameter, L.root, L.prf, L.kept, L.surrogates topLayer⟩

theorem secretKey_seed : L.secretKey.seed = L.seed := rfl

theorem secretKey_parameter : L.secretKey.parameter = L.parameter := rfl

theorem secretKey_root : L.secretKey.root = L.root := rfl

theorem secretKey_prf : L.secretKey.prf = L.prf := rfl

theorem secretKey_kept : L.secretKey.kept = L.kept := rfl

theorem secretKey_surrogates : L.secretKey.surrogates = L.surrogates topLayer := rfl

/-! ## FORS -/

/-- The secret of leaf `leaf` of FORS tree `κ` of instance `index`: part `leaf` of the derivation
of the tree, read to `n 2^a` bytes. -/
def forsSecret (index : Index) (κ : FTree) (leaf : FLeaf) : Digest :=
  secretOf leaf.val (L.secrets .leaves (.fors index κ))

/-- The node at tree level `level`, index `node`, of a FORS tree: a leaf hashes its secret, a node
its two children (`Seeded.forsNode`). -/
def forsValue (index : Index) (κ : FTree) : ℕ → ℕ → Digest
  | 0, node =>
    L.hash (.forsLeaf index κ ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
      (bytesLE hashBytes
        (L.forsSecret index κ ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩))
  | level + 1, node =>
    if hlevel : level < forsHeight then
      L.hash (.forsNode index κ ⟨level, hlevel⟩
          ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
        (nodePayload (forsValue index κ level (2 * node)) (forsValue index κ level (2 * node + 1)))
    else 0

/-- The root of a FORS tree. -/
def forsRoot (index : Index) (κ : FTree) : Digest := L.forsValue index κ forsHeight 0

/-- The FORS key of an instance: `T_k` of its roots. -/
def forsKey (index : Index) : ForsKey := L.hash (.forsRoots index) (rootsPayload (L.forsRoot index))

/-- The opening of one FORS tree at a leaf: its secret and the sibling at every level. -/
def treeOpening (index : Index) (κ : FTree) (leaf : FLeaf) : TreeOpening :=
  ⟨L.forsSecret index κ leaf,
    fun level ↦ L.forsValue index κ level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)⟩

/-- The FORS opening of an instance at the selected leaves. -/
def forsOpening (index : Index) (leaves : FTree → FLeaf) : FTree → TreeOpening :=
  fun κ ↦ L.treeOpening index κ (leaves κ)

/-! ## The randomizer walk and the digest -/

/-- `PRF_msg(SK.prf, P, M')`: the output of the randomizer hash of a message. -/
def walkOutput (message : Message) : HashOutput :=
  L.keccakValue (randomizerHashInput L.prf L.parameter message)

/-- `R_0`, the start of the walk: the first `n` bytes of `PRF_msg`, as a big-endian integer. -/
def walkStart (message : Message) : Randomness := truncateHashBE (L.walkOutput message)

/-- `H_msg(R, P, root, M')`, the one digest call at a randomness. -/
def digestOutput (message : Message) (randomness : Randomness) : HashOutput :=
  L.keccakValue (messageDigestInput L.parameter L.root message randomness)

/-- The index of one attempt of the walk, when it lands in the kept subtree. -/
def attemptIndex (message : Message) (randomness : Randomness) : Option Index :=
  if Landed (blockIndex (L.digestOutput message randomness)) then
    some (blockIndex (L.digestOutput message randomness))
  else none

/-- The walk from `randomness` with `attempts` attempts left: the first randomness that lands,
with its index (`Seeded.signDigestLoop`); the next attempt is at `randomness + 1`. -/
def walkSearch (message : Message) : ℕ → Randomness → Option (Randomness × Index)
  | 0, _ => none
  | attempts + 1, randomness =>
    match L.attemptIndex message randomness with
    | some index => some (randomness, index)
    | none => walkSearch message attempts (randomness + 1)

/-- The landing of a message's walk: from `R_0`, `digestAttemptLimit` attempts. -/
def landing (message : Message) : Option (Randomness × Index) :=
  L.walkSearch message digestAttemptLimit (L.walkStart message)

/-- The randomness of a message's signature: where its walk lands. -/
def randomizer (message : Message) : Option Randomness := (L.landing message).map Prod.fst

/-- The message digest at a randomness: the digest call cut to `DIGEST_BYTES`. -/
def messageDigest (message : Message) (randomness : Randomness) : MessageDigest :=
  truncateMessageDigest fun _ ↦ L.digestOutput message randomness

/-- The index a message's digest selects at a randomness. -/
def index (message : Message) (randomness : Randomness) : Index :=
  digestIndex (L.messageDigest message randomness)

/-- The FORS leaves a message's digest selects at a randomness. -/
def leaves (message : Message) (randomness : Randomness) : FTree → FLeaf :=
  digestLeaves (L.messageDigest message randomness)

/-! ## The signature -/

/-- What the WOTS+C key at a leaf of a tree of a layer signs: the root of the tree below, the
FORS key of its instance at the bottom layer. -/
def keyMessage (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : HashInput :=
  if hbelow : lay.val + 1 < numLayers then
    rootPayload (L.treeRoot ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf))
  else rootPayload (L.forsKey (childTree lay tree leaf))

/-- What the WOTS+C key of a layer on the path of an index signs. -/
def layerMessage (index : Index) (lay : Layer) : HashInput :=
  L.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)

/-- The signature of a layer on the path of an index: the one-time signature of the layer's
message and the path the signer attaches at the leaf. -/
def layerSignature (index : Index) (lay : Layer) : Option (LayerSignature lay) :=
  (L.otsSignature lay (treeIndexAt index lay) (leafIndexAt index lay)
    (L.layerMessage index lay)).map fun opened ↦
      ⟨opened.1, opened.2, L.layerPath lay (treeIndexAt index lay) (leafIndexAt index lay)⟩

/-- **The signature of a message**: where the walk lands, the FORS opening at the digest's leaves
and the signature of every layer on the path of the digest's index; none when the walk or a
counter search fails. -/
def signature (message : Message) : Option Signature :=
  match L.landing message with
  | none => none
  | some (randomness, _) =>
    if hlayers : ∀ lay, (L.layerSignature (L.index message randomness) lay).isSome then
      some ⟨randomness, L.forsOpening (L.index message randomness) (L.leaves message randomness),
        fun lay ↦ (L.layerSignature (L.index message randomness) lay).get (hlayers lay)⟩
    else none

/-! ## The algorithms compute the values -/

theorem run_otsSecrets (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.run (Seeded.otsSecrets L.parameter lay tree leaf L.seed : OracleComp SchemeHashSpec _) =
      L.chainStart lay tree leaf := by
  simp only [Seeded.otsSecrets, run_bind, run_deriveSecrets, run_pure]
  rfl

theorem run_chainWalk (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) :
    ∀ (start steps : ℕ) (value : Digest),
      L.run (Concrete.chainWalk L.parameter lay tree leaf chain start steps value :
        OracleComp SchemeHashSpec Digest) = L.chainFrom lay tree leaf chain start steps value
  | _, 0, _ => rfl
  | start, steps + 1, value => by
    simp only [Concrete.chainWalk, run_bind, run_chainWalk lay tree leaf chain start steps value,
      run_dite, run_tweakableHash, run_pure, chainFrom]
    rfl

theorem run_oneTimePublicKey (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.run (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
      OracleComp SchemeHashSpec _) = L.endpoints lay tree leaf := by
  simp only [Seeded.oneTimePublicKey, run_bind, run_otsSecrets, run_sequenceFin, run_chainWalk]
  rfl

theorem run_encode (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) :
    L.run (Concrete.encode L.parameter lay tree leaf message counter :
      OracleComp SchemeHashSpec _) = L.encoding lay tree leaf message counter :=
  rfl

theorem run_otsSignFrom (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    ∀ attempts counter : ℕ,
      L.run (Seeded.otsSignFrom L.parameter lay tree leaf L.seed message attempts counter :
        OracleComp SchemeHashSpec _) = L.counterSearch lay tree leaf message attempts counter
  | 0, _ => rfl
  | attempts + 1, counter => by
    simp only [Seeded.otsSignFrom, run_bind, run_encode, counterSearch]
    cases L.encoding lay tree leaf message (BitVec.ofNat counterBits counter) with
    | none => exact run_otsSignFrom lay tree leaf message attempts (counter + 1)
    | some digits =>
      simp only [run_bind, run_otsSecrets, run_sequenceFin, run_chainWalk, run_pure]
      rfl

theorem run_otsSign (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    L.run (Seeded.otsSign L.parameter lay tree leaf L.seed message :
      OracleComp SchemeHashSpec _) = L.otsSignature lay tree leaf message :=
  L.run_otsSignFrom lay tree leaf message encodingAttemptLimit 0

theorem run_treeNode (lay : Layer) (tree : TreeIndex) :
    ∀ level node : ℕ,
      L.run (Seeded.treeNode L.parameter lay tree L.seed level node :
        OracleComp SchemeHashSpec _) = L.treeValue lay tree level node
  | 0, node => by
    simp only [Seeded.treeNode, run_bind, run_oneTimePublicKey, Concrete.leafHash,
      run_tweakableHash, treeValue]
    rfl
  | level + 1, node => by
    simp only [Seeded.treeNode, run_bind, run_treeNode lay tree level, run_tweakableHash, treeValue]
    rfl

theorem run_treeNodes (lay : Layer) (tree : TreeIndex) :
    ∀ level node : ℕ,
      L.run (Seeded.treeNodes L.parameter lay tree L.seed level node :
        OracleComp SchemeHashSpec _) = L.treeValues lay tree level node
  | 0, node => by
    simp only [Seeded.treeNodes, run_bind, run_oneTimePublicKey, Concrete.leafHash,
      run_tweakableHash, run_pure, treeValues, treeValue]
    rfl
  | level + 1, node => by
    simp only [Seeded.treeNodes, run_bind, run_treeNodes lay tree level, run_tweakableHash,
      run_pure, treeValues]
    rfl

theorem run_surrogates (lay : Layer) :
    L.run (Seeded.surrogates L.parameter L.seed lay : OracleComp SchemeHashSpec _) =
      L.surrogates lay := by
  simp only [Seeded.surrogates, run_ite, run_bind, run_deriveSecrets, run_pure, surrogates]
  rfl

theorem run_spineNode (lay : Layer) (tree : TreeIndex) :
    ∀ steps : ℕ,
      L.run (Seeded.spineNode L.parameter lay tree (L.surrogates lay)
        (L.treeValue lay tree (keptHeight lay) 0) steps : OracleComp SchemeHashSpec _) =
        L.spineValue lay tree steps
  | 0 => rfl
  | steps + 1 => by
    simp only [Seeded.spineNode, run_bind, run_spineNode lay tree steps, run_tweakableHash,
      spineValue]
    rfl

theorem run_treeRoot (lay : Layer) (tree : TreeIndex) :
    L.run (Seeded.treeRoot L.parameter lay tree L.seed : OracleComp SchemeHashSpec _) =
      L.treeRoot lay tree := by
  simp only [Seeded.treeRoot, run_bind, run_surrogates, run_treeNode, run_spineNode, treeRoot]

theorem run_treePath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.run (Seeded.treePath L.parameter lay tree L.seed leaf : OracleComp SchemeHashSpec _) =
      L.treePath lay tree leaf := by
  simp only [Seeded.treePath, run_bind, run_surrogates, run_sequenceFin, run_ite, run_treeNode,
    run_pure]
  rfl

theorem run_layerPath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.run (Seeded.layerPath L.secretKey lay tree leaf : OracleComp SchemeHashSpec _) =
      L.layerPath lay tree leaf := by
  simp only [Seeded.layerPath, run_ite, run_pure, secretKey_parameter, secretKey_seed,
    secretKey_kept, secretKey_surrogates, run_treePath, layerPath]

theorem run_keygenFromSeed :
    L.run (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _) =
      (L.publicKey, L.secretKey) := by
  simp only [Seeded.keygenFromSeed, run_bind, run_deriveKeys, run_pure]
  have hparameter : keyParameter (L.shakeValue (keygenHashInput keyTag .keys L.seed) .keys) =
      L.parameter := rfl
  rw [hparameter, run_surrogates, run_treeNodes, treeValues_fst, run_spineNode]
  rfl

theorem run_forsSecrets (index : Index) (κ : FTree) :
    L.run (Seeded.forsSecrets L.parameter index κ L.seed : OracleComp SchemeHashSpec _) =
      L.forsSecret index κ := by
  simp only [Seeded.forsSecrets, run_bind, run_deriveSecrets, run_pure]
  rfl

theorem run_forsNode (index : Index) (κ : FTree) :
    ∀ level node : ℕ,
      L.run (Seeded.forsNode L.parameter index κ (L.forsSecret index κ) level node :
        OracleComp SchemeHashSpec _) = L.forsValue index κ level node
  | 0, node => by
    simp only [Seeded.forsNode, Concrete.forsLeafHash, run_tweakableHash, forsValue]
    rfl
  | level + 1, node => by
    simp only [Seeded.forsNode, run_bind, run_forsNode index κ level, run_dite, run_tweakableHash,
      run_pure, forsValue]
    rfl

theorem run_forsRoot (index : Index) (κ : FTree) :
    L.run (Seeded.forsRoot L.parameter index κ L.seed : OracleComp SchemeHashSpec _) =
      L.forsRoot index κ := by
  simp only [Seeded.forsRoot, run_bind, run_forsSecrets, run_forsNode, forsRoot]

theorem run_forsKey (index : Index) :
    L.run (Seeded.forsKey L.parameter index L.seed : OracleComp SchemeHashSpec _) =
      L.forsKey index := by
  simp only [Seeded.forsKey, run_bind, run_sequenceFin, run_forsRoot, Concrete.forsRootsHash,
    run_tweakableHash, forsKey]
  rfl

theorem run_treeOpen (index : Index) (κ : FTree) (leaf : FLeaf) :
    L.run (Seeded.treeOpen L.parameter index κ leaf L.seed : OracleComp SchemeHashSpec _) =
      L.treeOpening index κ leaf := by
  simp only [Seeded.treeOpen, run_bind, run_forsSecrets, run_sequenceFin, run_forsNode, run_pure]
  rfl

theorem run_forsOpen (index : Index) (leaves : FTree → FLeaf) :
    L.run (Seeded.forsOpen L.parameter index leaves L.seed : OracleComp SchemeHashSpec _) =
      L.forsOpening index leaves := by
  simp only [Seeded.forsOpen, run_sequenceFin, run_treeOpen]
  rfl

theorem run_deriveRandomizer (message : Message) :
    L.run (deriveRandomizer L.prf L.parameter message : OracleComp SchemeHashSpec _) =
      L.walkStart message :=
  rfl

theorem run_messageDigestCall (message : Message) (randomness : Randomness) :
    L.run (Concrete.messageDigestCall L.parameter L.root message randomness :
      OracleComp SchemeHashSpec _) = L.digestOutput message randomness :=
  rfl

theorem run_messageDigest (message : Message) (randomness : Randomness) :
    L.run (Concrete.messageDigest L.parameter L.root message randomness :
      OracleComp SchemeHashSpec _) = L.messageDigest message randomness := by
  simp only [Concrete.messageDigest, run_bind, run_sequenceFin, run_messageDigestCall, run_pure]
  rfl

theorem run_signAttempt (message : Message) (randomness : Randomness) :
    L.run (Seeded.signAttempt L.secretKey message randomness : OracleComp SchemeHashSpec _) =
      L.attemptIndex message randomness := by
  simp only [Seeded.signAttempt, run_bind]
  rw [run_ite, secretKey_parameter, secretKey_root, run_messageDigestCall]
  rfl

theorem run_signDigestLoop (message : Message) :
    ∀ (attempts : ℕ) (randomness : Randomness),
      L.run (Seeded.signDigestLoop L.secretKey message attempts randomness :
        OracleComp SchemeHashSpec _) = L.walkSearch message attempts randomness
  | 0, _ => rfl
  | attempts + 1, randomness => by
    simp only [Seeded.signDigestLoop, run_bind, run_signAttempt, walkSearch]
    cases L.attemptIndex message randomness with
    | none => exact run_signDigestLoop message attempts (randomness + 1)
    | some index => rfl

theorem run_keyMessage (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.run (Seeded.keyMessage L.parameter L.seed lay tree leaf : OracleComp SchemeHashSpec _) =
      L.keyMessage lay tree leaf := by
  simp only [Seeded.keyMessage, run_dite, run_bind, run_treeRoot, run_forsKey, run_pure, keyMessage]

theorem run_layerMessage (index : Index) (lay : Layer) :
    L.run (Seeded.layerMessage L.secretKey index lay : OracleComp SchemeHashSpec _) =
      L.layerMessage index lay :=
  L.run_keyMessage lay _ _

theorem run_signLayer (index : Index) (lay : Layer) :
    L.run (Seeded.signLayer L.secretKey index lay : OracleComp SchemeHashSpec _) =
      L.layerSignature index lay := by
  simp only [Seeded.signLayer, secretKey_parameter, secretKey_seed, run_bind, run_layerMessage,
    run_otsSign, layerSignature]
  cases L.otsSignature lay (treeIndexAt index lay) (leafIndexAt index lay)
    (L.layerMessage index lay) with
  | none => rfl
  | some opened =>
    obtain ⟨counter, values⟩ := opened
    simp only [run_bind, run_layerPath, run_pure, Option.map_some]

theorem run_sign (message : Message) :
    L.run (Seeded.sign L.secretKey message : OracleComp SchemeHashSpec _) =
      L.signature message := by
  simp only [Seeded.sign, secretKey_prf, secretKey_parameter, run_bind, run_deriveRandomizer,
    run_signDigestLoop, signature, landing]
  cases L.walkSearch message digestAttemptLimit (L.walkStart message) with
  | none => rfl
  | some landed =>
    obtain ⟨randomness, landedIndex⟩ := landed
    simp only [run_bind, secretKey_root, secretKey_seed, run_messageDigest,
      run_forsOpen, run_sequenceLayers, run_signLayer]
    rw [show digestIndex (L.messageDigest message randomness) = L.index message randomness from rfl,
      show digestLeaves (L.messageDigest message randomness) = L.leaves message randomness from rfl]
    by_cases hlayers : ∀ lay, (L.layerSignature (L.index message randomness) lay).isSome
    · simp only [dite_eq_left hlayers]
      rfl
    · simp only [dite_eq_right hlayers]
      rfl

/-! ## The values depend on the answering through its hashes and its derivations alone -/

/-- **Two answerings agree** when they answer every query alike and derive the same key and the
same secrets (the derivations at the key's parameter, which are at every domain but `.keys`: the
key derivation is `keysOutput`, at `keyTag`). Their seeds may differ: no value but the secret key
reads the seed otherwise than through the derivations. The public evaluation of the seed stage
(`Quantum/PublicEvaluation.lean`) agrees with itself at every seed, which makes its values
functions of the public part. -/
structure Agree (L L' : SeededHashes) : Prop where
  /-- The two answer every query alike. -/
  hashes : L.hashes = L'.hashes
  /-- The two derive the same key. -/
  keysOutput : L.keysOutput = L'.keysOutput
  /-- The two derive the same secrets. -/
  secrets : ∀ read domain, domain ≠ .keys → L.secrets read domain = L'.secrets read domain

namespace Agree

variable {L L' : SeededHashes} (h : L.Agree L')
include h

theorem keccakValue (input : HashInput) : L.keccakValue input = L'.keccakValue input := by
  rw [SeededHashes.keccakValue, SeededHashes.keccakValue, h.hashes]

theorem shakeValue (input : HashInput) (read : ShakeRead) :
    L.shakeValue input read = L'.shakeValue input read := by
  rw [SeededHashes.shakeValue, SeededHashes.shakeValue, h.hashes]

theorem run {α : Type} (computation : OracleComp SchemeHashSpec α) :
    L.run computation = L'.run computation := by
  rw [SeededHashes.run, SeededHashes.run, h.hashes]

theorem parameter : L.parameter = L'.parameter := by
  rw [SeededHashes.parameter, SeededHashes.parameter, h.keysOutput]

theorem prf : L.prf = L'.prf := by
  rw [SeededHashes.prf, SeededHashes.prf, h.keysOutput]

theorem hash (domain : HashDomain) (payload : HashInput) :
    L.hash domain payload = L'.hash domain payload := by
  rw [SeededHashes.hash, SeededHashes.hash, h.keccakValue, h.parameter]

theorem chainStart (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) :
    L.chainStart lay tree leaf chain = L'.chainStart lay tree leaf chain := by
  rw [SeededHashes.chainStart, SeededHashes.chainStart,
    h.secrets .chains (.ots lay tree leaf) nofun]

theorem chainFrom (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) :
    ∀ (start steps : ℕ) (value : Digest),
      L.chainFrom lay tree leaf chain start steps value =
        L'.chainFrom lay tree leaf chain start steps value
  | _, 0, _ => rfl
  | start, steps + 1, value => by
    simp only [SeededHashes.chainFrom, h.hash, chainFrom lay tree leaf chain start steps value]

theorem chainValue (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (steps : ℕ) :
    L.chainValue lay tree leaf chain steps = L'.chainValue lay tree leaf chain steps := by
  rw [SeededHashes.chainValue, SeededHashes.chainValue, h.chainStart, h.chainFrom]

theorem endpoints (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.endpoints lay tree leaf = L'.endpoints lay tree leaf := by
  funext chain
  exact h.chainValue lay tree leaf chain _

theorem encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) :
    L.encoding lay tree leaf message counter = L'.encoding lay tree leaf message counter := by
  rw [SeededHashes.encoding, SeededHashes.encoding, h.keccakValue, h.parameter]

theorem counterSearch (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    ∀ (attempts counter : ℕ),
      L.counterSearch lay tree leaf message attempts counter =
        L'.counterSearch lay tree leaf message attempts counter
  | 0, _ => rfl
  | attempts + 1, counter => by
    simp only [SeededHashes.counterSearch, h.encoding]
    cases L'.encoding lay tree leaf message (BitVec.ofNat counterBits counter) with
    | some digits => simp only [h.chainValue]
    | none => exact counterSearch lay tree leaf message attempts (counter + 1)

theorem otsSignature (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    L.otsSignature lay tree leaf message = L'.otsSignature lay tree leaf message :=
  h.counterSearch lay tree leaf message _ _

theorem treeValue (lay : Layer) (tree : TreeIndex) :
    ∀ level node, L.treeValue lay tree level node = L'.treeValue lay tree level node
  | 0, node => by simp only [SeededHashes.treeValue, h.hash, h.endpoints]
  | level + 1, node => by simp only [SeededHashes.treeValue, h.hash, treeValue lay tree level]

theorem treeValues (lay : Layer) (tree : TreeIndex) :
    ∀ level node, L.treeValues lay tree level node = L'.treeValues lay tree level node
  | 0, node => by simp only [SeededHashes.treeValues, h.treeValue]
  | level + 1, node => by simp only [SeededHashes.treeValues, h.hash, treeValues lay tree level]

theorem surrogates (lay : Layer) : L.surrogates lay = L'.surrogates lay := by
  unfold SeededHashes.surrogates
  split_ifs with hlevel
  · rw [h.secrets .surrogates .surrogates nofun]
  · rfl

theorem surrogate (level : ℕ) : L.surrogate level = L'.surrogate level := by
  rw [SeededHashes.surrogate, SeededHashes.surrogate, h.surrogates]

theorem spineValue (lay : Layer) (tree : TreeIndex) :
    ∀ steps, L.spineValue lay tree steps = L'.spineValue lay tree steps
  | 0 => h.treeValue lay tree _ _
  | steps + 1 => by
    simp only [SeededHashes.spineValue, h.hash, h.surrogates, spineValue lay tree steps]

theorem treeRoot (lay : Layer) (tree : TreeIndex) : L.treeRoot lay tree = L'.treeRoot lay tree :=
  h.spineValue lay tree _

theorem treePath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.treePath lay tree leaf = L'.treePath lay tree leaf := by
  funext level
  simp only [SeededHashes.treePath, h.treeValue, h.surrogates]

theorem kept : L.kept = L'.kept := by
  rw [SeededHashes.kept, SeededHashes.kept, h.treeValues]

theorem layerPath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.layerPath lay tree leaf = L'.layerPath lay tree leaf := by
  simp only [SeededHashes.layerPath, h.kept, h.surrogates, h.treePath]

theorem root : L.root = L'.root :=
  h.treeRoot _ _

theorem publicKey : L.publicKey = L'.publicKey := by
  rw [SeededHashes.publicKey, SeededHashes.publicKey, h.root, h.parameter]

/-- The secret keys differ in the seed alone. -/
theorem secretKey :
    L.secretKey = ⟨L.seed, L'.parameter, L'.root, L'.prf, L'.kept, L'.surrogates topLayer⟩ := by
  rw [SeededHashes.secretKey, h.parameter, h.root, h.prf, h.kept, h.surrogates]

theorem forsSecret (index : Index) (κ : FTree) (leaf : FLeaf) :
    L.forsSecret index κ leaf = L'.forsSecret index κ leaf := by
  rw [SeededHashes.forsSecret, SeededHashes.forsSecret, h.secrets .leaves (.fors index κ) nofun]

theorem forsValue (index : Index) (κ : FTree) :
    ∀ level node, L.forsValue index κ level node = L'.forsValue index κ level node
  | 0, node => by simp only [SeededHashes.forsValue, h.hash, h.forsSecret]
  | level + 1, node => by
    simp only [SeededHashes.forsValue, h.hash, forsValue index κ level]

theorem forsRoot (index : Index) (κ : FTree) : L.forsRoot index κ = L'.forsRoot index κ :=
  h.forsValue index κ _ _

theorem forsKey (index : Index) : L.forsKey index = L'.forsKey index := by
  rw [SeededHashes.forsKey, SeededHashes.forsKey, h.hash]
  exact congrArg (fun roots ↦ L'.hash _ (rootsPayload roots)) (funext (h.forsRoot index))

theorem treeOpening (index : Index) (κ : FTree) (leaf : FLeaf) :
    L.treeOpening index κ leaf = L'.treeOpening index κ leaf := by
  simp only [SeededHashes.treeOpening, h.forsSecret, h.forsValue]

theorem forsOpening (index : Index) (leaves : FTree → FLeaf) :
    L.forsOpening index leaves = L'.forsOpening index leaves := by
  funext κ
  exact h.treeOpening index κ (leaves κ)

theorem walkOutput (message : Message) : L.walkOutput message = L'.walkOutput message := by
  rw [SeededHashes.walkOutput, SeededHashes.walkOutput, h.keccakValue, h.prf, h.parameter]

theorem walkStart (message : Message) : L.walkStart message = L'.walkStart message := by
  rw [SeededHashes.walkStart, SeededHashes.walkStart, h.walkOutput]

theorem digestOutput (message : Message) (randomness : Randomness) :
    L.digestOutput message randomness = L'.digestOutput message randomness := by
  rw [SeededHashes.digestOutput, SeededHashes.digestOutput, h.keccakValue, h.parameter, h.root]

theorem attemptIndex (message : Message) (randomness : Randomness) :
    L.attemptIndex message randomness = L'.attemptIndex message randomness := by
  simp only [SeededHashes.attemptIndex, h.digestOutput]

theorem walkSearch (message : Message) :
    ∀ (attempts : ℕ) (randomness : Randomness),
      L.walkSearch message attempts randomness = L'.walkSearch message attempts randomness
  | 0, _ => rfl
  | attempts + 1, randomness => by
    simp only [SeededHashes.walkSearch, h.attemptIndex]
    cases L'.attemptIndex message randomness with
    | some index => rfl
    | none => exact walkSearch message attempts (randomness + 1)

theorem landing (message : Message) : L.landing message = L'.landing message := by
  rw [SeededHashes.landing, SeededHashes.landing, h.walkStart, h.walkSearch]

theorem randomizer (message : Message) : L.randomizer message = L'.randomizer message := by
  rw [SeededHashes.randomizer, SeededHashes.randomizer, h.landing]

theorem messageDigest (message : Message) (randomness : Randomness) :
    L.messageDigest message randomness = L'.messageDigest message randomness := by
  simp only [SeededHashes.messageDigest, h.digestOutput]

theorem index (message : Message) (randomness : Randomness) :
    L.index message randomness = L'.index message randomness := by
  rw [SeededHashes.index, SeededHashes.index, h.messageDigest]

theorem leaves (message : Message) (randomness : Randomness) :
    L.leaves message randomness = L'.leaves message randomness := by
  rw [SeededHashes.leaves, SeededHashes.leaves, h.messageDigest]

theorem keyMessage (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.keyMessage lay tree leaf = L'.keyMessage lay tree leaf := by
  simp only [SeededHashes.keyMessage, h.treeRoot, h.forsKey]

theorem layerMessage (index : Index) (lay : Layer) :
    L.layerMessage index lay = L'.layerMessage index lay :=
  h.keyMessage lay _ _

theorem layerSignature (index : Index) (lay : Layer) :
    L.layerSignature index lay = L'.layerSignature index lay := by
  simp only [SeededHashes.layerSignature, h.otsSignature, h.layerMessage, h.layerPath]

theorem signature (message : Message) : L.signature message = L'.signature message := by
  simp only [SeededHashes.signature, h.landing, h.index, h.leaves, h.forsOpening, h.layerSignature]

end Agree

end SeededHashes

end leanSphincs.Quantum
