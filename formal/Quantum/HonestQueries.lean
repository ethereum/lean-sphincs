module

public import Quantum.RandomizerExchange

@[expose] public section

/-!
# The queries of the honest algorithms

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 6. The transfer theorems of the
public evaluation (`Quantum/PublicEvaluation.lean`) and of the lazy challenger
(`Quantum/RandomizerExchange.lean`) ask that every query of key generation and of signing be
good (`GoodQuery`) or lazily good (`LazyGoodQuery`): that it name no derivation and avoid the
hidden cells, or be a derivation of the honest seed, or be the randomizer of the message being
signed. This file characterizes the queries the honest algorithms make, by their shape, so that
the good-query conditions reduce to conditions on the sponge rounds of the shaped inputs.

* **The shapes.** `QueryShape parameter seed prf m t`: the query `t` is a tweakable hash at the
  parameter whose payload is a whole number of `n`-byte digests or a digest and a 4-byte counter
  (`tweakable`), a digest call at the parameter (`digest`), the randomizer call of a message of
  `m` at `SK.prf` and the parameter (`randomizer`), or a seed derivation at the parameter and
  the seed at a domain other than the key derivation (`derivation`). The key derivation itself,
  at `keyTag`, is not a shape: key generation makes it first, before it knows the parameter
  (`queries_keygenFromSeed`).
* **The shaped computations.** `Shaped impl shape computation`: every query of a computation
  under a deterministic implementation has the shape. The closure lemmas `shaped_pure`,
  `shaped_bind` (the continuation at every value), `shaped_bind_of_run` (the continuation at
  the value the implementation returns), `shaped_map`, `shaped_ite`, `shaped_dite`,
  `shaped_sequenceFin`, `shaped_sequenceDep`, `shaped_sequenceLayers`, and the two primitives
  `shaped_oracleHash`, `shaped_deriveSecrets`.
* **The honest algorithms are shaped.** `L.ShapedQueries computation`: shaped at the answering
  `L`'s parameter, seed and `SK.prf` (`Quantum/HonestValues.lean`). One lemma per seeded
  algorithm, in the order of `Quantum/HonestValues.lean`: `shaped_otsSecrets`, `shaped_chainWalk`,
  …, `shaped_keygenRest` (the rest of key generation after the key derivation, at any `SK.prf`),
  `shaped_keygenFromSeed_of_ne` (every query of key generation but the key derivation), …,
  **`shaped_sign`** (at the message signed, which is the only randomizer call). The lengths that
  the tweakable shape asks for are those of the scheme's payloads (`length_keyMessage`: what a
  WOTS+C key signs is one digest, so the encoding's payload is a digest and a counter).
* **The shapes decide the parsers.** `QueryShape.randomizerOf_eq_none`,
  `QueryShape.derivationOf_eq_none`: a shaped Keccak-256 call that is no randomizer call has
  neither the length of a randomizer call nor of a derivation (the payload lengths `88` and `32`
  are no multiples of `n = 18`, nor `n + 4`); `QueryShape.derivationOf_eq_some`: a shaped SHAKE256
  call names its domain.
* **The bridges.** `goodQuery_of_queryShape`: a shaped query is good when its Keccak-256 rounds
  avoid the hidden positions (a shaped SHAKE256 call is an honest derivation);
  `lazyGoodQuery_of_queryShape`: a shaped query is lazily good when its Keccak-256 rounds avoid
  the hidden positions and the randomizer positions of the messages and its tail avoids the
  `SK.prf`-keyed cells. What remains for the counting slices is the bad fraction of these round
  conditions over the shaped inputs.

**Status.** This file states no security bound; it is deterministic bookkeeping of the honest
party. The counting of the round conditions is not here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)
open leanSphincs.Concrete (rootTree rootPayload nodePayload leafPayload rootsPayload treeIndexAt
  leafIndexAt childTree leafOfNat)

namespace leanSphincs.Quantum

universe u v

/-! ## The shaped computations -/

section shaped

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

/-- **A shaped computation**: every query it makes under the implementation has the shape. -/
def Shaped (impl : QueryImpl spec Id) (shape : ι → Prop) {α : Type v}
    (computation : OracleComp spec α) : Prop :=
  ∀ t ∈ queries impl computation, shape t

variable {impl : QueryImpl spec Id} {shape : ι → Prop}

theorem shaped_pure {α : Type v} (value : α) : Shaped impl shape (pure value : OracleComp spec α) :=
  fun _ h ↦ absurd h List.not_mem_nil

theorem shaped_query_bind {α : Type v} {t : ι} (ht : shape t)
    {continuation : spec.Range t → OracleComp spec α}
    (h : ∀ value, Shaped impl shape (continuation value)) :
    Shaped impl shape (liftM (spec.query t) >>= continuation) := by
  intro t' ht'
  rw [queries_query_bind, List.mem_cons] at ht'
  rcases ht' with rfl | ht'
  · exact ht
  · exact h _ t' ht'

/-- The continuation at the value the implementation returns. -/
theorem shaped_bind_of_run {α β : Type v} {computation : OracleComp spec α}
    {continuation : α → OracleComp spec β} (h : Shaped impl shape computation)
    (h' : Shaped impl shape (continuation (simulateQ impl computation).run)) :
    Shaped impl shape (computation >>= continuation) := by
  intro t ht
  rw [queries_bind, List.mem_append] at ht
  rcases ht with ht | ht
  · exact h t ht
  · exact h' t ht

theorem shaped_bind {α β : Type v} {computation : OracleComp spec α}
    {continuation : α → OracleComp spec β} (h : Shaped impl shape computation)
    (h' : ∀ value, Shaped impl shape (continuation value)) :
    Shaped impl shape (computation >>= continuation) :=
  shaped_bind_of_run h (h' _)

theorem shaped_map {α β : Type v} (function : α → β) {computation : OracleComp spec α}
    (h : Shaped impl shape computation) : Shaped impl shape (function <$> computation) := by
  intro t ht
  rw [queries_map] at ht
  exact h t ht

theorem shaped_ite {α : Type v} (condition : Prop) [Decidable condition]
    {computation computation' : OracleComp spec α} (h : condition → Shaped impl shape computation)
    (h' : ¬ condition → Shaped impl shape computation') :
    Shaped impl shape (if condition then computation else computation') := by
  split_ifs with hcondition
  · exact h hcondition
  · exact h' hcondition

theorem shaped_dite {α : Type v} (condition : Prop) [Decidable condition]
    {computation : condition → OracleComp spec α} {computation' : ¬ condition → OracleComp spec α}
    (h : ∀ hcondition, Shaped impl shape (computation hcondition))
    (h' : ∀ hcondition, Shaped impl shape (computation' hcondition)) :
    Shaped impl shape (if hcondition : condition then computation hcondition
      else computation' hcondition) := by
  split_ifs with hcondition
  · exact h hcondition
  · exact h' hcondition

end shaped

variable [Params]

section primitives

variable {impl : QueryImpl SchemeHashSpec Id} {shape : SchemeHashSpec.Domain → Prop}

/-- A Keccak-256 call of the scheme is the one query of its input. -/
theorem queries_oracleHash (impl : QueryImpl SchemeHashSpec Id) (input : HashInput) :
    queries impl (Concrete.oracleHash input : OracleComp SchemeHashSpec HashOutput) =
      [.inl input] :=
  rfl

/-- A SHAKE256 derivation of the scheme is the one query of its input and its read. -/
theorem queries_deriveSecrets (impl : QueryImpl SchemeHashSpec Id) (read : ShakeRead)
    (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    queries impl
        (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) =
      [.inr (keygenHashInput parameter domain seed, read)] :=
  rfl

theorem shaped_oracleHash {input : HashInput} (h : shape (.inl input)) :
    Shaped impl shape (Concrete.oracleHash input : OracleComp SchemeHashSpec HashOutput) := by
  intro t ht
  rw [queries_oracleHash, List.mem_singleton] at ht
  exact ht ▸ h

theorem shaped_deriveSecrets {read : ShakeRead} {parameter : PublicParameter}
    {domain : KeygenDomain} {seed : MasterSeed}
    (h : shape (.inr (keygenHashInput parameter domain seed, read))) :
    Shaped impl shape
      (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) := by
  intro t ht
  rw [queries_deriveSecrets, List.mem_singleton] at ht
  exact ht ▸ h

theorem shaped_tweakableHash {parameter : PublicParameter} {domain : HashDomain}
    {payload : HashInput} (h : shape (.inl (tweakableHashInput parameter domain payload))) :
    Shaped impl shape
      (Concrete.tweakableHash parameter domain payload : OracleComp SchemeHashSpec Digest) :=
  shaped_bind (shaped_oracleHash h) fun _ ↦ shaped_pure _

theorem shaped_sequenceFin {α : Type} :
    ∀ {n : ℕ} {computation : Fin n → OracleComp SchemeHashSpec α},
      (∀ i, Shaped impl shape (computation i)) →
        Shaped impl shape (Concrete.sequenceFin computation)
  | 0, _, _ => shaped_pure _
  | n + 1, computation, h => by
    simp only [Concrete.sequenceFin]
    exact shaped_bind (h 0) fun _ ↦
      shaped_bind (shaped_sequenceFin fun i : Fin n ↦ h i.succ) fun _ ↦ shaped_pure _

theorem shaped_sequenceDep :
    ∀ {n : ℕ} {α : Fin n → Type}
      {computation : (i : Fin n) → OracleComp SchemeHashSpec (Option (α i))},
      (∀ i, Shaped impl shape (computation i)) →
        Shaped impl shape (Concrete.sequenceDep computation)
  | 0, _, _, _ => shaped_pure _
  | n + 1, α, computation, h => by
    simp only [Concrete.sequenceDep]
    refine shaped_bind (h 0) fun head ↦ ?_
    cases head with
    | none => exact shaped_pure _
    | some head =>
      refine shaped_bind (shaped_sequenceDep fun i ↦ h i.succ) fun tail ↦ ?_
      cases tail <;> exact shaped_pure _

theorem shaped_sequenceLayers {α : Layer → Type}
    {computation : (lay : Layer) → OracleComp SchemeHashSpec (Option (α lay))}
    (h : ∀ lay, Shaped impl shape (computation lay)) :
    Shaped impl shape (Concrete.sequenceLayers computation) :=
  shaped_sequenceDep h

end primitives

/-! ## The reachability of the honest derivations -/

section reachable

theorem landed_iff (index : Index) : Landed index ↔ index.val < 2 ^ subtreeHeight :=
  Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)

/-- The trees of a layer on the paths of the landed indices are the first `2^treeBits lay`. -/
theorem treeIndexAt_lt_of_landed {index : Index} (hland : Landed index) (lay : Layer) :
    (treeIndexAt index lay).val < 2 ^ treeBits lay := by
  rw [landed_iff] at hland
  show index.val / 2 ^ (heightBelow lay + layerHeight lay) < 2 ^ treeBits lay
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
  refine hland.trans_le (Nat.pow_le_pow_right (by decide) ?_)
  rw [treeBits]
  omega

/-- **The one-time key on the path of a landed index at a layer is reachable.** -/
theorem reachable_ots_of_landed {index : Index} (hland : Landed index) (lay : Layer) :
    Reachable (.ots lay (treeIndexAt index lay) (leafIndexAt index lay)) :=
  ⟨treeIndexAt_lt_of_landed hland lay, Completeness.kept_leafIndexAt index hland lay⟩

theorem rootTree_lt_treeBits (lay : Layer) : rootTree.val < 2 ^ treeBits lay :=
  Nat.two_pow_pos _

/-- A node index below the kept height is a kept leaf. -/
theorem kept_leafOfNat_of_lt (lay : Layer) {j : ℕ} (hj : j < 2 ^ keptHeight lay) :
    Kept lay (leafOfNat j) := by
  have hle : j < 2 ^ maxLayerHeight := hj.trans_le (Nat.pow_le_pow_right (by decide)
    ((Completeness.keptHeight_le lay).trans (layerHeight_le lay)))
  show j % 2 ^ maxLayerHeight / 2 ^ keptHeight lay = 0
  rw [Nat.mod_eq_of_lt hle]
  exact Nat.div_eq_of_lt hj

/-- **The tree below a kept leaf of a tree of the kept subtree lies in the kept subtree**: its
index is below `2^(subtreeHeight - heightBelow lay)`. -/
theorem childTree_lt {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    (childTree lay tree leaf).val < 2 ^ (subtreeHeight - heightBelow lay) := by
  have hleaf : leaf.val < 2 ^ keptHeight lay :=
    (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 hkept
  have htotal : 2 ^ (subtreeHeight - heightBelow lay) ≤ 2 ^ totalHeight :=
    Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans Params.subtreeHeight_le)
  show (tree.val * 2 ^ layerHeight lay + leaf.val) % 2 ^ totalHeight < _
  by_cases htop : lay.val = 0
  · have hl : lay = topLayer := Fin.ext htop
    subst hl
    have htb : treeBits topLayer = 0 := by
      rw [treeBits]
      have h1 := Completeness.maxLayerHeight_add
      have h2 := Completeness.layerHeight_top
      have h3 := Params.subtreeHeight_le
      omega
    rw [htb, pow_zero] at htree
    have hzero : tree.val = 0 := by omega
    rw [Completeness.keptHeight_top] at hleaf
    rw [hzero, Nat.zero_mul, Nat.zero_add,
      Nat.mod_eq_of_lt (hleaf.trans_le htotal)]
    exact hleaf
  · rw [Completeness.keptHeight_of_ne_top lay htop] at hleaf
    have hsum : heightBelow lay + layerHeight lay ≤ subtreeHeight := by
      rw [Completeness.layerHeight_of_ne_top lay htop, heightBelow, ← Nat.mul_succ]
      have hle := Completeness.heightBelow_le_subtree
      rw [Completeness.heightBelow_top] at hle
      refine le_trans (Nat.mul_le_mul_left _ ?_) hle
      have := lay.isLt
      omega
    have hbits : treeBits lay + layerHeight lay = subtreeHeight - heightBelow lay := by
      rw [treeBits]
      omega
    have hlt : tree.val * 2 ^ layerHeight lay + leaf.val <
        2 ^ (subtreeHeight - heightBelow lay) := by
      calc tree.val * 2 ^ layerHeight lay + leaf.val
          < (tree.val + 1) * 2 ^ layerHeight lay := by rw [Nat.succ_mul]; omega
        _ ≤ 2 ^ treeBits lay * 2 ^ layerHeight lay := Nat.mul_le_mul_right _ htree
        _ = 2 ^ (subtreeHeight - heightBelow lay) := by rw [← pow_add, hbits]
    rw [Nat.mod_eq_of_lt (hlt.trans_le htotal)]
    exact hlt

/-- The tree below a kept leaf, at the layer below, is a tree of the kept subtree. -/
theorem childTree_lt_treeBits {lay : Layer} (hbelow : lay.val + 1 < numLayers)
    {tree : TreeIndex} {leaf : LeafIndex} (htree : tree.val < 2 ^ treeBits lay)
    (hkept : Kept lay leaf) :
    (childTree lay tree leaf).val < 2 ^ treeBits ⟨lay.val + 1, hbelow⟩ := by
  rw [treeBits, Nat.sub_sub, Completeness.heightBelow_succ lay hbelow]
  exact childTree_lt htree hkept

/-- The instance below a kept leaf of the bottom layer is landed. -/
theorem landed_childTree_bottom {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits bottomLayer) (hkept : Kept bottomLayer leaf) :
    Landed (childTree bottomLayer tree leaf) := by
  rw [landed_iff]
  have h := childTree_lt htree hkept
  have hb : heightBelow bottomLayer = 0 := by simp [heightBelow, bottomLayer]
  rwa [hb, Nat.sub_zero] at h

theorem eq_bottomLayer_of_not_lt (lay : Layer) (h : ¬ lay.val + 1 < numLayers) :
    lay = bottomLayer := by
  refine Fin.ext ?_
  show lay.val = numLayers - 1
  have := lay.isLt
  omega

end reachable

/-! ## The shapes of the honest queries -/

/-- **The shapes of the honest queries** at a parameter, a seed, `SK.prf` and a set of messages:
a tweakable hash at the parameter whose payload is a whole number of digests, or a digest and a
4-byte counter; a digest call at the parameter; the randomizer call of a message of the set; a
seed derivation at the parameter and the seed, at a reachable domain other than the key
derivation. -/
inductive QueryShape (parameter : PublicParameter) (seed : MasterSeed) (prf : HashOutput)
    (m : Finset Message) : SchemeHashSpec.Domain → Prop
  | tweakable (domain : HashDomain) (payload : HashInput)
      (hlength : payload.length % hashBytes = 0 ∨ payload.length = hashBytes + 4) :
      QueryShape parameter seed prf m (.inl (tweakableHashInput parameter domain payload))
  | digest (root : Digest) (message : Message) (randomness : Randomness) :
      QueryShape parameter seed prf m (.inl (messageDigestInput parameter root message randomness))
  | randomizer (message : Message) (hmessage : message ∈ m) :
      QueryShape parameter seed prf m (.inl (randomizerHashInput prf parameter message))
  | derivation (read : ShakeRead) (domain : KeygenDomain) (hdomain : domain ≠ .keys)
      (hreach : Reachable domain) :
      QueryShape parameter seed prf m (.inr (keygenHashInput parameter domain seed, read))

/-- A shape at a set of messages is one at a larger set. -/
theorem QueryShape.mono {parameter : PublicParameter} {seed : MasterSeed} {prf : HashOutput}
    {m m' : Finset Message} (hm : m ⊆ m') {t : SchemeHashSpec.Domain}
    (h : QueryShape parameter seed prf m t) : QueryShape parameter seed prf m' t := by
  cases h with
  | tweakable domain payload hlength => exact .tweakable domain payload hlength
  | digest root message randomness => exact .digest root message randomness
  | randomizer message hmessage => exact .randomizer message (hm hmessage)
  | derivation read domain hdomain hreach => exact .derivation read domain hdomain hreach

/-- The payload of a digest. -/
theorem length_mod_of_digest (digest : Digest) :
    (bytesLE hashBytes digest).length % hashBytes = 0 ∨
      (bytesLE hashBytes digest).length = hashBytes + 4 :=
  Or.inl (by rw [length_bytesLE_digest]; exact Nat.mod_self _)

theorem length_mod_nodePayload (left right : Digest) :
    (nodePayload left right).length % hashBytes = 0 ∨
      (nodePayload left right).length = hashBytes + 4 :=
  Or.inl (by rw [SeededHashes.length_nodePayload]; exact Nat.mul_mod_left _ _)

theorem length_mod_leafPayload (endpoints : ChainIndex → Digest) :
    (leafPayload endpoints).length % hashBytes = 0 ∨
      (leafPayload endpoints).length = hashBytes + 4 :=
  Or.inl (by rw [SeededHashes.length_leafPayload]; exact Nat.mul_mod_left _ _)

theorem length_mod_rootsPayload (roots : FTree → Digest) :
    (rootsPayload roots).length % hashBytes = 0 ∨
      (rootsPayload roots).length = hashBytes + 4 :=
  Or.inl (by rw [SeededHashes.length_rootsPayload]; exact Nat.mul_mod_left _ _)

theorem length_bytesBE_counter (counter : Counter) : (bytesBE 4 counter).length = 4 :=
  bytesBE_length 4 counter

/-- The payload of an encoding: a message of one digest and a counter. -/
theorem length_mod_encoding {message : HashInput} (hmessage : message.length = hashBytes)
    (counter : Counter) :
    (message ++ bytesBE 4 counter).length % hashBytes = 0 ∨
      (message ++ bytesBE 4 counter).length = hashBytes + 4 :=
  Or.inr (by rw [List.length_append, hmessage, length_bytesBE_counter])

/-! ## The honest algorithms are shaped -/

namespace SeededHashes

variable (L : SeededHashes) (m : Finset Message)

/-- **The queries of a computation against an answering are shaped** at the answering's
parameter, seed and `SK.prf`, and at a set of messages. -/
abbrev ShapedQueries {α : Type} (computation : OracleComp SchemeHashSpec α) : Prop :=
  Shaped L.hashes (QueryShape L.parameter L.seed L.prf m) computation

theorem shaped_otsSecrets (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hreach : Reachable (.ots lay tree leaf)) :
    L.ShapedQueries m
      (Seeded.otsSecrets L.parameter lay tree leaf L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.otsSecrets]
  exact shaped_bind (shaped_deriveSecrets (.derivation _ _ nofun hreach)) fun _ ↦ shaped_pure _

theorem shaped_chainWalk (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) :
    ∀ (start steps : ℕ) (value : Digest),
      L.ShapedQueries m (Concrete.chainWalk L.parameter lay tree leaf chain start steps value :
        OracleComp SchemeHashSpec Digest)
  | _, 0, _ => shaped_pure _
  | start, steps + 1, value => by
    simp only [Concrete.chainWalk]
    refine shaped_bind (shaped_chainWalk lay tree leaf chain start steps value) fun previous ↦ ?_
    exact shaped_dite _ (fun _ ↦ shaped_tweakableHash (.tweakable _ _ (length_mod_of_digest _)))
      fun _ ↦ shaped_pure _

theorem shaped_oneTimePublicKey (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hreach : Reachable (.ots lay tree leaf)) :
    L.ShapedQueries m (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.oneTimePublicKey]
  exact shaped_bind (L.shaped_otsSecrets m lay tree leaf hreach) fun _ ↦
    shaped_sequenceFin fun _ ↦ L.shaped_chainWalk m lay tree leaf _ _ _ _

theorem shaped_encode (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) {message : HashInput}
    (hmessage : message.length = hashBytes) (counter : Counter) :
    L.ShapedQueries m (Concrete.encode L.parameter lay tree leaf message counter :
      OracleComp SchemeHashSpec _) := by
  simp only [Concrete.encode]
  exact shaped_bind (shaped_oracleHash (.tweakable _ _ (length_mod_encoding hmessage counter)))
    fun _ ↦ shaped_pure _

theorem shaped_otsSignFrom (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hreach : Reachable (.ots lay tree leaf)) {message : HashInput}
    (hmessage : message.length = hashBytes) :
    ∀ attempts counter : ℕ,
      L.ShapedQueries m
        (Seeded.otsSignFrom L.parameter lay tree leaf L.seed message attempts counter :
          OracleComp SchemeHashSpec _)
  | 0, _ => shaped_pure _
  | attempts + 1, counter => by
    simp only [Seeded.otsSignFrom]
    refine shaped_bind (L.shaped_encode m lay tree leaf hmessage _) fun encoding ↦ ?_
    cases encoding with
    | none => exact shaped_otsSignFrom lay tree leaf hreach hmessage attempts (counter + 1)
    | some encoding =>
      exact shaped_bind (L.shaped_otsSecrets m lay tree leaf hreach) fun _ ↦
        shaped_bind (shaped_sequenceFin fun _ ↦ L.shaped_chainWalk m lay tree leaf _ _ _ _)
          fun _ ↦ shaped_pure _

theorem shaped_otsSign (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hreach : Reachable (.ots lay tree leaf)) {message : HashInput}
    (hmessage : message.length = hashBytes) :
    L.ShapedQueries m (Seeded.otsSign L.parameter lay tree leaf L.seed message :
      OracleComp SchemeHashSpec _) :=
  L.shaped_otsSignFrom m lay tree leaf hreach hmessage _ _

/-- **A tree of the kept subtree is shaped**: its leaves `nodeIdx · 2^level + j` must be kept. -/
theorem shaped_treeNode (lay : Layer) (tree : TreeIndex) (htree : tree.val < 2 ^ treeBits lay) :
    ∀ level nodeIdx : ℕ, (∀ j < 2 ^ level, Kept lay (leafOfNat (nodeIdx * 2 ^ level + j))) →
      L.ShapedQueries m (Seeded.treeNode L.parameter lay tree L.seed level nodeIdx :
        OracleComp SchemeHashSpec _)
  | 0, nodeIdx, hkept => by
    simp only [Seeded.treeNode]
    have hreach : Reachable (.ots lay tree (leafOfNat nodeIdx)) := ⟨htree, by
      have h := hkept 0 (by rw [pow_zero]; exact Nat.one_pos)
      rwa [pow_zero, Nat.mul_one, Nat.add_zero] at h⟩
    exact shaped_bind (L.shaped_oneTimePublicKey m lay tree _ hreach) fun _ ↦
      shaped_tweakableHash (.tweakable _ _ (length_mod_leafPayload _))
  | level + 1, nodeIdx, hkept => by
    simp only [Seeded.treeNode]
    have hleft : ∀ j < 2 ^ level, Kept lay (leafOfNat (2 * nodeIdx * 2 ^ level + j)) :=
      fun j hj ↦ by
        have h := hkept j (by rw [pow_succ]; omega)
        rwa [show nodeIdx * 2 ^ (level + 1) + j = 2 * nodeIdx * 2 ^ level + j by
          rw [pow_succ]; ring] at h
    have hright : ∀ j < 2 ^ level, Kept lay (leafOfNat ((2 * nodeIdx + 1) * 2 ^ level + j)) :=
      fun j hj ↦ by
        have h := hkept (2 ^ level + j) (by rw [pow_succ]; omega)
        rwa [show nodeIdx * 2 ^ (level + 1) + (2 ^ level + j) =
          (2 * nodeIdx + 1) * 2 ^ level + j by rw [pow_succ]; ring] at h
    exact shaped_bind (shaped_treeNode lay tree htree level (2 * nodeIdx) hleft) fun _ ↦
      shaped_bind (shaped_treeNode lay tree htree level (2 * nodeIdx + 1) hright) fun _ ↦
        shaped_tweakableHash (.tweakable _ _ (length_mod_nodePayload _ _))

theorem shaped_treeNodes (lay : Layer) (tree : TreeIndex) (htree : tree.val < 2 ^ treeBits lay) :
    ∀ level nodeIdx : ℕ, (∀ j < 2 ^ level, Kept lay (leafOfNat (nodeIdx * 2 ^ level + j))) →
      L.ShapedQueries m (Seeded.treeNodes L.parameter lay tree L.seed level nodeIdx :
        OracleComp SchemeHashSpec _)
  | 0, nodeIdx, hkept => by
    simp only [Seeded.treeNodes]
    have hreach : Reachable (.ots lay tree (leafOfNat nodeIdx)) := ⟨htree, by
      have h := hkept 0 (by rw [pow_zero]; exact Nat.one_pos)
      rwa [pow_zero, Nat.mul_one, Nat.add_zero] at h⟩
    exact shaped_bind (L.shaped_oneTimePublicKey m lay tree _ hreach) fun _ ↦
      shaped_bind (shaped_tweakableHash (.tweakable _ _ (length_mod_leafPayload _))) fun _ ↦
        shaped_pure _
  | level + 1, nodeIdx, hkept => by
    simp only [Seeded.treeNodes]
    have hleft : ∀ j < 2 ^ level, Kept lay (leafOfNat (2 * nodeIdx * 2 ^ level + j)) :=
      fun j hj ↦ by
        have h := hkept j (by rw [pow_succ]; omega)
        rwa [show nodeIdx * 2 ^ (level + 1) + j = 2 * nodeIdx * 2 ^ level + j by
          rw [pow_succ]; ring] at h
    have hright : ∀ j < 2 ^ level, Kept lay (leafOfNat ((2 * nodeIdx + 1) * 2 ^ level + j)) :=
      fun j hj ↦ by
        have h := hkept (2 ^ level + j) (by rw [pow_succ]; omega)
        rwa [show nodeIdx * 2 ^ (level + 1) + (2 ^ level + j) =
          (2 * nodeIdx + 1) * 2 ^ level + j by rw [pow_succ]; ring] at h
    exact shaped_bind (shaped_treeNodes lay tree htree level (2 * nodeIdx) hleft) fun _ ↦
      shaped_bind (shaped_treeNodes lay tree htree level (2 * nodeIdx + 1) hright) fun _ ↦
        shaped_bind (shaped_tweakableHash (.tweakable _ _ (length_mod_nodePayload _ _))) fun _ ↦
          shaped_pure _

theorem shaped_surrogates (lay : Layer) :
    L.ShapedQueries m (Seeded.surrogates L.parameter L.seed lay : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.surrogates]
  exact shaped_ite _
    (fun _ ↦ shaped_bind (shaped_deriveSecrets (.derivation _ _ nofun reachable_surrogates))
      fun _ ↦ shaped_pure _)
    fun _ ↦ shaped_pure _

theorem shaped_spineNode (lay : Layer) (tree : TreeIndex) (sibling : ℕ → Digest)
    (keptRoot : Digest) :
    ∀ steps : ℕ,
      L.ShapedQueries m (Seeded.spineNode L.parameter lay tree sibling keptRoot steps :
        OracleComp SchemeHashSpec _)
  | 0 => shaped_pure _
  | steps + 1 => by
    simp only [Seeded.spineNode]
    exact shaped_bind (shaped_spineNode lay tree sibling keptRoot steps) fun _ ↦
      shaped_tweakableHash (.tweakable _ _ (length_mod_nodePayload _ _))

/-- The leaves of a kept tree, counted from node `0`. -/
theorem kept_of_forall_lt (lay : Layer) (hkept : ∀ j < 2 ^ keptHeight lay, Kept lay (leafOfNat j)) :
    ∀ j < 2 ^ keptHeight lay, Kept lay (leafOfNat (0 * 2 ^ keptHeight lay + j)) := by
  intro j hj
  rw [Nat.zero_mul, Nat.zero_add]
  exact hkept j hj

theorem shaped_treeRoot (lay : Layer) (tree : TreeIndex) (htree : tree.val < 2 ^ treeBits lay)
    (hkept : ∀ j < 2 ^ keptHeight lay, Kept lay (leafOfNat j)) :
    L.ShapedQueries m
      (Seeded.treeRoot L.parameter lay tree L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treeRoot]
  exact shaped_bind (L.shaped_surrogates m lay) fun _ ↦
    shaped_bind (L.shaped_treeNode m lay tree htree _ 0 (kept_of_forall_lt lay hkept)) fun _ ↦
      L.shaped_spineNode m lay tree _ _ _

theorem shaped_treePath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    L.ShapedQueries m
      (Seeded.treePath L.parameter lay tree L.seed leaf : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treePath]
  refine shaped_bind (L.shaped_surrogates m lay) fun _ ↦
    shaped_sequenceFin fun level ↦ shaped_ite _ (fun hlevel ↦ ?_) fun _ ↦ shaped_pure _
  refine L.shaped_treeNode m lay tree htree level.val _ fun j hj ↦ ?_
  refine kept_leafOfNat_of_lt lay ?_
  have hx : Nat.xor (leaf.val / 2 ^ level.val) 1 < 2 ^ (keptHeight lay - level.val) := by
    have h0 : 0 < keptHeight lay - level.val := by omega
    have hdiv : leaf.val / 2 ^ level.val / 2 ^ (keptHeight lay - level.val) = 0 := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hlevel.le]
      exact hkept
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 (Completeness.xor_one_div _ _ h0 hdiv)
  calc Nat.xor (leaf.val / 2 ^ level.val) 1 * 2 ^ level.val + j
      < (Nat.xor (leaf.val / 2 ^ level.val) 1 + 1) * 2 ^ level.val := by rw [Nat.succ_mul]; omega
    _ ≤ 2 ^ (keptHeight lay - level.val) * 2 ^ level.val := Nat.mul_le_mul_right _ hx
    _ = 2 ^ keptHeight lay := by rw [← pow_add, Nat.sub_add_cancel hlevel.le]

theorem shaped_layerPath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    L.ShapedQueries m
      (Seeded.layerPath L.secretKey lay tree leaf : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.layerPath]
  exact shaped_ite _ (fun _ ↦ shaped_pure _) fun _ ↦ L.shaped_treePath m lay tree leaf htree hkept

/-- **The rest of key generation is shaped**, at any `SK.prf` stored: the kept part of the top
tree is made of kept leaves. -/
theorem shaped_keygenRest (prf : HashOutput) :
    L.ShapedQueries m (keygenRest L.parameter L.seed prf) := by
  simp only [keygenRest]
  exact shaped_bind (L.shaped_surrogates m topLayer) fun _ ↦
    shaped_bind (L.shaped_treeNodes m topLayer rootTree (rootTree_lt_treeBits _) _ 0
      (kept_of_forall_lt topLayer fun j hj ↦ kept_leafOfNat_of_lt _ hj)) fun _ ↦
      shaped_bind (L.shaped_spineNode m topLayer rootTree _ _ _) fun _ ↦ shaped_pure _

/-- **The queries of key generation**: the key derivation, then those of the rest at the
parameter and `SK.prf` the implementation derives. -/
theorem queries_keygenFromSeed (impl : QueryImpl SchemeHashSpec Id) (seed : MasterSeed) :
    queries impl (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _) =
      .inr (keygenHashInput keyTag .keys seed, .keys) ::
        queries impl (keygenRest
          (keyParameter (impl (.inr (keygenHashInput keyTag .keys seed, .keys))).run) seed
          (keyPrf (impl (.inr (keygenHashInput keyTag .keys seed, .keys))).run)) := by
  rw [keygenFromSeed_eq, queries_bind]
  rfl

/-- **Every query of key generation but the key derivation is shaped.** -/
theorem shaped_keygenFromSeed_of_ne {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _))
    (hkeys : t ≠ .inr (keygenHashInput keyTag .keys L.seed, .keys)) :
    QueryShape L.parameter L.seed L.prf m t := by
  rw [queries_keygenFromSeed, List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact absurd rfl hkeys
  · exact L.shaped_keygenRest m _ t ht

theorem shaped_forsSecrets (index : Index) (hland : Landed index) (κ : FTree) :
    L.ShapedQueries m
      (Seeded.forsSecrets L.parameter index κ L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsSecrets]
  exact shaped_bind (shaped_deriveSecrets (.derivation _ _ nofun hland)) fun _ ↦ shaped_pure _

theorem shaped_forsNode (index : Index) (κ : FTree) (secrets : FLeaf → Digest) :
    ∀ level node : ℕ,
      L.ShapedQueries m (Seeded.forsNode L.parameter index κ secrets level node :
        OracleComp SchemeHashSpec _)
  | 0, node => by
    simp only [Seeded.forsNode]
    exact shaped_tweakableHash (.tweakable _ _ (length_mod_of_digest _))
  | level + 1, node => by
    simp only [Seeded.forsNode]
    exact shaped_bind (shaped_forsNode index κ secrets level (2 * node)) fun _ ↦
      shaped_bind (shaped_forsNode index κ secrets level (2 * node + 1)) fun _ ↦
        shaped_dite _ (fun _ ↦ shaped_tweakableHash (.tweakable _ _ (length_mod_nodePayload _ _)))
          fun _ ↦ shaped_pure _

theorem shaped_forsRoot (index : Index) (hland : Landed index) (κ : FTree) :
    L.ShapedQueries m
      (Seeded.forsRoot L.parameter index κ L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsRoot]
  exact shaped_bind (L.shaped_forsSecrets m index hland κ) fun _ ↦
    L.shaped_forsNode m index κ _ _ _

theorem shaped_forsKey (index : Index) (hland : Landed index) :
    L.ShapedQueries m (Seeded.forsKey L.parameter index L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsKey]
  exact shaped_bind (shaped_sequenceFin fun κ ↦ L.shaped_forsRoot m index hland κ) fun _ ↦
    shaped_tweakableHash (.tweakable _ _ (length_mod_rootsPayload _))

theorem shaped_treeOpen (index : Index) (hland : Landed index) (κ : FTree) (leaf : FLeaf) :
    L.ShapedQueries m
      (Seeded.treeOpen L.parameter index κ leaf L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treeOpen]
  exact shaped_bind (L.shaped_forsSecrets m index hland κ) fun _ ↦
    shaped_bind (shaped_sequenceFin fun _ ↦ L.shaped_forsNode m index κ _ _ _) fun _ ↦
      shaped_pure _

theorem shaped_forsOpen (index : Index) (hland : Landed index) (leaves : FTree → FLeaf) :
    L.ShapedQueries m
      (Seeded.forsOpen L.parameter index leaves L.seed : OracleComp SchemeHashSpec _) :=
  shaped_sequenceFin fun κ ↦ L.shaped_treeOpen m index hland κ (leaves κ)

/-- The randomizer call is shaped when its message is one of the set. -/
theorem shaped_deriveRandomizer {message : Message} (hmessage : message ∈ m) :
    L.ShapedQueries m
      (deriveRandomizer L.prf L.parameter message : OracleComp SchemeHashSpec _) := by
  simp only [deriveRandomizer]
  exact shaped_bind (shaped_oracleHash (.randomizer message hmessage)) fun _ ↦ shaped_pure _

theorem shaped_messageDigestCall (root : Digest) (message : Message) (randomness : Randomness) :
    L.ShapedQueries m (Concrete.messageDigestCall L.parameter root message randomness :
      OracleComp SchemeHashSpec _) :=
  shaped_oracleHash (QueryShape.digest root message randomness)

theorem shaped_messageDigest (root : Digest) (message : Message) (randomness : Randomness) :
    L.ShapedQueries m (Concrete.messageDigest L.parameter root message randomness :
      OracleComp SchemeHashSpec _) := by
  simp only [Concrete.messageDigest]
  exact shaped_bind
    (shaped_sequenceFin fun _ ↦ L.shaped_messageDigestCall m root message randomness)
    fun _ ↦ shaped_pure _

theorem shaped_signAttempt (message : Message) (randomness : Randomness) :
    L.ShapedQueries m
      (Seeded.signAttempt L.secretKey message randomness : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.signAttempt]
  exact shaped_bind (L.shaped_messageDigestCall m L.root message randomness) fun _ ↦
    shaped_ite _ (fun _ ↦ shaped_pure _) fun _ ↦ shaped_pure _

theorem shaped_signDigestLoop (message : Message) :
    ∀ (attempts : ℕ) (randomness : Randomness),
      L.ShapedQueries m (Seeded.signDigestLoop L.secretKey message attempts randomness :
        OracleComp SchemeHashSpec _)
  | 0, _ => shaped_pure _
  | attempts + 1, randomness => by
    simp only [Seeded.signDigestLoop]
    refine shaped_bind (L.shaped_signAttempt m message randomness) fun attempt ↦ ?_
    cases attempt with
    | none => exact shaped_signDigestLoop message attempts (randomness + 1)
    | some index => exact shaped_pure _

/-- **What a key of the kept subtree signs is shaped**: the tree below a kept leaf is in the
kept subtree, and the instance below a kept leaf of the bottom layer is landed. -/
theorem shaped_keyMessage (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    L.ShapedQueries m
      (Seeded.keyMessage L.parameter L.seed lay tree leaf : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.keyMessage]
  refine shaped_dite _ (fun hbelow ↦ ?_) fun hbelow ↦ ?_
  · refine shaped_bind (L.shaped_treeRoot m _ _ (childTree_lt_treeBits hbelow htree hkept)
      fun j hj ↦ kept_leafOfNat_of_lt _ hj) fun _ ↦ shaped_pure _
  · have hl := eq_bottomLayer_of_not_lt lay hbelow
    subst hl
    exact shaped_bind (L.shaped_forsKey m _ (landed_childTree_bottom htree hkept)) fun _ ↦
      shaped_pure _

theorem shaped_layerMessage (index : Index) (hland : Landed index) (lay : Layer) :
    L.ShapedQueries m
      (Seeded.layerMessage L.secretKey index lay : OracleComp SchemeHashSpec _) :=
  L.shaped_keyMessage m lay _ _ (treeIndexAt_lt_of_landed hland lay)
    (Completeness.kept_leafIndexAt index hland lay)

/-- What a WOTS+C key signs is one digest. -/
theorem length_keyMessage (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    (L.keyMessage lay tree leaf).length = hashBytes := by
  unfold keyMessage
  split
  · exact length_bytesLE_digest _
  · exact length_bytesLE_digest _

theorem length_layerMessage (index : Index) (lay : Layer) :
    (L.layerMessage index lay).length = hashBytes :=
  L.length_keyMessage lay _ _

theorem shaped_signLayer (index : Index) (hland : Landed index) (lay : Layer) :
    L.ShapedQueries m
      (Seeded.signLayer L.secretKey index lay : OracleComp SchemeHashSpec _) := by
  have hmessage :
      (L.run (Seeded.layerMessage L.secretKey index lay : OracleComp SchemeHashSpec _)).length =
        hashBytes := by
    rw [run_layerMessage]
    exact L.length_layerMessage index lay
  simp only [Seeded.signLayer]
  refine shaped_bind_of_run (L.shaped_layerMessage m index hland lay) ?_
  refine shaped_bind (L.shaped_otsSign m lay _ _ (reachable_ots_of_landed hland lay) hmessage)
    fun opened ↦ ?_
  cases opened with
  | none => exact shaped_pure _
  | some opened =>
    obtain ⟨counter, values⟩ := opened
    exact shaped_bind (L.shaped_layerPath m lay _ _ (treeIndexAt_lt_of_landed hland lay)
      (Completeness.kept_leafIndexAt index hland lay)) fun _ ↦ shaped_pure _

/-- The index of a landing is landed (`Quantum/HonestDisclosure.lean`, at any answering). -/
theorem landed_of_walkSearch' (message : Message) :
    ∀ (attempts : ℕ) (randomness : Randomness) {landedAt : Randomness} {landedIndex : Index},
      L.walkSearch message attempts randomness = some (landedAt, landedIndex) →
        Landed (L.index message landedAt)
  | 0, _, _, _, h => by
    unfold walkSearch at h
    exact (Option.some_ne_none _ h.symm).elim
  | attempts + 1, randomness, landedAt, landedIndex, h => by
    unfold walkSearch at h
    cases hattempt : L.attemptIndex message randomness with
    | none =>
      rw [hattempt] at h
      exact landed_of_walkSearch' message attempts (randomness + 1) h
    | some attempted =>
      rw [hattempt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold attemptIndex at hattempt
      split_ifs at hattempt with hlanded
      rw [SeededHashes.index, SeededHashes.messageDigest, Concrete.digestIndex_truncate]
      exact hlanded

/-- **Signing is shaped** at a set holding the message signed: the randomizer call is the
message's, every other call is a tweakable hash, a digest call or a derivation at a reachable
domain, the walk landing in the kept subtree. -/
theorem shaped_sign {message : Message} (hmessage : message ∈ m) :
    L.ShapedQueries m (Seeded.sign L.secretKey message : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.sign]
  refine shaped_bind (L.shaped_deriveRandomizer m hmessage) fun base ↦ ?_
  refine shaped_bind_of_run (L.shaped_signDigestLoop m message _ base) ?_
  rw [show (simulateQ L.hashes (Seeded.signDigestLoop L.secretKey message digestAttemptLimit
    base : OracleComp SchemeHashSpec _)).run = L.walkSearch message digestAttemptLimit base from
    L.run_signDigestLoop message _ base]
  cases hwalk : L.walkSearch message digestAttemptLimit base with
  | none => exact shaped_pure _
  | some landed =>
    obtain ⟨randomness, landedIndex⟩ := landed
    have hland : Landed (L.index message randomness) :=
      L.landed_of_walkSearch' message _ _ hwalk
    refine shaped_bind_of_run (L.shaped_messageDigest m L.root message randomness) ?_
    rw [show (simulateQ L.hashes (Concrete.messageDigest L.secretKey.parameter L.secretKey.root
      message randomness : OracleComp SchemeHashSpec _)).run =
      L.messageDigest message randomness from L.run_messageDigest message randomness]
    refine shaped_bind (L.shaped_forsOpen m _ hland _) fun opening ↦ ?_
    refine shaped_bind (shaped_sequenceLayers fun lay ↦ L.shaped_signLayer m _ hland lay)
      fun layers ↦ ?_
    cases layers <;> exact shaped_pure _

end SeededHashes

/-! ## The shapes decide the parsers -/

namespace QueryShape

variable {parameter : PublicParameter} {seed : MasterSeed} {prf : HashOutput} {m : Finset Message}

/-- **A shaped Keccak-256 call that is no randomizer call has not the length of one**: a
tweakable hash of a payload of `88` bytes would be needed, and `88` is no multiple of `n = 18`,
nor `n + 4`; a digest call has `132` bytes. -/
theorem randomizerOf_eq_none {input : HashInput} (h : QueryShape parameter seed prf m (.inl input))
    (hnot : ∀ message ∈ m, input ≠ randomizerHashInput prf parameter message)
    (parameter' : PublicParameter) : randomizerOf parameter' input = none := by
  have hbytes := hashBytes_eq
  cases h with
  | tweakable domain payload hlength =>
    refine randomizerOf_of_length_ne _ ?_
    rw [length_tweakableHashInput, randomizerLength]
    rw [hbytes] at hlength
    omega
  | digest root message randomness =>
    refine randomizerOf_of_length_ne _ ?_
    rw [length_messageDigestInput, randomizerLength]
    omega
  | randomizer message hmessage => exact absurd rfl (hnot message hmessage)

/-- **A shaped Keccak-256 call has not the length of a derivation**: a tweakable hash of a payload
of `32` bytes would be needed. -/
theorem derivationOf_eq_none {input : HashInput} (h : QueryShape parameter seed prf m (.inl input))
    (parameter' : PublicParameter) : derivationOf parameter' input = none := by
  have hbytes := hashBytes_eq
  cases h with
  | tweakable domain payload hlength =>
    refine derivationOf_of_length_ne _ ?_
    rw [length_tweakableHashInput]
    rw [hbytes] at hlength
    omega
  | digest root message randomness =>
    refine derivationOf_of_length_ne _ ?_
    rw [length_messageDigestInput]
    omega
  | randomizer message _ =>
    refine derivationOf_of_length_ne _ ?_
    rw [length_randomizerHashInput]
    omega

/-- **A shaped SHAKE256 call is a derivation of the seed at a reachable domain**, other than the
key derivation. -/
theorem derivation_cases {input : HashInput} {read : ShakeRead}
    (h : QueryShape parameter seed prf m (.inr (input, read))) :
    ∃ domain : KeygenDomain, domain ≠ .keys ∧ Reachable domain ∧
      derivationOf parameter input = some domain ∧
        input = keygenHashInput parameter domain seed := by
  cases h with
  | derivation read domain hdomain hreach =>
    exact ⟨domain, hdomain, hreach,
      by rw [derivationOf_keygenHashInput, derivationOfFields_keygenDomainFields _ _ hdomain], rfl⟩

end QueryShape

/-! ## The bridges to the good queries -/

/-- **A shaped query is good** (`Quantum/PublicEvaluation.lean`) when its Keccak-256 rounds
avoid the hidden positions; a shaped derivation is an honest one. -/
theorem goodQuery_of_queryShape (θ : SlottedTable) {m : Finset Message} {t : SchemeHashSpec.Domain}
    (ht : QueryShape (decomposedTable θ.1).parameter θ.1.2.2 (decomposedTable θ.1).prf m t)
    (hrounds : ∀ input, t = .inl input →
      ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0 (blocks padFirst input), NotHidden θ capacity) :
    GoodQuery θ t := by
  cases t with
  | inl input => exact ⟨ht.derivationOf_eq_none _, hrounds input rfl⟩
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    obtain ⟨domain, hdomain, hreach, _, hinput⟩ := ht.derivation_cases
    have h := goodQuery_derivation θ domain hreach read fun h ↦ absurd h hdomain
    rw [HonestTable.keygenParameter_of_ne _ hdomain] at h
    rw [hinput]
    exact h

/-- **A shaped query is lazily good** (`Quantum/RandomizerExchange.lean`) when its Keccak-256
rounds, other than the randomizer calls of the messages, avoid the hidden positions and the
randomizer positions of the messages, and their tails avoid the `SK.prf`-keyed cells; a shaped
derivation is an honest one. -/
theorem lazyGoodQuery_of_queryShape (θ : PrfTable) {m : Finset Message} {t : SchemeHashSpec.Domain}
    (ht : QueryShape (decomposedTable θ.1.1).parameter θ.1.1.2.2 (decomposedTable θ.1.1).prf m t)
    (hrounds : ∀ input, t = .inl input →
      randomizerOf (decomposedTable θ.1.1).parameter input = none →
        (∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
          rate ∉ prfKeyCells (decomposedTable θ.1.1).prf) ∧
        ∀ capacity ∈ roundCapacities θ.1.1.1 θ.1.1.2.1 0 (blocks padFirst input),
          NotHidden θ.1 capacity ∧ ∀ message ∈ m, randomizerPosition θ message ≠ capacity) :
    LazyGoodQuery θ m t := by
  cases t with
  | inl input =>
    by_cases hrandomizer : ∃ message ∈ m, input = randomizerHashInput (decomposedTable θ.1.1).prf
      (decomposedTable θ.1.1).parameter message
    · exact Or.inl hrandomizer
    · have hnone : randomizerOf (decomposedTable θ.1.1).parameter input = none :=
        ht.randomizerOf_eq_none (fun message hmessage h ↦ hrandomizer ⟨message, hmessage, h⟩) _
      exact Or.inr ⟨hnone, ht.derivationOf_eq_none _, hrounds input rfl hnone⟩
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    obtain ⟨domain, hdomain, hreach, hderivation, hinput⟩ := ht.derivation_cases
    exact ⟨domain, hdomain, hreach, hderivation, hinput, rfl⟩

end leanSphincs.Quantum
