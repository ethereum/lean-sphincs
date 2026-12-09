module

public import Quantum.UnionView
public import Quantum.CapacityEvents
public import Quantum.HardwiredRuntime
public import Proof.Classification.Accepted

@[expose] public section

/-!
# The trace conditions of the classification as database events

Slice S4 of `quantum-security/qrpm-design.md` (§3.5), part 3. The conclusion of the
classification (`accepted_full_classification`) names the answer function `f` at inputs of the
verifier's trace in a few shapes: two distinct inputs with the same hash value
(`MerkleMatch`, `LeafMatch`, `LeafOutputMatch`, `RootsMatch`: the collision shape), an input
whose hash value is a hidden target (the chain values, the hidden nodes, the FORS key: the
preimage shape), and an input whose full answer decodes to a codeword (`EncodingMatch`). At the
union view `unionKeccak π databases` every such value is determined by the databases, and this
file reads the shapes as the capacity events of slice T3:

* `Determines π databases input`: the databases determine the sponge output at the padded blocks
  of `input`; monotone under extensions, and implied by `HoldsFullRounds`.
* `databaseTail_blocks_injective`: the Msponge tails of two determined inputs agree only if the
  inputs do, so distinct inputs give the distinct tails `OutputCollision` asks for.
* `evalWithAnswerFn_verify_union_of_determines`: at consistent databases (`ConsistentKeys`),
  the classification's verifier is the honest table's verifier once the databases determine the
  inputs the verification queries, which the recorded calls of the verifier will supply.
* `outputCollision_of_truncateHash_eq`, `mem_collisionBad_of_truncateHash_eq`: two distinct
  determined inputs with the same hash value put the databases into `CollisionBad π rateDigest`.
* `reachesOutput_of_truncateHash_eq`, `mem_preimageBad_of_truncateHash_eq`: a determined input
  whose hash value is `target` puts the databases into `PreimageBad π rateDigest target`;
  `mem_preimageBad_of_eq` the same at the full `256`-bit answer, for the codeword shape.
* `mem_targetBad_of_truncateHash_eq`: a determined input whose hash value is the target of its
  own tail puts the databases into `TargetBad π rateDigest target`, the per-tail form the
  fresh-cell bounds of `Quantum/CapacityEvents.lean` charge.
* `reachesOutput_comp_of_eq`: a determined input reaches `g` of its answer at the truncation
  `g ∘ rateOutput`, the reading of a condition on the full answer (its decoding to a codeword)
  as a preimage event at the fibers of `g`.
* The instances: `MerkleMatch` and the FORS `NodeMatch`, `LeafMatch`, `RootsMatch` and the
  WOTS+C `LeafOutputMatch` are collisions once their two inputs are determined
  (`merkleMatch_outputCollision`, …); a chain `Contact` or `TwoEdge` reaches the frontier, a
  `ForwardMatch` a honest chain value above the reference position
  (`contact_reachesOutput`, `twoEdge_reachesOutput`, `forwardMatch_reachesOutput`); an
  `EncodingMatch` reaches the reference target at the hash value and `some word` at the
  decoding (`encodingMatch_reachesOutput`), once the inputs of the trace are determined.

The honest cells enter through the hardwired union (`hardwiredUnion`, slice T3): the union
extends the hardwired cells (`extendsAll_hardwiredUnion`), so full rounds held by the hardwired
cells are held by the union (`holdsFullRounds_hardwiredUnion`) and the honest inputs are
determined at it.

**Status.** This file states no security bound: it reads trace conditions as membership in the
T3 events. No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum

section generic

variable {Rate Capacity : Type} [AddCommGroup Rate] [AddCommGroup Capacity]
  {π : Equiv.Perm (Rate × Capacity)} {databases : SpongeDatabases Rate Capacity}

/-! ## Determined tails are injective -/

/-- **Determined evaluations have injective tails**: two block lists determined from the same
state with the same Msponge tail are equal. -/
theorem databaseTailFrom_injective_of_eq_some {state : Rate × Capacity}
    {blocks blocks' : List Rate} {state' state'' : Rate × Capacity}
    (h : databaseAbsorbFrom π databases state blocks = some state')
    (h' : databaseAbsorbFrom π databases state blocks' = some state'')
    (htail : databaseTailFrom π databases state blocks =
      databaseTailFrom π databases state blocks') :
    blocks = blocks' := by
  induction blocks generalizing state blocks' state' state'' with
  | nil =>
    cases blocks' with
    | nil => rfl
    | cons _ _ => simp [databaseTailFrom_cons] at htail
  | cons block rest ih =>
    cases blocks' with
    | nil => simp [databaseTailFrom_cons] at htail
    | cons block' rest' =>
      rw [databaseTailFrom_cons, databaseTailFrom_cons] at htail
      simp only [List.cons.injEq] at htail
      obtain ⟨hblock, hrest⟩ := htail
      obtain rfl := add_left_cancel hblock
      rw [databaseAbsorbFrom_cons, Option.bind_eq_some_iff] at h h'
      obtain ⟨state₁, hstep, h⟩ := h
      obtain ⟨state₂, hstep', h'⟩ := h'
      rw [hstep] at hrest hstep'
      obtain rfl := Option.some.inj hstep'
      simp only [Option.elim] at hrest
      rw [ih h h' hrest]

/-- **Determined tails from the zero state are injective.** -/
theorem databaseTail_injective_of_eq_some {blocks blocks' : List Rate}
    {state state' : Rate × Capacity} (h : databaseAbsorb π databases blocks = some state)
    (h' : databaseAbsorb π databases blocks' = some state')
    (htail : databaseTail π databases blocks = databaseTail π databases blocks') :
    blocks = blocks' :=
  databaseTailFrom_injective_of_eq_some h h' htail

/-! ## Full rounds under extensions -/

section decomposition

variable [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]
  {keys : SpongeKeys Rate Capacity} {databases' : SpongeDatabases Rate Capacity}

theorem HoldsFullRound.mono (hext : ExtendsAll databases databases') {rate : Rate}
    {capacity : Capacity} (h : HoldsFullRound keys π databases' rate capacity) :
    HoldsFullRound keys π databases rate capacity :=
  ⟨⟨hext.1.1 _ _ h.1.1, hext.1.2 _ _ h.1.2⟩, hext.2 _ _ h.2⟩

theorem HoldsFullRoundsFrom.mono (hext : ExtendsAll databases databases')
    {state : Rate × Capacity} {blocks : List Rate}
    (h : HoldsFullRoundsFrom keys π databases' state blocks) :
    HoldsFullRoundsFrom keys π databases state blocks := by
  induction blocks generalizing state with
  | nil => trivial
  | cons block rest ih => exact ⟨h.1.mono hext, ih h.2⟩

/-- **Full rounds held by `databases'` are held by any `databases` extending it.** -/
theorem HoldsFullRounds.mono (hext : ExtendsAll databases databases') {blocks : List Rate}
    (h : HoldsFullRounds keys π databases' blocks) : HoldsFullRounds keys π databases blocks :=
  HoldsFullRoundsFrom.mono hext h

/-- **The hardwired union extends the hardwired cells**: a hardwired cell is read in the union
whatever the databases hold there. -/
theorem extendsAll_hardwiredUnion (hardwired : HardwiredCells Rate Capacity)
    (register : SpongeDatabaseRegister Rate Capacity) :
    ExtendsAll (hardwiredUnion hardwired register) hardwired.toSpongeDatabases := by
  refine ⟨⟨fun block keyIn h ↦ ?_, fun rateMid keyOut h ↦ ?_⟩, fun capacity keyRate h ↦ ?_⟩
  · show (hardwired.1 block).or (register.1 block) = some keyIn
    rw [show hardwired.1 block = some keyIn from h, Option.some_or]
  · show (hardwired.2.1 rateMid).or (register.2.1 rateMid) = some keyOut
    rw [show hardwired.2.1 rateMid = some keyOut from h, Option.some_or]
  · show (hardwired.2.2 capacity).or (register.2.2 capacity) = some keyRate
    rw [show hardwired.2.2 capacity = some keyRate from h, Option.some_or]

/-- **Full rounds held by the hardwired cells are held by the hardwired union.** -/
theorem holdsFullRounds_hardwiredUnion (hardwired : HardwiredCells Rate Capacity)
    (register : SpongeDatabaseRegister Rate Capacity) {blocks : List Rate}
    (h : HoldsFullRounds keys π hardwired.toSpongeDatabases blocks) :
    HoldsFullRounds keys π (hardwiredUnion hardwired register) blocks :=
  h.mono (extendsAll_hardwiredUnion hardwired register)

end decomposition

end generic

/-! ## Determined inputs of the scheme -/

section scheme

variable [Params] {π : Equiv.Perm SpongeState} {databases : SpongeDatabases RateBits CapacityBits}

/-- **The databases determine the input**: the sponge off the databases reaches a state at the
padded blocks of `input`. -/
def Determines (π : Equiv.Perm SpongeState) (databases : SpongeDatabases RateBits CapacityBits)
    (input : HashInput) : Prop :=
  ∃ rate, databaseOutput π databases (blocks padFirst input) = some rate

theorem Determines.mono {databases' : SpongeDatabases RateBits CapacityBits}
    (hext : ExtendsAll databases databases') {input : HashInput}
    (h : Determines π databases' input) : Determines π databases input := by
  obtain ⟨rate, h⟩ := h
  rw [databaseOutput, Option.map_eq_some_iff] at h
  obtain ⟨state, hstate, rfl⟩ := h
  exact ⟨_, by rw [databaseOutput, databaseAbsorb_mono hext hstate, Option.map_some]⟩

/-- An input whose full rounds the databases hold is determined. -/
theorem determines_of_holdsFullRounds {keys : SpongeKeys RateBits CapacityBits} {input : HashInput}
    (h : HoldsFullRounds keys π databases (blocks padFirst input)) :
    Determines π databases input :=
  ⟨_, databaseOutput_eq_of_holdsFullRounds h⟩

/-- **Determined inputs with the same tail are equal.** -/
theorem databaseTail_blocks_injective {input input' : HashInput}
    (h : Determines π databases input) (h' : Determines π databases input')
    (htail : databaseTail π databases (blocks padFirst input) =
      databaseTail π databases (blocks padFirst input')) :
    input = input' := by
  obtain ⟨rate, h⟩ := h
  obtain ⟨rate', h'⟩ := h'
  rw [databaseOutput, Option.map_eq_some_iff] at h h'
  obtain ⟨state, hstate, -⟩ := h
  obtain ⟨state', hstate', -⟩ := h'
  exact (blocks_injective padFirst_ne_zero padFirst_ne_zero
    (databaseTail_injective_of_eq_some hstate hstate' htail)).2

/-! ## The collision shape -/

/-- **Two distinct determined inputs with the same hash value are a collision** of the
databases at the hash value `rateDigest`. -/
theorem outputCollision_of_truncateHash_eq {input input' : HashInput} (hne : input ≠ input')
    (h : Determines π databases input) (h' : Determines π databases input')
    (heq : truncateHash (unionKeccak π databases input).run =
      truncateHash (unionKeccak π databases input').run) :
    OutputCollision π databases rateDigest := by
  obtain ⟨rate, hrate⟩ := h
  obtain ⟨rate', hrate'⟩ := h'
  refine ⟨databaseTail π databases (blocks padFirst input),
    databaseTail π databases (blocks padFirst input'),
    truncateHash (unionKeccak π databases input).run,
    fun htail ↦ hne (databaseTail_blocks_injective ⟨rate, hrate⟩ ⟨rate', hrate'⟩ htail),
    tailReaches_truncateHash_unionKeccak hrate, ?_⟩
  rw [heq]
  exact tailReaches_truncateHash_unionKeccak hrate'

theorem mem_collisionBad_of_truncateHash_eq {input input' : HashInput} (hne : input ≠ input')
    (h : Determines π databases input) (h' : Determines π databases input')
    (heq : truncateHash (unionKeccak π databases input).run =
      truncateHash (unionKeccak π databases input').run) :
    databases ∈ CollisionBad π rateDigest :=
  Or.inr (outputCollision_of_truncateHash_eq hne h h' heq)

/-! ## The preimage shape -/

/-- **A determined input whose hash value is `target` reaches `target`.** -/
theorem reachesOutput_of_truncateHash_eq {input : HashInput} (h : Determines π databases input)
    {target : Digest} (heq : truncateHash (unionKeccak π databases input).run = target) :
    ReachesOutput π databases rateDigest target := by
  obtain ⟨rate, hrate⟩ := h
  exact ⟨_, heq ▸ tailReaches_truncateHash_unionKeccak hrate⟩

theorem mem_preimageBad_of_truncateHash_eq {input : HashInput} (h : Determines π databases input)
    {target : Digest} (heq : truncateHash (unionKeccak π databases input).run = target) :
    databases ∈ PreimageBad π rateDigest target :=
  Or.inr (reachesOutput_of_truncateHash_eq h heq)

/-- **A determined input whose full answer is `output` reaches `output`**, at the full
`256`-bit reading of a rate. -/
theorem reachesOutput_of_eq {input : HashInput} (h : Determines π databases input)
    {output : HashOutput} (heq : (unionKeccak π databases input).run = output) :
    ReachesOutput π databases (rateOutput hashOutputBits (by decide)) output := by
  obtain ⟨rate, hrate⟩ := h
  exact ⟨_, heq ▸ tailReaches_unionKeccak hrate⟩

theorem mem_preimageBad_of_eq {input : HashInput} (h : Determines π databases input)
    {output : HashOutput} (heq : (unionKeccak π databases input).run = output) :
    databases ∈ PreimageBad π (rateOutput hashOutputBits (by decide)) output :=
  Or.inr (reachesOutput_of_eq h heq)

/-! ## The per-tail target shape -/

/-- **A determined input whose hash value is the target of its tail** puts the databases into
`TargetBad`. -/
theorem mem_targetBad_of_truncateHash_eq (target : List RateBits → Option Digest)
    {input : HashInput} (h : Determines π databases input)
    (htarget : target (databaseTail π databases (blocks padFirst input)) =
      some (truncateHash (unionKeccak π databases input).run)) :
    databases ∈ TargetBad π rateDigest target := by
  obtain ⟨rate, hrate⟩ := h
  exact Or.inr ⟨_, _, htarget, tailReaches_truncateHash_unionKeccak hrate⟩

/-! ## Consistent databases -/

namespace HonestTable

variable (L : HonestTable) {keys : SpongeKeys RateBits CapacityBits}
  (hview : L.view = spongePerm keys π)

include hview

/-- The union view of consistent databases agrees with the honest table on every determined
input. -/
theorem unionKeccak_eq_keccakValue_of_determines (hcons : ConsistentKeys keys databases)
    {input : HashInput} (h : Determines π databases input) :
    (unionKeccak π databases input).run = L.keccakValue input :=
  L.unionKeccak_eq_keccakValue_of_consistentKeys hview hcons h.choose_spec

/-- **The verifier of the classification at the union view of consistent databases is the
honest table's verifier**, once the databases determine every Keccak-256 input the verification
queries: the hypothesis `hverified` of `accepted_full_classification` from a verification against
the table. -/
theorem evalWithAnswerFn_verify_union_of_determines (hcons : ConsistentKeys keys databases)
    (publicKey : PublicKey) (message : Message) (signature : Signature)
    (hdet : ∀ input, .inl input ∈ queries L.hashes (Concrete.verify publicKey message signature :
      OracleComp SchemeHashSpec Bool) → Determines π databases input) :
    evalWithAnswerFn (unionKeccak π databases)
      (@Concrete.verify _ (OracleComp HashSpec) _ _ publicKey message signature) =
      L.run (Concrete.verify publicKey message signature : OracleComp SchemeHashSpec Bool) :=
  L.evalWithAnswerFn_verify _ publicKey message signature fun input hmem ↦
    L.unionKeccak_eq_keccakValue_of_determines hview hcons (hdet input hmem)

/-- The root of the classification at the union view of consistent databases is the honest
root, once the databases determine every Keccak-256 input the top tree's root queries. -/
theorem evalWithAnswerFn_treeRoot_union_of_determines (hcons : ConsistentKeys keys databases)
    (hdet : ∀ input, .inl input ∈ queries L.hashes (Seeded.treeRoot L.parameter topLayer
      Concrete.rootTree L.seed : OracleComp SchemeHashSpec Digest) →
      Determines π databases input) :
    evalWithAnswerFn (unionKeccak π databases) (@Seeded.treeRoot _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ L.shakeTable) L.parameter topLayer Concrete.rootTree L.seed) = L.root :=
  L.evalWithAnswerFn_treeRoot _ fun input hmem ↦
    L.unionKeccak_eq_keccakValue_of_determines hview hcons (hdet input hmem)

end HonestTable

/-! ## The classification's node matches -/

open leanSphincs.Security in
/-- **A `MerkleMatch` at the union view is a collision** once its two node inputs are
determined: the two inputs differ and the hash value of the first is the node value above the
second, the hash value of the second input. -/
theorem merkleMatch_outputCollision (parameter : PublicParameter)
    (domain : ℕ → ℕ → HashDomain) (index reference : ℕ) (path referencePath : ℕ → Digest)
    (value referenceValue : Digest) (level : ℕ)
    (hmatch : MerkleMatch (unionKeccak π databases) parameter domain index reference path
      referencePath value referenceValue level)
    (h : Determines π databases
      (merkleInput (unionKeccak π databases) parameter domain index path value level))
    (h' : Determines π databases
      (merkleInput (unionKeccak π databases) parameter domain reference referencePath
        referenceValue level)) :
    OutputCollision π databases rateDigest := by
  obtain ⟨-, hne, heq⟩ := hmatch
  rw [merkleValue_succ] at heq
  exact outputCollision_of_truncateHash_eq hne h h' heq

/-! ## Outputs mapped -/

/-- **A determined input reaches `g` of its answer** at the truncation `g ∘ rateOutput`: the
reading of an event on the full answer, such as its decoding to a codeword, as a preimage event
at the fibers of `g`. -/
theorem reachesOutput_comp_of_eq {β : Type} (g : HashOutput → β) {input : HashInput}
    (h : Determines π databases input) {value : β}
    (heq : g (unionKeccak π databases input).run = value) :
    ReachesOutput π databases (g ∘ rateOutput hashOutputBits (by decide)) value := by
  obtain ⟨rate, hrate⟩ := h
  obtain ⟨capacity, rateMid, keyRate, hhead, hkeyRate, hout⟩ := tailReaches_unionKeccak hrate
  exact ⟨_, capacity, rateMid, keyRate, hhead, hkeyRate, by rw [← heq, hout]; rfl⟩

/-! ## The classification's other shapes -/

section instances

open leanSphincs.Security leanSphincs.Completeness leanSphincs.Concrete

/-- Two tweakable-hash inputs at the same parameter and domain with distinct payloads
differ. -/
theorem tweakableHashInput_ne_of_ne (parameter : PublicParameter) (domain : HashDomain)
    {payload payload' : HashInput} (h : payload ≠ payload') :
    tweakableHashInput parameter domain payload ≠ tweakableHashInput parameter domain payload' :=
  fun heq ↦ h (List.append_cancel_left heq)

/-- **A FORS `NodeMatch` at the union view is a collision** once its two node inputs are
determined. -/
theorem nodeMatch_outputCollision [ShakeTable] (parameter : PublicParameter) (index : Index)
    (κ : FTree) (seed : MasterSeed) (leaf : FLeaf) (secret : Digest)
    (path : Fin forsHeight → Digest) (level : ℕ)
    (hmatch : Fors.NodeMatch (unionKeccak π databases) parameter index κ seed leaf secret path
      level)
    (h : Determines π databases (merkleInput (unionKeccak π databases) parameter
      (Fors.forsDomain index κ) leaf.val (Fors.extendPath path)
      (Fors.leafValue (unionKeccak π databases) parameter index κ leaf secret) level))
    (h' : Determines π databases (merkleInput (unionKeccak π databases) parameter
      (Fors.forsDomain index κ) leaf.val
      (Fors.extendPath (Fors.canonicalPath (unionKeccak π databases) parameter index κ seed leaf))
      (Fors.leafValue (unionKeccak π databases) parameter index κ leaf
        (forsSecretValue (unionKeccak π databases) parameter index κ seed leaf)) level)) :
    OutputCollision π databases rateDigest :=
  merkleMatch_outputCollision _ _ _ _ _ _ _ _ _ hmatch h h'

/-- **A FORS `LeafMatch` at the union view is a collision** once the leaf inputs of the selected
secret and of the honest secret are determined. -/
theorem leafMatch_outputCollision [ShakeTable] (parameter : PublicParameter) (index : Index)
    (κ : FTree) (seed : MasterSeed) (leaf : FLeaf) (secret : Digest)
    (hmatch : Fors.LeafMatch (unionKeccak π databases) parameter index κ seed leaf secret)
    (h : Determines π databases
      (tweakableHashInput parameter (.forsLeaf index κ leaf) (bytesLE hashBytes secret)))
    (h' : Determines π databases (tweakableHashInput parameter (.forsLeaf index κ leaf)
      (bytesLE hashBytes
        (forsSecretValue (unionKeccak π databases) parameter index κ seed leaf)))) :
    OutputCollision π databases rateDigest := by
  obtain ⟨hne, heq⟩ := hmatch
  simp only [Fors.leafValue, forsLeafHash, eval_tweakableHash] at heq
  exact outputCollision_of_truncateHash_eq
    (tweakableHashInput_ne_of_ne _ _ fun hpayload ↦ hne (bytesLE_injective hpayload)) h h' heq

/-- **A WOTS+C `LeafOutputMatch` at the union view is a collision** once the leaf inputs of the
trace and the honest leaf input are determined. -/
theorem leafOutputMatch_outputCollision (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (secret : ChainIndex → Digest) (trace : List HashInput)
    (hmatch : Wots.LeafOutputMatch (unionKeccak π databases) parameter lay tree leaf secret trace)
    (htrace : ∀ input ∈ trace, Determines π databases input)
    (h' : Determines π databases (tweakableHashInput parameter (.leaf lay tree leaf)
      (leafPayload fun index ↦ Chain.honestChain (unionKeccak π databases) parameter lay tree
        leaf index (secret index) (chainLength - 1)))) :
    OutputCollision π databases rateDigest := by
  obtain ⟨endpoints, hne, hmem, heq⟩ := hmatch
  simp only [Wots.canonicalLeaf, leafHash, eval_tweakableHash] at heq
  exact outputCollision_of_truncateHash_eq (tweakableHashInput_ne_of_ne _ _ hne)
    (htrace _ hmem) h' heq

/-- **A FORS `RootsMatch` at the union view is a collision** once the `T_k` input of the opening
and the honest `T_k` input are determined. -/
theorem rootsMatch_outputCollision [ShakeTable] (parameter : PublicParameter) (index : Index)
    (seed : MasterSeed) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hmatch : Fors.RootsMatch (unionKeccak π databases) parameter index seed leaves opening)
    (h : Determines π databases
      (Fors.rootsInput (unionKeccak π databases) parameter index leaves opening))
    (h' : Determines π databases (tweakableHashInput parameter (.forsRoots index)
      (rootsPayload (rootValue (unionKeccak π databases) parameter index seed)))) :
    OutputCollision π databases rateDigest := by
  obtain ⟨hne, heq⟩ := hmatch
  exact outputCollision_of_truncateHash_eq
    (tweakableHashInput_ne_of_ne _ _ fun hpayload ↦ hne (rootsPayload_injective hpayload)) h h' heq

/-- **A chain `Contact` at the union view reaches the frontier**, once the trace is
determined. -/
theorem contact_reachesOutput (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (reference : Digit) (frontier : Digest)
    (trace : List HashInput)
    (hcontact : Chain.Contact (unionKeccak π databases) parameter lay tree leaf chainIdx reference
      frontier trace)
    (htrace : ∀ input ∈ trace, Determines π databases input) :
    ReachesOutput π databases rateDigest frontier := by
  obtain ⟨step, payload, -, hmem, heq⟩ := hcontact
  exact reachesOutput_of_truncateHash_eq (htrace _ hmem) heq

/-- **A chain `TwoEdge` at the union view reaches the frontier**, once the trace is
determined. -/
theorem twoEdge_reachesOutput (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (reference : Digit) (frontier : Digest)
    (trace : List HashInput)
    (hedge : Chain.TwoEdge (unionKeccak π databases) parameter lay tree leaf chainIdx reference
      frontier trace)
    (htrace : ∀ input ∈ trace, Determines π databases input) :
    ReachesOutput π databases rateDigest frontier := by
  obtain ⟨first, second, payload, middle, -, -, -, hmem, -, heq⟩ := hedge
  exact reachesOutput_of_truncateHash_eq (htrace _ hmem) heq

/-- **A chain `ForwardMatch` at the union view reaches a honest chain value** above the
reference position, once the trace is determined. -/
theorem forwardMatch_reachesOutput (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (secret : Digest)
    (reference : Digit) (trace : List HashInput)
    (hmatch : Chain.ForwardMatch (unionKeccak π databases) parameter lay tree leaf chainIdx secret
      reference trace)
    (htrace : ∀ input ∈ trace, Determines π databases input) :
    ∃ step : ChainStep, reference.val ≤ step.val ∧
      ReachesOutput π databases rateDigest (Chain.honestChain (unionKeccak π databases) parameter
        lay tree leaf chainIdx secret (step.val + 1)) := by
  obtain ⟨step, payload, hle, hmem, -, heq⟩ := hmatch
  exact ⟨step, hle, reachesOutput_of_truncateHash_eq (htrace _ hmem) heq⟩

/-- **An `EncodingMatch` at the union view reaches the target and decodes to the word**: the
encoding input reaches the reference target at the hash value, and reaches `some word` at the
truncation by `decodeOutput`, once the trace is determined. -/
theorem encodingMatch_reachesOutput (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (referenceMessage : HashInput) (trace : List HashInput)
    (hmatch : ReferenceChoice.EncodingMatch (unionKeccak π databases) parameter lay tree leaf
      referenceMessage trace)
    (htrace : ∀ input ∈ trace, Determines π databases input) :
    ReachesOutput π databases rateDigest
        (ReferenceChoice.target (unionKeccak π databases) parameter lay tree leaf
          referenceMessage) ∧
      ReachesOutput π databases (TargetSum.decodeOutput ∘ rateOutput hashOutputBits (by decide))
        (some (ReferenceChoice.word (unionKeccak π databases) parameter lay tree leaf
          referenceMessage)) := by
  obtain ⟨message, counter, -, -, hmem, htarget, hword⟩ := hmatch
  exact ⟨reachesOutput_of_truncateHash_eq (htrace _ hmem) htarget,
    reachesOutput_comp_of_eq _ (htrace _ hmem) hword⟩

end instances

end scheme

end leanSphincs.Quantum

end
