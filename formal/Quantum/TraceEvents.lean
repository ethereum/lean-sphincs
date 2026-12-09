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
* `outputCollision_of_truncateHash_eq`, `mem_collisionBad_of_truncateHash_eq`: two distinct
  determined inputs with the same hash value put the databases into `CollisionBad π rateDigest`.
* `reachesOutput_of_truncateHash_eq`, `mem_preimageBad_of_truncateHash_eq`: a determined input
  whose hash value is `target` puts the databases into `PreimageBad π rateDigest target`;
  `mem_preimageBad_of_eq` the same at the full `256`-bit answer, for the codeword shape.
* `mem_targetBad_of_truncateHash_eq`: a determined input whose hash value is the target of its
  own tail puts the databases into `TargetBad π rateDigest target`, the per-tail form the
  fresh-cell bounds of `Quantum/CapacityEvents.lean` charge.
* `merkleMatch_outputCollision`: the first instance, the classification's `MerkleMatch` at the
  union view is a collision once its two node inputs are determined.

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

end scheme

end leanSphincs.Quantum

end
