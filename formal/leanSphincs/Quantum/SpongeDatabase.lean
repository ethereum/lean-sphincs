module

public import leanSphincs.Quantum.Decomposition
public import VCVio.Quantum.Oracle.Compressed.Basic

@[expose] public section

/-!
# The databases of the key tables: tails, intermediate pairs, good databases

Slice T2 of `quantum-security/qrpm-design.md` (§3.2, §3.3), after §5.3 of Alagic, Carolan,
Majenz and Tokat, *The Sponge is Quantum Indifferentiable* (ePrint 2025/731). The decomposed
permutation is `spongePerm keys π` of `Quantum/Decomposition.lean`: on the state
`Rate × Capacity`, add `capacityKeyIn x` to the capacity, apply the fixed permutation `π`, add
`capacityKeyOut x'` to the capacity, add `rateKey z'` to the rate. The three key tables are random
functions whose compressed oracles hold partial tables, VCVio's `Quantum.Database`: a cell is
`none` while the program has not touched it. `SpongeDatabases` bundles the three.

**Tails.** A sponge absorbs a message block by block; in the Msponge of the paper each block
*replaces* the rate, so one absorbed block `block` from capacity `capacity` goes through
`(block, capacity + capacityKeyIn block)`, then `π`, to the *intermediate pair*
`(rateMid, capacityMid)`, and ends at capacity `capacityMid + capacityKeyOut rateMid`. The rate
key only acts on the rate, which the next block overwrites, so the capacities a program can reach
from the initial capacity `0` do not depend on the `rateKey` table.

* `IsTail π databases blocks capacity`: absorbing `blocks` from capacity `0` reaches `capacity`,
  each round through a recorded cell of `capacityKeyIn` and a recorded cell of `capacityKeyOut`.
* `HasTail π databases capacity`: some tail reaches `capacity`, so a program holding
  `databases` knows blocks that reach it.
* `intermediatePairs π databases`: the pairs `π (block, capacity + capacityKeyIn block)` for a
  recorded `block` and a `capacity` with a tail, the states a round reaches after `π` and before
  `capacityKeyOut`.
* `GoodDatabases π databases` (Definition 5.11 of the paper): every capacity has at most one tail,
  and distinct intermediate pairs have distinct rates. On a good database the sponge's reachable
  structure is a tree the challenger can read off, which is what the capacity events of T3 need.
* `Extends databases databases'`: every recorded cell of the capacity keys of `databases'` is
  recorded, with the same value, in `databases`.

**The permutation's counts.** `rateCount π rate rate'` counts the capacities `z` with
`(π (rate, z)).1 = rate'`, and `pairCount π rate rate' shift` the capacities `w` for which
`(rate, w)` and `(rate', w + shift)` share the rate of their images. `GoodPermutation π bound`
(Definition 5.8 of the paper, with the pair condition the single-update bounds of
`Quantum/SpongeCombinatorics.lean` also need) asks that neither count exceeds `bound` (for the pair
count, over distinct point families). A uniformly random `π` is good except with a probability
bounded in `Quantum/PermutationGoodness.lean`.

The paper's "head" of a tail and the outputs a database reaches are defined, in the later slices,
with the predicates that use them. Nothing in this file depends on the scheme.
-/

namespace leanSphincs.Quantum

open _root_.Quantum

/-- **The databases of the three key tables.** Each is a partial table: `none` marks a cell the
program has not touched. The fields follow `SpongeKeys` of `Quantum/Decomposition.lean`. -/
structure SpongeDatabases (Rate Capacity : Type) where
  /-- The partial table of `capacityKeyIn : Rate → Capacity`, added into the capacity before
  `π`. -/
  capacityKeyIn : Database Rate Capacity
  /-- The partial table of `capacityKeyOut : Rate → Capacity`, added into the capacity after
  `π`. -/
  capacityKeyOut : Database Rate Capacity
  /-- The partial table of `rateKey : Capacity → Rate`, added into the rate at the end. -/
  rateKey : Database Capacity Rate

namespace SpongeDatabases

variable {Rate Capacity : Type} [DecidableEq Rate] [DecidableEq Capacity]

/-- The databases with the cell `block` of `capacityKeyIn` set to `value`. -/
abbrev setCapacityKeyIn (databases : SpongeDatabases Rate Capacity) (block : Rate)
    (value : Capacity) : SpongeDatabases Rate Capacity :=
  { databases with capacityKeyIn := Function.update databases.capacityKeyIn block (some value) }

/-- The databases with the cell `rateMid` of `capacityKeyOut` set to `value`. -/
abbrev setCapacityKeyOut (databases : SpongeDatabases Rate Capacity) (rateMid : Rate)
    (value : Capacity) : SpongeDatabases Rate Capacity :=
  { databases with
    capacityKeyOut := Function.update databases.capacityKeyOut rateMid (some value) }

/-- The databases with the cell `capacity` of `rateKey` set to `value`. -/
abbrev setRateKey (databases : SpongeDatabases Rate Capacity) (capacity : Capacity)
    (value : Rate) : SpongeDatabases Rate Capacity :=
  { databases with rateKey := Function.update databases.rateKey capacity (some value) }

end SpongeDatabases

variable {Rate Capacity : Type} [AddCommGroup Capacity]

/-- **Tails.** `IsTail π databases blocks capacity`: absorbing the blocks `blocks`, in order, from
the initial capacity `0` reaches `capacity`, each round through a recorded cell of
`capacityKeyIn` and a recorded cell of `capacityKeyOut`. -/
inductive IsTail (π : Equiv.Perm (Rate × Capacity)) (databases : SpongeDatabases Rate Capacity) :
    List Rate → Capacity → Prop
  /-- The empty tail reaches the initial capacity. -/
  | nil : IsTail π databases [] 0
  /-- One more round, on the block `block`, from a capacity `capacity` with the tail `blocks`:
  through `(block, capacity + keyIn)`, `π`, the intermediate pair `(rateMid, capacityMid)`, to
  `capacityMid + keyOut`. -/
  | snoc {blocks : List Rate} {capacity : Capacity} {block rateMid : Rate}
      {keyIn capacityMid keyOut : Capacity} :
      IsTail π databases blocks capacity → databases.capacityKeyIn block = some keyIn →
      π (block, capacity + keyIn) = (rateMid, capacityMid) →
      databases.capacityKeyOut rateMid = some keyOut →
      IsTail π databases (blocks ++ [block]) (capacityMid + keyOut)

/-- `capacity` has a tail: a program holding `databases` knows blocks that reach `capacity`. -/
def HasTail (π : Equiv.Perm (Rate × Capacity)) (databases : SpongeDatabases Rate Capacity)
    (capacity : Capacity) : Prop :=
  ∃ blocks, IsTail π databases blocks capacity

/-- **The intermediate pairs**: `π (block, capacity + capacityKeyIn block)` for a recorded `block`
and a `capacity` with a tail, the states a round reaches after `π` and before `capacityKeyOut`. -/
def intermediatePairs (π : Equiv.Perm (Rate × Capacity))
    (databases : SpongeDatabases Rate Capacity) : Set (Rate × Capacity) :=
  {state | ∃ block capacity keyIn, HasTail π databases capacity ∧
    databases.capacityKeyIn block = some keyIn ∧ π (block, capacity + keyIn) = state}

/-- **Good databases** (Definition 5.11 of the paper): every capacity has at most one tail, and
distinct intermediate pairs have distinct rates. -/
def GoodDatabases (π : Equiv.Perm (Rate × Capacity))
    (databases : SpongeDatabases Rate Capacity) : Prop :=
  (∀ capacity blocks blocks', IsTail π databases blocks capacity →
      IsTail π databases blocks' capacity → blocks = blocks') ∧
    ∀ state ∈ intermediatePairs π databases, ∀ state' ∈ intermediatePairs π databases,
      state.1 = state'.1 → state = state'

/-- `Extends databases databases'`: every recorded cell of `capacityKeyIn` and `capacityKeyOut`
of `databases'` is recorded in `databases` with the same value. The `rateKey` table plays no part
in tails or intermediate pairs, so it is not constrained. -/
def Extends (databases databases' : SpongeDatabases Rate Capacity) : Prop :=
  (∀ block keyIn, databases'.capacityKeyIn block = some keyIn →
      databases.capacityKeyIn block = some keyIn) ∧
    ∀ rateMid keyOut, databases'.capacityKeyOut rateMid = some keyOut →
      databases.capacityKeyOut rateMid = some keyOut

/-! ## The permutation's counts -/

variable [Fintype Capacity] [DecidableEq Rate]

/-- How many capacities `z` the permutation sends from the rate `rate` to the rate `rate'`:
`|π({rate} × Capacity) ∩ ({rate'} × Capacity)|`. -/
def rateCount (π : Equiv.Perm (Rate × Capacity)) (rate rate' : Rate) : ℕ :=
  (Finset.univ.filter fun z : Capacity ↦ (π (rate, z)).1 = rate').card

/-- How many capacities `w` the points `(rate, w)` and `(rate', w + shift)` share the rate of
their images for. -/
def pairCount (π : Equiv.Perm (Rate × Capacity)) (rate rate' : Rate) (shift : Capacity) : ℕ :=
  (Finset.univ.filter fun w : Capacity ↦ (π (rate, w)).1 = (π (rate', w + shift)).1).card

/-- **Good permutations** with the bound `bound` (Definition 5.8 of the paper, with the pair
condition the bad events of a single update also need): no rate-to-rate count and no shared-rate
count of two distinct point families exceeds `bound`. -/
structure GoodPermutation (π : Equiv.Perm (Rate × Capacity)) (bound : ℕ) : Prop where
  /-- Every `rateCount` is at most `bound`. -/
  rate : ∀ rate rate', rateCount π rate rate' ≤ bound
  /-- Every `pairCount` of two distinct point families is at most `bound`. -/
  pair : ∀ rate rate' shift, (rate, shift) ≠ (rate', 0) → pairCount π rate rate' shift ≤ bound

end leanSphincs.Quantum

end
