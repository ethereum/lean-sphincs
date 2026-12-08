module

public import Quantum.HiddenCells

@[expose] public section

/-!
# The seed stage: hiding the seed behind fresh slots

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 3: the reparametrization of the
honest table that the seed-level view lemma of `Quantum/HiddenCells.lean` asks for. The view
lemma needs the tables split into public data and the seed, with the seed uniform and independent
of the public part, and the challenger's run a function of the public part on a good set. The
seed enters the honest values only through the seed derivations, one SHAKE256 call per object
read to `read.bytes` bytes: the call absorbs one block holding the seed and squeezes
`read.blocks` rates, each read off `rateKey` at a hidden capacity. This file moves those
`rateKey` values into fresh uniform slots, squeeze round by squeeze round, after which the
derivations' outputs are slots of the public part, and shows what the public part determines.

* **The reachable derivations.** `Reachable`: the key derivation, the surrogates, the one-time
  keys at the kept leaves of the trees of the kept subtree and the FORS trees of the landed
  indices, the derivations the honest algorithms may make; `HiddenDomain`, the reachable ones,
  are the derivations the stage hides (about `2^25` for the standard parameters, against the
  `2^70` of the type, which would put about `2^81` hidden positions in the way of every other
  call).
* **Finiteness.** `keygenDomainEquiv`, `instFintypeKeygenDomain`: the seed derivations are a
  finite type.
* **Exchanges.** `exchangeOne cell shift`: the cell takes the slot's value and the slot the
  cell's value shifted by `shift`, a bijection of `(Cell → Value) × Value`; `exchangeMany
  position hposition shift`: the same for distinct cells `position label` and slots indexed by
  the labels. Both use the classical decidable equality of the cells, so that unfolding them
  never evaluates an equality test of two `512`-bit capacities.
* **The rounds of a squeeze.** `roundCapacity keys inner state`, the capacity at which one
  round from `state` reads `rateKey`; `roundRate`, the inner rate it adds that value to
  (`spongePerm_apply_round`). `chainState keys inner block outputs k`: the state entering round
  `k` of the squeeze from the absorbed block `block` when the rates squeezed so far are
  `outputs 0, …, outputs (k - 1)`; with the honest outputs it is the `k`-th iterate of the
  decomposed permutation (`chainState_iterate`), and it reads `outputs j` for `j < k` only
  (`chainState_congr`). `spongeOutput_singleton_replicate`: the `k`-th squeezed block of a
  one-block call is the rate of the `(k + 1)`-th iterate. `roundCapacities`: the capacities at
  which the rounds of absorbing a list of blocks read `rateKey`; `absorbFrom_eq_of_rateKey_eq`,
  `spongeOutput_eq_of_rateKey_eq`: two decompositions with the same capacity keys whose
  `rateKey`s agree at those capacities absorb alike.
* **The tables with slots** `SlottedTable`: a decomposed table and `DerivationSlots`, a fresh
  rate for the key derivation (read within one block) and `derivationBlocks` fresh rates for
  every other derivation (`OtherDomain`, `OtherSlots`), `derivationBlocks` the blocks of the
  longest read (`ShakeRead.blocks_le`). The slots are drawn uniformly and ignored by the game
  (`inv_card_mul_sum_slottedTable`: they average out). `honestOutput θ domain k`: the `k`-th
  rate the honest squeeze of a derivation produces; `hiddenPosition θ domain k`: the capacity
  its round `k` reads `rateKey` at, at the table's own parameter (`honestOutput_eq`).
* **Stage 0** `keyStage`: exchange `rateKey` at the key derivation's hidden capacity
  (`keyPosition`, a function of the capacity keys, the inner permutation and the seed, which
  the stage preserves) with the key slot, shifted by the inner rate (`keyShift`). **The block
  stages** `blockStage k`, `k < derivationBlocks`: exchange `rateKey` at the capacities the
  other derivations read in squeeze round `k` (`blockPositions`: computed from the parameter
  read off the key slot and from the slots of the earlier rounds, which the stage preserves,
  `blockExchange_update`) with their slots of round `k`, when those capacities are distinct
  (`blockExchange`); nothing moves otherwise. `blockStages n` runs the stages `0, …, n - 1` in
  order.
* **The reparametrization** `seedReparam = seedSplit ∘ seedStage : SlottedTable ≃ PublicTable ×
  MasterSeed`, `seedStage` stage `0` followed by all block stages, `PublicTable` the keys, the
  inner permutation and the slots. Its hidden coordinate is the seed (`seedReparam_snd`),
  unchanged by the stages, so the seed is uniform and independent of the public part.
* **The good set** `GoodSeedStage θ`: the hidden positions of all derivations at all squeeze
  rounds `k < derivationBlocks` are pairwise distinct. On it the **transfer facts**, proved by
  induction over the stages (`StagesInvariant`, `stagesInvariant_blockStages`: after the stages
  before round `n`, the slots of the earlier rounds hold the honest output blocks and `rateKey`
  is unchanged off their positions, so the positions stage `n` computes from the slots are the
  hidden positions of round `n`, `blockPositions_of_stagesInvariant`):
  `seedStage_rateKey_of_notMem`, `rateKey` is unchanged off the hidden positions;
  `keysOutput_eq_keySlot`, the key derivation (so the parameter and `SK.prf`) is read off the
  key slot; `seedStage_otherSlot`, every slot holds its derivation's output block;
  `secrets_eq_slots`, every other derivation (the chain starts, the FORS secrets, the
  surrogates) is read off its slots (`slotsReading`).
* **Sponge values off the changed capacities.** `keccakValue_seedStage_eq`,
  `shakeValue_seedStage_eq`: on the good set, a hash call none of whose rounds (the squeeze
  rounds of a SHAKE256 call included) reads `rateKey` at a hidden position has the same value
  under the staged keys as under the table's. So the honest values of every public computation
  that avoids the hidden positions are functions of the public part, and the derivations'
  outputs are its slots.
* `avg_hiddenMass_seedCells_seedReparam_le`: the seed-level view lemma at `seedReparam`.

**What is not here.** The charge of the `capacityKeyOut` and `rateKey` cells of the seed
derivations. The bound on the fraction of tables outside `GoodSeedStage` is in
`Quantum/SeedStageFraction.lean`. The public evaluation of the honest algorithms, with the
derivations answered by the slots, and its agreement with the table's evaluation when every
other call avoids the hidden positions, is in `Quantum/PublicEvaluation.lean`. The
reparametrization hiding `SK.prf`, on top of this one, is in `Quantum/PrfStage.lean`.

**Status.** This file states no security bound: it is a bijection of tables and its bookkeeping.
No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open Matrix
open scoped Kronecker ENNReal ComplexOrder
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable [Params]

/-! ## Finiteness of the seed derivations -/

/-- The seed derivations as a sum of products of finite index types. -/
def keygenDomainEquiv : KeygenDomain ≃
    (Layer × TreeIndex × LeafIndex) ⊕ (Index × FTree) ⊕ Unit ⊕ Unit where
  toFun
    | .ots lay tree leaf => .inl (lay, tree, leaf)
    | .fors index κ => .inr (.inl (index, κ))
    | .surrogates => .inr (.inr (.inl ()))
    | .keys => .inr (.inr (.inr ()))
  invFun
    | .inl (lay, tree, leaf) => .ots lay tree leaf
    | .inr (.inl (index, κ)) => .fors index κ
    | .inr (.inr (.inl ())) => .surrogates
    | .inr (.inr (.inr ())) => .keys
  left_inv domain := by cases domain <;> rfl
  right_inv value := by
    rcases value with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨⟩ | ⟨⟩ <;> rfl

instance instFintypeKeygenDomain : Fintype KeygenDomain :=
  Fintype.ofEquiv _ keygenDomainEquiv.symm

/-! ## The reachable derivations -/

/-- **The derivations the honest algorithms may make**: the key derivation, the surrogates, the
one-time keys at the kept leaves of the trees of the kept subtree (`Quantum/HonestDisclosure.lean`
counts the trees of a layer there by `treeBits`), and the FORS trees of the landed indices. The
seed stage hides these alone: the other derivations of the type `KeygenDomain` are never made,
and hiding them would put their squeeze rounds' positions, about `2^81` of them, among the
hidden positions every other call must avoid. -/
def Reachable : KeygenDomain → Prop
  | .ots lay tree leaf => tree.val < 2 ^ treeBits lay ∧ Kept lay leaf
  | .fors index _ => Landed index
  | .surrogates => True
  | .keys => True

instance instDecidablePredReachable : DecidablePred Reachable := fun domain ↦ by
  cases domain with
  | ots lay tree leaf =>
    exact inferInstanceAs (Decidable (tree.val < 2 ^ treeBits lay ∧ Kept lay leaf))
  | fors index κ => exact inferInstanceAs (Decidable (Landed index))
  | surrogates => exact inferInstanceAs (Decidable True)
  | keys => exact inferInstanceAs (Decidable True)

theorem reachable_keys : Reachable .keys := trivial

theorem reachable_surrogates : Reachable .surrogates := trivial

/-- **The hidden derivations**: the reachable ones. -/
abbrev HiddenDomain : Type := {domain : KeygenDomain // Reachable domain}

/-! ## Exchanging cells with slots -/

section exchange

variable {Cell Value Label : Type} [AddCommGroup Value]

open scoped Classical in
/-- **Exchange one cell with a slot**: the cell `cell` takes the slot's value, and the slot takes
the cell's value shifted by `shift`. The decidable equality of the cells is the classical one, so
that unfolding the exchange never evaluates an equality test of two large cells. -/
noncomputable def exchangeOne (cell : Cell) (shift : Value) :
    (Cell → Value) × Value ≃ (Cell → Value) × Value where
  toFun pair := (Function.update pair.1 cell pair.2, shift + pair.1 cell)
  invFun pair := (Function.update pair.1 cell (pair.2 - shift), pair.1 cell)
  left_inv pair := by
    refine Prod.ext ?_ ?_
    · simp only [Function.update_idem, add_sub_cancel_left, Function.update_eq_self]
    · simp only [Function.update_self]
  right_inv pair := by
    refine Prod.ext ?_ ?_
    · simp only [Function.update_idem, Function.update_eq_self]
    · simp only [Function.update_self, add_sub_cancel]

open scoped Classical in
theorem exchangeOne_fst_of_ne (cell : Cell) (shift : Value) (pair : (Cell → Value) × Value)
    {cell' : Cell} (h : cell' ≠ cell) : (exchangeOne cell shift pair).1 cell' = pair.1 cell' :=
  Function.update_of_ne h _ _

open scoped Classical in
theorem exchangeOne_fst_self (cell : Cell) (shift : Value) (pair : (Cell → Value) × Value) :
    (exchangeOne cell shift pair).1 cell = pair.2 :=
  Function.update_self _ _ _

theorem exchangeOne_snd (cell : Cell) (shift : Value) (pair : (Cell → Value) × Value) :
    (exchangeOne cell shift pair).2 = shift + pair.1 cell :=
  rfl

/-- **Exchange the cells `position label` (distinct) with the slots**: each cell takes its
slot's value, and each slot takes its cell's value shifted by `shift label`. -/
noncomputable def exchangeMany (position : Label → Cell) (hposition : Function.Injective position)
    (shift : Label → Value) :
    (Cell → Value) × (Label → Value) ≃ (Cell → Value) × (Label → Value) where
  toFun pair := (fun cell ↦ match Function.partialInv position cell with
      | some label => pair.2 label
      | none => pair.1 cell,
    fun label ↦ shift label + pair.1 (position label))
  invFun pair := (fun cell ↦ match Function.partialInv position cell with
      | some label => pair.2 label - shift label
      | none => pair.1 cell,
    fun label ↦ pair.1 (position label))
  left_inv pair := by
    refine Prod.ext (funext fun cell ↦ ?_) (funext fun label ↦ ?_)
    · cases hcell : Function.partialInv position cell with
      | none => simp only [hcell]
      | some label =>
        have hpos : position label = cell := (hposition.isPartialInv label cell).1 hcell
        subst hpos
        simp only [Function.partialInv_left hposition, add_sub_cancel_left]
    · simp only [Function.partialInv_left hposition]
  right_inv pair := by
    refine Prod.ext (funext fun cell ↦ ?_) (funext fun label ↦ ?_)
    · cases hcell : Function.partialInv position cell with
      | none => simp only [hcell]
      | some label =>
        have hpos : position label = cell := (hposition.isPartialInv label cell).1 hcell
        subst hpos
        simp only [Function.partialInv_left hposition]
    · simp only [Function.partialInv_left hposition, add_sub_cancel]

theorem exchangeMany_fst_of_notMem (position : Label → Cell)
    (hposition : Function.Injective position) (shift : Label → Value)
    (pair : (Cell → Value) × (Label → Value)) {cell : Cell}
    (hcell : ∀ label, position label ≠ cell) :
    (exchangeMany position hposition shift pair).1 cell = pair.1 cell := by
  have hnone : Function.partialInv position cell = none := by
    cases h : Function.partialInv position cell with
    | none => rfl
    | some label => exact absurd ((hposition.isPartialInv label cell).1 h) (hcell label)
  change (match Function.partialInv position cell with
    | some label => pair.2 label
    | none => pair.1 cell) = pair.1 cell
  rw [hnone]

theorem exchangeMany_fst_position (position : Label → Cell)
    (hposition : Function.Injective position) (shift : Label → Value)
    (pair : (Cell → Value) × (Label → Value)) (label : Label) :
    (exchangeMany position hposition shift pair).1 (position label) = pair.2 label := by
  change (match Function.partialInv position (position label) with
    | some label => pair.2 label
    | none => pair.1 (position label)) = pair.2 label
  rw [Function.partialInv_left hposition]

theorem exchangeMany_snd (position : Label → Cell) (hposition : Function.Injective position)
    (shift : Label → Value) (pair : (Cell → Value) × (Label → Value)) (label : Label) :
    (exchangeMany position hposition shift pair).2 label = shift label + pair.1 (position label) :=
  rfl

end exchange

/-! ## The rounds of a squeeze -/

section rounds

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity]

/-- **The capacity one round reads `rateKey` at**, from the state `state` entering the
permutation: the capacity of `inner (rate, capacity + capacityKeyIn rate)` shifted by
`capacityKeyOut` at its rate. -/
def roundCapacity (keys : SpongeKeys Rate Capacity) (inner : Equiv.Perm (Rate × Capacity))
    (state : Rate × Capacity) : Capacity :=
  (inner (state.1, state.2 + keys.capacityKeyIn state.1)).2 +
    keys.capacityKeyOut (inner (state.1, state.2 + keys.capacityKeyIn state.1)).1

/-- One round of two decompositions with the same capacity keys and the same `rateKey` at the
capacity the round reads agree. -/
theorem spongePerm_eq_of_rateKey_eq {keys keys' : SpongeKeys Rate Capacity}
    (hin : keys'.capacityKeyIn = keys.capacityKeyIn)
    (hout : keys'.capacityKeyOut = keys.capacityKeyOut) (inner : Equiv.Perm (Rate × Capacity))
    (state : Rate × Capacity)
    (h : keys'.rateKey (roundCapacity keys inner state) =
      keys.rateKey (roundCapacity keys inner state)) :
    spongePerm keys' inner state = spongePerm keys inner state := by
  rw [spongePerm_apply, spongePerm_apply, hin, hout]
  exact congrArg (fun rate ↦ (_ + rate, _)) h

/-- **The capacities read along the rounds** of absorbing `blocks` from `state`. -/
def roundCapacities (keys : SpongeKeys Rate Capacity) (inner : Equiv.Perm (Rate × Capacity)) :
    Rate × Capacity → List Rate → List Capacity
  | _, [] => []
  | state, block :: rest =>
    roundCapacity keys inner (state.1 + block, state.2) ::
      roundCapacities keys inner (absorbStep (spongePerm keys inner) state block) rest

/-- **Absorbing agrees** under two decompositions with the same capacity keys whose `rateKey`s
agree at every capacity the rounds read. -/
theorem absorbFrom_eq_of_rateKey_eq {keys keys' : SpongeKeys Rate Capacity}
    (hin : keys'.capacityKeyIn = keys.capacityKeyIn)
    (hout : keys'.capacityKeyOut = keys.capacityKeyOut) (inner : Equiv.Perm (Rate × Capacity))
    (state : Rate × Capacity) (blocks : List Rate)
    (h : ∀ capacity ∈ roundCapacities keys inner state blocks,
      keys'.rateKey capacity = keys.rateKey capacity) :
    absorbFrom (spongePerm keys' inner) state blocks =
      absorbFrom (spongePerm keys inner) state blocks := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
    rw [absorbFrom_cons, absorbFrom_cons, absorbStep, absorbStep,
      spongePerm_eq_of_rateKey_eq hin hout inner _ (h _ (List.mem_cons_self ..))]
    exact ih _ fun capacity hcapacity ↦ h capacity (List.mem_cons_of_mem _ hcapacity)

theorem spongeOutput_eq_of_rateKey_eq {keys keys' : SpongeKeys Rate Capacity}
    (hin : keys'.capacityKeyIn = keys.capacityKeyIn)
    (hout : keys'.capacityKeyOut = keys.capacityKeyOut) (inner : Equiv.Perm (Rate × Capacity))
    (blocks : List Rate)
    (h : ∀ capacity ∈ roundCapacities keys inner 0 blocks,
      keys'.rateKey capacity = keys.rateKey capacity) :
    spongeOutput (spongePerm keys' inner) blocks = spongeOutput (spongePerm keys inner) blocks := by
  rw [spongeOutput, spongeOutput, absorbBlocks, absorbBlocks,
    absorbFrom_eq_of_rateKey_eq hin hout inner 0 blocks h]


/-- **The inner rate of one round** from `state`: the rate of
`inner (rate, capacity + capacityKeyIn rate)`, to which the round adds `rateKey` at the capacity
it reads. -/
def roundRate (keys : SpongeKeys Rate Capacity) (inner : Equiv.Perm (Rate × Capacity))
    (state : Rate × Capacity) : Rate :=
  (inner (state.1, state.2 + keys.capacityKeyIn state.1)).1

/-- One round of the decomposed permutation: the inner rate plus `rateKey` at the capacity read,
and that capacity. -/
theorem spongePerm_apply_round (keys : SpongeKeys Rate Capacity)
    (inner : Equiv.Perm (Rate × Capacity)) (state : Rate × Capacity) :
    spongePerm keys inner state =
      (roundRate keys inner state + keys.rateKey (roundCapacity keys inner state),
        roundCapacity keys inner state) :=
  spongePerm_apply keys inner state

theorem roundCapacity_eq_of_keys {keys keys' : SpongeKeys Rate Capacity}
    (hin : keys'.capacityKeyIn = keys.capacityKeyIn)
    (hout : keys'.capacityKeyOut = keys.capacityKeyOut) (inner : Equiv.Perm (Rate × Capacity))
    (state : Rate × Capacity) :
    roundCapacity keys' inner state = roundCapacity keys inner state := by
  simp only [roundCapacity, hin, hout]

theorem roundRate_eq_of_keys {keys keys' : SpongeKeys Rate Capacity}
    (hin : keys'.capacityKeyIn = keys.capacityKeyIn) (inner : Equiv.Perm (Rate × Capacity))
    (state : Rate × Capacity) :
    roundRate keys' inner state = roundRate keys inner state := by
  simp only [roundRate, hin]

theorem roundCapacity_zero (keys : SpongeKeys Rate Capacity)
    (inner : Equiv.Perm (Rate × Capacity)) (block : Rate) :
    roundCapacity keys inner (block, 0) =
      (inner (block, keys.capacityKeyIn block)).2 +
        keys.capacityKeyOut (inner (block, keys.capacityKeyIn block)).1 := by
  simp only [roundCapacity, zero_add]

theorem roundRate_zero (keys : SpongeKeys Rate Capacity)
    (inner : Equiv.Perm (Rate × Capacity)) (block : Rate) :
    roundRate keys inner (block, 0) = (inner (block, keys.capacityKeyIn block)).1 := by
  simp only [roundRate, zero_add]

/-- A round on the zero block is the permutation. -/
theorem absorbStep_zero (φ : Equiv.Perm (Rate × Capacity)) (state : Rate × Capacity) :
    absorbStep φ state 0 = φ state := by
  rw [absorbStep, add_zero]

/-- Absorbing `k` zero blocks is `k` permutations. -/
theorem absorbFrom_replicate_zero (φ : Equiv.Perm (Rate × Capacity)) :
    ∀ (k : ℕ) (state : Rate × Capacity), absorbFrom φ state (List.replicate k 0) = φ^[k] state
  | 0, _ => rfl
  | k + 1, state => by
    rw [List.replicate_succ, absorbFrom_cons, absorbStep_zero, absorbFrom_replicate_zero φ k,
      Function.iterate_succ_apply]

/-- **The `k`-th squeezed block of a one-block call**: the rate of the `(k + 1)`-th iterate of
the permutation on the absorbed block. -/
theorem spongeOutput_singleton_replicate (φ : Equiv.Perm (Rate × Capacity)) (block : Rate)
    (k : ℕ) :
    spongeOutput φ ([block] ++ List.replicate k 0) = (φ^[k + 1] (block, 0)).1 := by
  rw [spongeOutput, absorbBlocks, List.singleton_append, absorbFrom_cons, absorbStep,
    absorbFrom_replicate_zero, Prod.fst_zero, Prod.snd_zero, zero_add,
    Function.iterate_succ_apply]

/-- **The chain of a squeeze**: the state entering round `k` of the squeeze from the absorbed
block `block`, when the rates squeezed by the earlier rounds are `outputs 0, …, outputs (k - 1)`:
round `0` enters at `(block, 0)`; round `k + 1` enters at `outputs k` and the capacity round `k`
read `rateKey` at. -/
def chainState (keys : SpongeKeys Rate Capacity) (inner : Equiv.Perm (Rate × Capacity))
    (block : Rate) (outputs : ℕ → Rate) : ℕ → Rate × Capacity
  | 0 => (block, 0)
  | k + 1 => (outputs k, roundCapacity keys inner (chainState keys inner block outputs k))

/-- The chain reads the outputs of the earlier rounds only. -/
theorem chainState_congr (keys : SpongeKeys Rate Capacity) (inner : Equiv.Perm (Rate × Capacity))
    (block : Rate) {outputs outputs' : ℕ → Rate} :
    ∀ k : ℕ, (∀ j < k, outputs j = outputs' j) →
      chainState keys inner block outputs k = chainState keys inner block outputs' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [chainState, chainState, h k (Nat.lt_succ_self k),
      chainState_congr keys inner block k fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

/-- The chain reads the capacity keys only. -/
theorem chainState_eq_of_keys {keys keys' : SpongeKeys Rate Capacity}
    (hin : keys'.capacityKeyIn = keys.capacityKeyIn)
    (hout : keys'.capacityKeyOut = keys.capacityKeyOut) (inner : Equiv.Perm (Rate × Capacity))
    (block : Rate) (outputs : ℕ → Rate) :
    ∀ k : ℕ, chainState keys' inner block outputs k = chainState keys inner block outputs k
  | 0 => rfl
  | k + 1 => by
    rw [chainState, chainState, chainState_eq_of_keys hin hout inner block outputs k,
      roundCapacity_eq_of_keys hin hout]

/-- **With the honest outputs the chain is the iterate**: when `outputs j` is the rate of the
`(j + 1)`-th iterate for every `j < k`, the state entering round `k` is the `k`-th iterate. -/
theorem chainState_iterate (keys : SpongeKeys Rate Capacity) (inner : Equiv.Perm (Rate × Capacity))
    (block : Rate) (outputs : ℕ → Rate) :
    ∀ k : ℕ, (∀ j < k, outputs j = ((spongePerm keys inner)^[j + 1] (block, 0)).1) →
      chainState keys inner block outputs k = (spongePerm keys inner)^[k] (block, 0)
  | 0, _ => rfl
  | k + 1, h => by
    rw [chainState, chainState_iterate keys inner block outputs k
      fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k),
      Function.iterate_succ_apply', spongePerm_apply_round]

end rounds

/-! ## The tables with slots -/

/-- **The blocks of the longest read**: every derivation is read to at most `shakeBytes`
bytes, `derivationBlocks` blocks of the squeeze. -/
def derivationBlocks : ℕ := (shakeBytes - 1) / 136 + 1

theorem derivationBlocks_pos : 0 < derivationBlocks := Nat.succ_pos _

/-- A read covers at most `derivationBlocks` blocks. -/
theorem ShakeRead.blocks_le (read : ShakeRead) : read.blocks ≤ derivationBlocks := by
  have := read.bytes_le
  unfold ShakeRead.blocks derivationBlocks
  omega

/-- Bit `t` of a read of `read.bytes` bytes lies in block `t / 1088 < derivationBlocks`. -/
theorem div_rateBits_lt_derivationBlocks {read : ShakeRead} {t : ℕ} (ht : t < 8 * read.bytes) :
    t / rateBits < derivationBlocks := by
  have := read.bytes_le
  rw [show rateBits = 1088 from rfl]
  unfold derivationBlocks
  omega

/-- Bit `t` of a read of `read.bytes` bytes lies in block `t / 1088 < read.blocks`. -/
theorem div_rateBits_lt_blocks {read : ShakeRead} {t : ℕ} (ht : t < 8 * read.bytes) :
    t / rateBits < read.blocks := by
  rw [show rateBits = 1088 from rfl]
  unfold ShakeRead.blocks
  omega

/-- The seed derivations other than the key derivation. -/
abbrev OtherDomain : Type := {domain : KeygenDomain // domain ≠ .keys ∧ Reachable domain}

/-- Another hidden derivation as a hidden derivation. -/
def OtherDomain.toHidden (domain : OtherDomain) : HiddenDomain := ⟨domain.1, domain.2.2⟩

instance instFintypeHiddenDomain : Fintype HiddenDomain := Subtype.fintype _

instance instDecidablePredOther :
    DecidablePred fun domain : KeygenDomain ↦ domain ≠ .keys ∧ Reachable domain :=
  fun _ ↦ instDecidableAnd

instance instFintypeOtherDomain : Fintype OtherDomain := Subtype.fintype _

/-- The slots of the other derivations: a fresh rate per squeeze round and derivation. -/
abbrev OtherSlots : Type := Fin derivationBlocks → OtherDomain → RateBits

/-- The slots: a fresh rate for the key derivation and the slots of the other derivations. -/
abbrev DerivationSlots : Type := RateBits × OtherSlots

/-- **A table with slots**: a decomposed table and the slots. The slots are drawn uniformly and
independently of the table and the game ignores them; the stages move the derivations'
outputs into them. The components are `θ.1.1` the keys, `θ.1.2.1` the inner permutation,
`θ.1.2.2` the seed, `θ.2.1` the key slot and `θ.2.2` the other slots (`θ.2.2 k domain` the slot
of squeeze round `k` of `domain`). -/
abbrev SlottedTable : Type := DecomposedTable × DerivationSlots

/-- **The cell of the key derivation**: `keyTag ‖ ADRS(9) ‖ S` with the SHAKE padding, a
function of the seed alone. -/
def keyCell (seed : MasterSeed) : RateBits :=
  blockBits (padBlock shakePadFirst (keygenHashInput keyTag .keys seed))

theorem HonestTable.seedCell_keys (L : HonestTable) : L.seedCell .keys = keyCell L.seed :=
  rfl

/-- **The absorbed cell of a seed derivation at a parameter**: `P ‖ ADRS ‖ S` with the SHAKE
padding. -/
def derivationCell (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    RateBits :=
  blockBits (padBlock (slotPadding (.keygen domain)) (keygenHashInput parameter domain seed))

theorem HonestTable.seedCell_eq (L : HonestTable) (domain : KeygenDomain) :
    L.seedCell domain = derivationCell (L.keygenParameter domain) domain L.seed :=
  rfl

theorem HonestTable.keygenParameter_of_ne (L : HonestTable) {domain : KeygenDomain}
    (h : domain ≠ .keys) : L.keygenParameter domain = L.parameter := by
  cases domain with
  | keys => exact absurd rfl h
  | _ => rfl

/-- The parameter read off the key derivation's slot: its first `n` bytes. -/
def slotParameter (slot : RateBits) : PublicParameter :=
  keyParameter (rateReading (ShakeRead.bytes .keys) HonestTable.keysBytes_le slot)

/-- **The honest output block `k` of a derivation**: the `k`-th rate squeezed after its cell
under the table's permutation. -/
def honestOutput (θ : SlottedTable) (domain : KeygenDomain) (k : ℕ) : RateBits :=
  ((spongePerm θ.1.1 θ.1.2.1)^[k + 1] ((decomposedTable θ.1).seedCell domain, 0)).1

/-- **The hidden positions** of a table: the capacity at which squeeze round `k` of a
derivation reads `rateKey`, at the table's own parameter. -/
def hiddenPosition (θ : SlottedTable) (domain : KeygenDomain) (k : ℕ) : CapacityBits :=
  roundCapacity θ.1.1 θ.1.2.1
    ((spongePerm θ.1.1 θ.1.2.1)^[k] ((decomposedTable θ.1).seedCell domain, 0))

theorem hiddenPosition_zero (θ : SlottedTable) (domain : KeygenDomain) :
    hiddenPosition θ domain 0 =
      hiddenCapacity θ.1.1 θ.1.2.1 ((decomposedTable θ.1).seedCell domain) :=
  roundCapacity_zero _ _ _

theorem hiddenPosition_keys (θ : SlottedTable) :
    hiddenPosition θ .keys 0 = hiddenCapacity θ.1.1 θ.1.2.1 (keyCell θ.1.2.2) :=
  hiddenPosition_zero θ .keys

/-- An honest output block is the inner rate of its round plus `rateKey` at its hidden
position. -/
theorem honestOutput_eq (θ : SlottedTable) (domain : KeygenDomain) (k : ℕ) :
    honestOutput θ domain k =
      roundRate θ.1.1 θ.1.2.1
          ((spongePerm θ.1.1 θ.1.2.1)^[k] ((decomposedTable θ.1).seedCell domain, 0)) +
        θ.1.1.rateKey (hiddenPosition θ domain k) := by
  rw [honestOutput, Function.iterate_succ_apply', spongePerm_apply_round]
  rfl

/-- **The good set of the seed stage**: the hidden positions of all derivations at all squeeze
rounds are pairwise distinct. -/
def GoodSeedStage (θ : SlottedTable) : Prop :=
  Function.Injective fun pair : HiddenDomain × Fin derivationBlocks ↦
    hiddenPosition θ pair.1.1 pair.2.val

instance instDecidableGoodSeedStage (θ : SlottedTable) : Decidable (GoodSeedStage θ) :=
  inferInstanceAs (Decidable (Function.Injective _))

/-! ### Stage 0: the key derivation -/

/-- The hidden capacity of the key derivation, from the data stage `0` preserves: the capacity
keys, the inner permutation and the seed. -/
def keyPosition (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) : CapacityBits :=
  hiddenCapacity ⟨capacityKeyIn, capacityKeyOut, fun _ ↦ 0⟩ inner (keyCell seed)

/-- The inner rate of the key derivation, from the data stage `0` preserves. -/
def keyShift (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) : RateBits :=
  innerRate ⟨capacityKeyIn, capacityKeyOut, fun _ ↦ 0⟩ inner (keyCell seed)

theorem keyPosition_eq (keys : SpongeKeys RateBits CapacityBits) (inner : Equiv.Perm SpongeState)
    (seed : MasterSeed) :
    keyPosition keys.capacityKeyIn keys.capacityKeyOut inner seed =
      hiddenCapacity keys inner (keyCell seed) :=
  rfl

theorem keyShift_eq (keys : SpongeKeys RateBits CapacityBits) (inner : Equiv.Perm SpongeState)
    (seed : MasterSeed) :
    keyShift keys.capacityKeyIn keys.capacityKeyOut inner seed =
      innerRate keys inner (keyCell seed) :=
  rfl

/-- **Stage 0**: exchange `rateKey` at the key derivation's hidden capacity with the key slot:
the cell takes the slot's value, the slot takes the derivation's output (the inner rate plus the
cell's value). The capacity keys, the inner permutation, the seed and the other slots are
unchanged. -/
noncomputable def keyStage : SlottedTable ≃ SlottedTable where
  toFun θ :=
    ((⟨θ.1.1.capacityKeyIn, θ.1.1.capacityKeyOut,
        (exchangeOne (keyPosition θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2)
          (keyShift θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2)
          (θ.1.1.rateKey, θ.2.1)).1⟩, θ.1.2.1, θ.1.2.2),
      ((exchangeOne (keyPosition θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2)
          (keyShift θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2)
          (θ.1.1.rateKey, θ.2.1)).2, θ.2.2))
  invFun θ :=
    ((⟨θ.1.1.capacityKeyIn, θ.1.1.capacityKeyOut,
        ((exchangeOne (keyPosition θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2)
          (keyShift θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2)).symm
          (θ.1.1.rateKey, θ.2.1)).1⟩, θ.1.2.1, θ.1.2.2),
      (((exchangeOne (keyPosition θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2)
          (keyShift θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2)).symm
          (θ.1.1.rateKey, θ.2.1)).2, θ.2.2))
  left_inv θ := by
    obtain ⟨⟨⟨capacityKeyIn, capacityKeyOut, rateKey⟩, inner, seed⟩, keySlot, otherSlots⟩ := θ
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv θ := by
    obtain ⟨⟨⟨capacityKeyIn, capacityKeyOut, rateKey⟩, inner, seed⟩, keySlot, otherSlots⟩ := θ
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem keyStage_capacityKeyIn (θ : SlottedTable) :
    (keyStage θ).1.1.capacityKeyIn = θ.1.1.capacityKeyIn :=
  rfl

theorem keyStage_capacityKeyOut (θ : SlottedTable) :
    (keyStage θ).1.1.capacityKeyOut = θ.1.1.capacityKeyOut :=
  rfl

theorem keyStage_inner (θ : SlottedTable) : (keyStage θ).1.2.1 = θ.1.2.1 :=
  rfl

theorem keyStage_seed (θ : SlottedTable) : (keyStage θ).1.2.2 = θ.1.2.2 :=
  rfl

theorem keyStage_otherSlots (θ : SlottedTable) : (keyStage θ).2.2 = θ.2.2 :=
  rfl

theorem keyStage_rateKey_of_ne (θ : SlottedTable) {capacity : CapacityBits}
    (h : capacity ≠ hiddenCapacity θ.1.1 θ.1.2.1 (keyCell θ.1.2.2)) :
    (keyStage θ).1.1.rateKey capacity = θ.1.1.rateKey capacity :=
  exchangeOne_fst_of_ne (keyPosition θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2)
    (keyShift θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2) (θ.1.1.rateKey, θ.2.1) h

theorem keyStage_rateKey_keyPosition (θ : SlottedTable) :
    (keyStage θ).1.1.rateKey (hiddenCapacity θ.1.1 θ.1.2.1 (keyCell θ.1.2.2)) = θ.2.1 :=
  exchangeOne_fst_self (keyPosition θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2)
    (keyShift θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2) (θ.1.1.rateKey, θ.2.1)

theorem keyStage_keySlot (θ : SlottedTable) :
    (keyStage θ).2.1 =
      innerRate θ.1.1 θ.1.2.1 (keyCell θ.1.2.2) +
        θ.1.1.rateKey (hiddenCapacity θ.1.1 θ.1.2.1 (keyCell θ.1.2.2)) :=
  rfl

/-- The key slot of stage `0` holds the key derivation's output block. -/
theorem keyStage_keySlot_eq_honestOutput (θ : SlottedTable) :
    (keyStage θ).2.1 = honestOutput θ .keys 0 := by
  rw [keyStage_keySlot, honestOutput_eq, hiddenPosition_keys, Function.iterate_zero_apply,
    roundRate_zero]
  rfl

/-- The parameter read off the key derivation's output is the table's. -/
theorem slotParameter_honestOutput (θ : SlottedTable) :
    slotParameter (honestOutput θ .keys 0) = (decomposedTable θ.1).parameter := by
  rw [← keyStage_keySlot_eq_honestOutput, keyStage_keySlot, slotParameter,
    SeededHashes.parameter, HonestTable.keysOutput_decomposedTable]
  rfl

/-! ### The block stages -/

/-- The slots of a derivation as the outputs of its squeeze rounds (`0` beyond the last
round). -/
def slotOutputs (slots : OtherSlots) (domain : OtherDomain) : ℕ → RateBits :=
  fun j ↦ if h : j < derivationBlocks then slots ⟨j, h⟩ domain else 0

theorem slotOutputs_of_lt (slots : OtherSlots) (domain : OtherDomain) {j : ℕ}
    (hj : j < derivationBlocks) : slotOutputs slots domain j = slots ⟨j, hj⟩ domain := by
  simp only [slotOutputs, hj, dite_true]

theorem slotOutputs_update_of_lt (slots : OtherSlots) (k : Fin derivationBlocks)
    (new : OtherDomain → RateBits) (domain : OtherDomain) {j : ℕ} (hj : j < k.val) :
    slotOutputs (Function.update slots k new) domain j = slotOutputs slots domain j := by
  have hjk : j < derivationBlocks := hj.trans k.isLt
  rw [slotOutputs_of_lt _ _ hjk, slotOutputs_of_lt _ _ hjk,
    Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hj))]

/-- The capacities the other derivations read `rateKey` at in squeeze round `k`, from the data
the block stage `k` preserves: the capacity keys, the inner permutation, the seed, the key slot
(the parameter of the derivations) and the slots of the earlier rounds. -/
def blockPositions (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (slots : OtherSlots) (k : ℕ) : OtherDomain → CapacityBits :=
  fun domain ↦ roundCapacity ⟨capacityKeyIn, capacityKeyOut, fun _ ↦ 0⟩ inner
    (chainState ⟨capacityKeyIn, capacityKeyOut, fun _ ↦ 0⟩ inner
      (derivationCell (slotParameter keySlot) domain.1 seed) (slotOutputs slots domain) k)

/-- The inner rates of the other derivations in squeeze round `k`, from the same data. -/
def blockShifts (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (slots : OtherSlots) (k : ℕ) : OtherDomain → RateBits :=
  fun domain ↦ roundRate ⟨capacityKeyIn, capacityKeyOut, fun _ ↦ 0⟩ inner
    (chainState ⟨capacityKeyIn, capacityKeyOut, fun _ ↦ 0⟩ inner
      (derivationCell (slotParameter keySlot) domain.1 seed) (slotOutputs slots domain) k)

theorem blockPositions_update (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (slots : OtherSlots) (k : Fin derivationBlocks) (new : OtherDomain → RateBits) :
    blockPositions capacityKeyIn capacityKeyOut inner seed keySlot (Function.update slots k new)
        k.val =
      blockPositions capacityKeyIn capacityKeyOut inner seed keySlot slots k.val := by
  funext domain
  simp only [blockPositions]
  rw [chainState_congr _ _ _ _ fun j hj ↦ slotOutputs_update_of_lt slots k new domain hj]

theorem blockShifts_update (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (slots : OtherSlots) (k : Fin derivationBlocks) (new : OtherDomain → RateBits) :
    blockShifts capacityKeyIn capacityKeyOut inner seed keySlot (Function.update slots k new)
        k.val =
      blockShifts capacityKeyIn capacityKeyOut inner seed keySlot slots k.val := by
  funext domain
  simp only [blockShifts]
  rw [chainState_congr _ _ _ _ fun j hj ↦ slotOutputs_update_of_lt slots k new domain hj]

/-- **The guarded exchange of a block stage**: the exchange when the positions are distinct, the
identity otherwise. -/
noncomputable def blockExchange (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (slots : OtherSlots) (k : ℕ) :
    (CapacityBits → RateBits) × (OtherDomain → RateBits) ≃
      (CapacityBits → RateBits) × (OtherDomain → RateBits) :=
  open scoped Classical in
  if hposition : Function.Injective
      (blockPositions capacityKeyIn capacityKeyOut inner seed keySlot slots k) then
    exchangeMany _ hposition (blockShifts capacityKeyIn capacityKeyOut inner seed keySlot slots k)
  else Equiv.refl _

theorem blockExchange_of_injective (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (slots : OtherSlots) (k : ℕ)
    (hposition : Function.Injective
      (blockPositions capacityKeyIn capacityKeyOut inner seed keySlot slots k)) :
    blockExchange capacityKeyIn capacityKeyOut inner seed keySlot slots k =
      exchangeMany _ hposition
        (blockShifts capacityKeyIn capacityKeyOut inner seed keySlot slots k) := by
  classical
  rw [blockExchange, dite_eq_left hposition]

theorem blockExchange_update (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (slots : OtherSlots) (k : Fin derivationBlocks) (new : OtherDomain → RateBits) :
    blockExchange capacityKeyIn capacityKeyOut inner seed keySlot (Function.update slots k new)
        k.val =
      blockExchange capacityKeyIn capacityKeyOut inner seed keySlot slots k.val := by
  simp only [blockExchange, blockPositions_update, blockShifts_update]

/-- **A block stage**: exchange `rateKey` at the capacities the other derivations read in squeeze
round `k` with their slots of round `k`, when those capacities are distinct. The capacity keys,
the inner permutation, the seed, the key slot and the slots of the other rounds are unchanged. -/
noncomputable def blockStage (k : Fin derivationBlocks) : SlottedTable ≃ SlottedTable where
  toFun θ :=
    ((⟨θ.1.1.capacityKeyIn, θ.1.1.capacityKeyOut,
        (blockExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1 θ.2.2 k.val
          (θ.1.1.rateKey, θ.2.2 k)).1⟩, θ.1.2.1, θ.1.2.2),
      (θ.2.1, Function.update θ.2.2 k
        (blockExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1 θ.2.2 k.val
          (θ.1.1.rateKey, θ.2.2 k)).2))
  invFun θ :=
    ((⟨θ.1.1.capacityKeyIn, θ.1.1.capacityKeyOut,
        ((blockExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1 θ.2.2
          k.val).symm (θ.1.1.rateKey, θ.2.2 k)).1⟩, θ.1.2.1, θ.1.2.2),
      (θ.2.1, Function.update θ.2.2 k
        ((blockExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1 θ.2.2
          k.val).symm (θ.1.1.rateKey, θ.2.2 k)).2))
  left_inv θ := by
    obtain ⟨⟨⟨capacityKeyIn, capacityKeyOut, rateKey⟩, inner, seed⟩, keySlot, slots⟩ := θ
    simp only [Function.update_self, blockExchange_update, Prod.mk.eta, Equiv.symm_apply_apply,
      Function.update_idem, Function.update_eq_self]
  right_inv θ := by
    obtain ⟨⟨⟨capacityKeyIn, capacityKeyOut, rateKey⟩, inner, seed⟩, keySlot, slots⟩ := θ
    simp only [Function.update_self, blockExchange_update, Prod.mk.eta, Equiv.apply_symm_apply,
      Function.update_idem, Function.update_eq_self]

theorem blockStage_capacityKeyIn (k : Fin derivationBlocks) (θ : SlottedTable) :
    (blockStage k θ).1.1.capacityKeyIn = θ.1.1.capacityKeyIn :=
  rfl

theorem blockStage_capacityKeyOut (k : Fin derivationBlocks) (θ : SlottedTable) :
    (blockStage k θ).1.1.capacityKeyOut = θ.1.1.capacityKeyOut :=
  rfl

theorem blockStage_inner (k : Fin derivationBlocks) (θ : SlottedTable) :
    (blockStage k θ).1.2.1 = θ.1.2.1 :=
  rfl

theorem blockStage_seed (k : Fin derivationBlocks) (θ : SlottedTable) :
    (blockStage k θ).1.2.2 = θ.1.2.2 :=
  rfl

theorem blockStage_keySlot (k : Fin derivationBlocks) (θ : SlottedTable) :
    (blockStage k θ).2.1 = θ.2.1 :=
  rfl

theorem blockStage_otherSlots_of_ne (k : Fin derivationBlocks) (θ : SlottedTable)
    {j : Fin derivationBlocks} (hj : j ≠ k) : (blockStage k θ).2.2 j = θ.2.2 j :=
  Function.update_of_ne hj _ _

section injective

variable (k : Fin derivationBlocks) (θ : SlottedTable)
  (hposition : Function.Injective
    (blockPositions θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1 θ.2.2 k.val))
include hposition

theorem blockStage_rateKey_of_notMem {capacity : CapacityBits}
    (h : ∀ domain : OtherDomain,
      blockPositions θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1 θ.2.2 k.val
        domain ≠ capacity) :
    (blockStage k θ).1.1.rateKey capacity = θ.1.1.rateKey capacity := by
  change (blockExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1 θ.2.2 k.val
    (θ.1.1.rateKey, θ.2.2 k)).1 capacity = _
  rw [blockExchange_of_injective _ _ _ _ _ _ _ hposition]
  exact exchangeMany_fst_of_notMem _ hposition _ _ h

theorem blockStage_otherSlots_self (domain : OtherDomain) :
    (blockStage k θ).2.2 k domain =
      blockShifts θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1 θ.2.2 k.val
          domain +
        θ.1.1.rateKey (blockPositions θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2
          θ.2.1 θ.2.2 k.val domain) := by
  change (Function.update θ.2.2 k (blockExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1
    θ.1.2.2 θ.2.1 θ.2.2 k.val (θ.1.1.rateKey, θ.2.2 k)).2) k domain = _
  rw [Function.update_self, blockExchange_of_injective _ _ _ _ _ _ _ hposition]
  rfl

end injective

/-- **The block stages `0, …, n - 1`**, in order. -/
noncomputable def blockStages : ℕ → SlottedTable ≃ SlottedTable
  | 0 => Equiv.refl _
  | n + 1 =>
    if h : n < derivationBlocks then (blockStages n).trans (blockStage ⟨n, h⟩) else blockStages n

theorem blockStages_succ_of_lt {n : ℕ} (h : n < derivationBlocks) (θ : SlottedTable) :
    blockStages (n + 1) θ = blockStage ⟨n, h⟩ (blockStages n θ) := by
  rw [blockStages, dite_eq_left h]
  rfl

theorem blockStages_succ_of_not_lt {n : ℕ} (h : ¬ n < derivationBlocks) (θ : SlottedTable) :
    blockStages (n + 1) θ = blockStages n θ := by
  rw [blockStages, dite_eq_right h]

theorem blockStages_capacityKeyIn : ∀ (n : ℕ) (θ : SlottedTable),
    (blockStages n θ).1.1.capacityKeyIn = θ.1.1.capacityKeyIn
  | 0, _ => rfl
  | n + 1, θ => by
    by_cases h : n < derivationBlocks
    · rw [blockStages_succ_of_lt h, blockStage_capacityKeyIn, blockStages_capacityKeyIn n]
    · rw [blockStages_succ_of_not_lt h, blockStages_capacityKeyIn n]

theorem blockStages_capacityKeyOut : ∀ (n : ℕ) (θ : SlottedTable),
    (blockStages n θ).1.1.capacityKeyOut = θ.1.1.capacityKeyOut
  | 0, _ => rfl
  | n + 1, θ => by
    by_cases h : n < derivationBlocks
    · rw [blockStages_succ_of_lt h, blockStage_capacityKeyOut, blockStages_capacityKeyOut n]
    · rw [blockStages_succ_of_not_lt h, blockStages_capacityKeyOut n]

theorem blockStages_inner : ∀ (n : ℕ) (θ : SlottedTable), (blockStages n θ).1.2.1 = θ.1.2.1
  | 0, _ => rfl
  | n + 1, θ => by
    by_cases h : n < derivationBlocks
    · rw [blockStages_succ_of_lt h, blockStage_inner, blockStages_inner n]
    · rw [blockStages_succ_of_not_lt h, blockStages_inner n]

theorem blockStages_seed : ∀ (n : ℕ) (θ : SlottedTable), (blockStages n θ).1.2.2 = θ.1.2.2
  | 0, _ => rfl
  | n + 1, θ => by
    by_cases h : n < derivationBlocks
    · rw [blockStages_succ_of_lt h, blockStage_seed, blockStages_seed n]
    · rw [blockStages_succ_of_not_lt h, blockStages_seed n]

theorem blockStages_keySlot : ∀ (n : ℕ) (θ : SlottedTable), (blockStages n θ).2.1 = θ.2.1
  | 0, _ => rfl
  | n + 1, θ => by
    by_cases h : n < derivationBlocks
    · rw [blockStages_succ_of_lt h, blockStage_keySlot, blockStages_keySlot n]
    · rw [blockStages_succ_of_not_lt h, blockStages_keySlot n]

/-! ### The seed stage and the split -/

/-- **The seed stage**: stage `0`, then the block stages. -/
noncomputable def seedStage : SlottedTable ≃ SlottedTable :=
  keyStage.trans (blockStages derivationBlocks)

theorem seedStage_apply (θ : SlottedTable) :
    seedStage θ = blockStages derivationBlocks (keyStage θ) :=
  rfl

theorem seedStage_capacityKeyIn (θ : SlottedTable) :
    (seedStage θ).1.1.capacityKeyIn = θ.1.1.capacityKeyIn := by
  rw [seedStage_apply, blockStages_capacityKeyIn, keyStage_capacityKeyIn]

theorem seedStage_capacityKeyOut (θ : SlottedTable) :
    (seedStage θ).1.1.capacityKeyOut = θ.1.1.capacityKeyOut := by
  rw [seedStage_apply, blockStages_capacityKeyOut, keyStage_capacityKeyOut]

theorem seedStage_inner (θ : SlottedTable) : (seedStage θ).1.2.1 = θ.1.2.1 := by
  rw [seedStage_apply, blockStages_inner, keyStage_inner]

theorem seedStage_seed (θ : SlottedTable) : (seedStage θ).1.2.2 = θ.1.2.2 := by
  rw [seedStage_apply, blockStages_seed, keyStage_seed]

/-- The key slot holds the key derivation's output. -/
theorem seedStage_keySlot (θ : SlottedTable) : (seedStage θ).2.1 = honestOutput θ .keys 0 := by
  rw [seedStage_apply, blockStages_keySlot, keyStage_keySlot_eq_honestOutput]

/-- **The key derivation is read off the key slot.** -/
theorem keysOutput_eq_keySlot (θ : SlottedTable) :
    (decomposedTable θ.1).keysOutput =
      rateReading (ShakeRead.bytes .keys) HonestTable.keysBytes_le (seedStage θ).2.1 := by
  rw [seedStage_keySlot, ← keyStage_keySlot_eq_honestOutput, keyStage_keySlot,
    HonestTable.keysOutput_decomposedTable]
  rfl

/-- **The public part**: the keys, the inner permutation and the slots. -/
abbrev PublicTable : Type :=
  SpongeKeys RateBits CapacityBits × Equiv.Perm SpongeState × DerivationSlots

/-- A table with slots as its public part and its seed. -/
def seedSplit : SlottedTable ≃ PublicTable × MasterSeed where
  toFun θ := ((θ.1.1, θ.1.2.1, θ.2), θ.1.2.2)
  invFun pair := ((pair.1.1, pair.1.2.1, pair.2), pair.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The reparametrization hiding the seed**: the seed stage, then the split. Its hidden
coordinate is the seed (`seedReparam_snd`), so the seed is uniform and independent of the
public part. -/
noncomputable def seedReparam : SlottedTable ≃ PublicTable × MasterSeed :=
  seedStage.trans seedSplit

theorem seedReparam_snd (θ : SlottedTable) : (seedReparam θ).2 = θ.1.2.2 :=
  seedStage_seed θ

theorem seedReparam_fst (θ : SlottedTable) :
    (seedReparam θ).1 = ((seedStage θ).1.1, (seedStage θ).1.2.1, (seedStage θ).2) :=
  rfl

/-! ### The transfer facts -/

/-- **The invariant of the block stages**: after the stages of the rounds before `n` on
`keyStage θ`, the table `θ'` has the capacity keys, the inner permutation and the seed of `θ`,
its key slot holds the key derivation's output, its `rateKey` agrees with `θ`'s off the key
position and the hidden positions of the rounds before `n`, and its slots of the rounds before
`n` hold the honest output blocks. -/
structure StagesInvariant (θ : SlottedTable) (n : ℕ) (θ' : SlottedTable) : Prop where
  capacityKeyIn : θ'.1.1.capacityKeyIn = θ.1.1.capacityKeyIn
  capacityKeyOut : θ'.1.1.capacityKeyOut = θ.1.1.capacityKeyOut
  inner : θ'.1.2.1 = θ.1.2.1
  seed : θ'.1.2.2 = θ.1.2.2
  keySlot : θ'.2.1 = honestOutput θ .keys 0
  rateKey : ∀ capacity : CapacityBits, hiddenPosition θ .keys 0 ≠ capacity →
    (∀ (domain : OtherDomain) (j : ℕ), j < n → hiddenPosition θ domain.1 j ≠ capacity) →
    θ'.1.1.rateKey capacity = θ.1.1.rateKey capacity
  slots : ∀ (domain : OtherDomain) (j : Fin derivationBlocks), j.val < n →
    θ'.2.2 j domain = honestOutput θ domain.1 j.val

/-- Stage `0` establishes the invariant before round `0`. -/
theorem stagesInvariant_keyStage (θ : SlottedTable) : StagesInvariant θ 0 (keyStage θ) where
  capacityKeyIn := rfl
  capacityKeyOut := rfl
  inner := rfl
  seed := rfl
  keySlot := keyStage_keySlot_eq_honestOutput θ
  rateKey capacity hkey _ := by
    rw [hiddenPosition_keys] at hkey
    exact keyStage_rateKey_of_ne θ hkey.symm
  slots _ _ hj := absurd hj (Nat.not_lt_zero _)

/-- Under the invariant before round `k`, the cell of another derivation at the parameter read
off the key slot is the table's cell. -/
theorem derivationCell_of_stagesInvariant {θ : SlottedTable} {n : ℕ} {θ' : SlottedTable}
    (hinv : StagesInvariant θ n θ') (domain : OtherDomain) :
    derivationCell (slotParameter θ'.2.1) domain.1 θ'.1.2.2 =
      (decomposedTable θ.1).seedCell domain.1 := by
  rw [hinv.keySlot, slotParameter_honestOutput, hinv.seed, HonestTable.seedCell_eq,
    HonestTable.keygenParameter_of_ne _ domain.2.1]
  rfl

/-- Under the invariant before round `k`, the chain stage `k` computes from the slots enters
round `k` at the honest state. -/
theorem chainState_of_stagesInvariant {θ : SlottedTable} {θ' : SlottedTable}
    (k : Fin derivationBlocks) (hinv : StagesInvariant θ k.val θ') (domain : OtherDomain) :
    chainState ⟨θ'.1.1.capacityKeyIn, θ'.1.1.capacityKeyOut, fun _ ↦ 0⟩ θ'.1.2.1
        (derivationCell (slotParameter θ'.2.1) domain.1 θ'.1.2.2) (slotOutputs θ'.2.2 domain)
        k.val =
      (spongePerm θ.1.1 θ.1.2.1)^[k.val] ((decomposedTable θ.1).seedCell domain.1, 0) := by
  rw [chainState_eq_of_keys (keys := θ.1.1)
      (keys' := ⟨θ'.1.1.capacityKeyIn, θ'.1.1.capacityKeyOut, fun _ ↦ 0⟩) hinv.capacityKeyIn
      hinv.capacityKeyOut, hinv.inner,
    derivationCell_of_stagesInvariant hinv domain]
  refine chainState_iterate _ _ _ _ k.val fun j hj ↦ ?_
  have hjd : j < derivationBlocks := hj.trans k.isLt
  rw [slotOutputs_of_lt _ _ hjd, hinv.slots domain ⟨j, hjd⟩ hj]
  rfl

/-- Under the invariant before round `k`, the positions stage `k` computes are the hidden
positions of round `k`. -/
theorem blockPositions_of_stagesInvariant {θ : SlottedTable} {θ' : SlottedTable}
    (k : Fin derivationBlocks) (hinv : StagesInvariant θ k.val θ') (domain : OtherDomain) :
    blockPositions θ'.1.1.capacityKeyIn θ'.1.1.capacityKeyOut θ'.1.2.1 θ'.1.2.2 θ'.2.1 θ'.2.2
      k.val domain = hiddenPosition θ domain.1 k.val := by
  simp only [blockPositions]
  rw [chainState_of_stagesInvariant k hinv domain,
    roundCapacity_eq_of_keys (keys := θ.1.1)
      (keys' := ⟨θ'.1.1.capacityKeyIn, θ'.1.1.capacityKeyOut, fun _ ↦ 0⟩) hinv.capacityKeyIn
      hinv.capacityKeyOut, hinv.inner]
  rfl

/-- Under the invariant before round `k`, the shifts stage `k` computes are the inner rates of
round `k`. -/
theorem blockShifts_of_stagesInvariant {θ : SlottedTable} {θ' : SlottedTable}
    (k : Fin derivationBlocks) (hinv : StagesInvariant θ k.val θ') (domain : OtherDomain) :
    blockShifts θ'.1.1.capacityKeyIn θ'.1.1.capacityKeyOut θ'.1.2.1 θ'.1.2.2 θ'.2.1 θ'.2.2
      k.val domain =
      roundRate θ.1.1 θ.1.2.1
        ((spongePerm θ.1.1 θ.1.2.1)^[k.val] ((decomposedTable θ.1).seedCell domain.1, 0)) := by
  simp only [blockShifts]
  rw [chainState_of_stagesInvariant k hinv domain,
    roundRate_eq_of_keys (keys := θ.1.1)
      (keys' := ⟨θ'.1.1.capacityKeyIn, θ'.1.1.capacityKeyOut, fun _ ↦ 0⟩) hinv.capacityKeyIn,
    hinv.inner]

section good

variable {θ : SlottedTable} (hgood : GoodSeedStage θ)
include hgood

/-- On the good set, two hidden positions are equal only at the same derivation and round. -/
theorem GoodSeedStage.eq_of_hiddenPosition_eq {domain domain' : HiddenDomain}
    {k k' : Fin derivationBlocks}
    (h : hiddenPosition θ domain.1 k.val = hiddenPosition θ domain'.1 k'.val) :
    domain = domain' ∧ k = k' :=
  Prod.mk.inj (hgood (a₁ := (domain, k)) (a₂ := (domain', k')) h)

/-- **The block stages keep the invariant**: on the good set, after the stages of the rounds
before `n ≤ derivationBlocks`, the invariant before round `n` holds. -/
theorem stagesInvariant_blockStages :
    ∀ n : ℕ, n ≤ derivationBlocks → StagesInvariant θ n (blockStages n (keyStage θ))
  | 0, _ => stagesInvariant_keyStage θ
  | n + 1, hn => by
    have hlt : n < derivationBlocks := hn
    have hinv := stagesInvariant_blockStages n hlt.le
    rw [blockStages_succ_of_lt hlt]
    have hpos := blockPositions_of_stagesInvariant (θ := θ) ⟨n, hlt⟩ hinv
    have hinj : Function.Injective (blockPositions (blockStages n (keyStage θ)).1.1.capacityKeyIn
        (blockStages n (keyStage θ)).1.1.capacityKeyOut (blockStages n (keyStage θ)).1.2.1
        (blockStages n (keyStage θ)).1.2.2 (blockStages n (keyStage θ)).2.1
        (blockStages n (keyStage θ)).2.2 n) := by
      intro domain domain' h
      rw [hpos, hpos] at h
      have heq : domain.toHidden = domain'.toHidden :=
        (hgood.eq_of_hiddenPosition_eq (domain := domain.toHidden) (domain' := domain'.toHidden)
          h).1
      exact Subtype.ext (congrArg (fun d : HiddenDomain ↦ d.1) heq)
    exact {
      capacityKeyIn := by rw [blockStage_capacityKeyIn, hinv.capacityKeyIn]
      capacityKeyOut := by rw [blockStage_capacityKeyOut, hinv.capacityKeyOut]
      inner := by rw [blockStage_inner, hinv.inner]
      seed := by rw [blockStage_seed, hinv.seed]
      keySlot := by rw [blockStage_keySlot, hinv.keySlot]
      rateKey := fun capacity hkey hpositions ↦ by
        rw [blockStage_rateKey_of_notMem ⟨n, hlt⟩ _ hinj fun domain ↦ by
          rw [hpos]
          exact hpositions domain n (Nat.lt_succ_self n)]
        exact hinv.rateKey capacity hkey fun domain j hj ↦
          hpositions domain j (Nat.lt_succ_of_lt hj)
      slots := fun domain j hj ↦ by
        by_cases hjn : j = ⟨n, hlt⟩
        · subst hjn
          rw [blockStage_otherSlots_self _ _ hinj, blockShifts_of_stagesInvariant _ hinv, hpos,
            hinv.rateKey _ ?_ ?_, honestOutput_eq]
          · intro h
            have heq : (⟨.keys, reachable_keys⟩ : HiddenDomain) = domain.toHidden :=
              (hgood.eq_of_hiddenPosition_eq (domain := ⟨.keys, reachable_keys⟩)
                (domain' := domain.toHidden) (k := ⟨0, derivationBlocks_pos⟩) (k' := ⟨n, hlt⟩)
                h).1
            exact domain.2.1 (congrArg (fun d : HiddenDomain ↦ d.1) heq).symm
          · intro domain' j hj h
            have hjd : j < derivationBlocks := hj.trans hlt
            have := (hgood.eq_of_hiddenPosition_eq (domain := domain'.toHidden)
              (domain' := domain.toHidden) (k := ⟨j, hjd⟩) (k' := ⟨n, hlt⟩) h).2
            exact absurd (congrArg Fin.val this) (Nat.ne_of_lt hj)
        · rw [blockStage_otherSlots_of_ne _ _ hjn]
          exact hinv.slots domain j
            (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun h ↦ hjn (Fin.ext h)) }

/-- The invariant after all stages. -/
theorem stagesInvariant_seedStage : StagesInvariant θ derivationBlocks (seedStage θ) :=
  stagesInvariant_blockStages hgood derivationBlocks le_rfl

/-- Off the positions the stage moves (the key position and the other derivations' rounds),
`rateKey` is unchanged by the seed stage. -/
theorem seedStage_rateKey_of_notMem {capacity : CapacityBits}
    (h : hiddenPosition θ .keys 0 ≠ capacity ∧
      ∀ (domain : OtherDomain) (k : Fin derivationBlocks),
        hiddenPosition θ domain.1 k.val ≠ capacity) :
    (seedStage θ).1.1.rateKey capacity = θ.1.1.rateKey capacity :=
  (stagesInvariant_seedStage hgood).rateKey capacity h.1 fun domain j hj ↦ h.2 domain ⟨j, hj⟩

/-- **A slot of another derivation holds that derivation's output block.** -/
theorem seedStage_otherSlot (domain : OtherDomain) (k : Fin derivationBlocks) :
    (seedStage θ).2.2 k domain = honestOutput θ domain.1 k.val :=
  (stagesInvariant_seedStage hgood).slots domain k k.isLt

end good

/-- **The reading of a derivation off its slots**, to the bytes of `read`: bit `t < 8 · bytes` is
bit `t % 1088` of the slot of round `t / 1088`. -/
def slotsReading (slots : OtherSlots) (domain : OtherDomain) (read : ShakeRead) : ShakeOutput :=
  (bitsEquiv shakeOutputBits).symm fun t ↦
    if ht : t.val < 8 * read.bytes then
      slots ⟨t.val / rateBits, div_rateBits_lt_derivationBlocks ht⟩ domain
        ⟨t.val % rateBits, Nat.mod_lt _ (by decide)⟩
    else 0

/-- **A SHAKE256 derivation (the chain starts, the FORS secrets, the surrogates) is read off its
slots.** -/
theorem secrets_eq_slots {θ : SlottedTable} (hgood : GoodSeedStage θ) (domain : OtherDomain)
    (read : ShakeRead) :
    (decomposedTable θ.1).secrets read domain.1 = slotsReading (seedStage θ).2.2 domain read := by
  rw [SeededHashes.secrets,
    HonestTable.shakeValue_of_lt _ _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide),
    decomposedTable_view]
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [getLsbD_squeezeReading _ _ _ _ ht, slotsReading, getLsbD_bitsEquiv_symm _ _ t ht]
  by_cases hlt : t < 8 * read.bytes
  · simp only [hlt, true_and, dite_true]
    rw [seedStage_otherSlot hgood, honestOutput, spongeOutput_singleton_replicate,
      HonestTable.seedCell_eq, HonestTable.keygenParameter_of_ne _ domain.2.1]
    rfl
  · simp [hlt]

/-! ## Sponge values off the changed capacities -/

/-- **Keccak-256 agrees** under two decompositions with the same capacity keys whose `rateKey`s
agree at the capacities the call's rounds read. -/
theorem keccakValue_decomposedTable_eq {keys keys' : SpongeKeys RateBits CapacityBits}
    (hin : keys'.capacityKeyIn = keys.capacityKeyIn)
    (hout : keys'.capacityKeyOut = keys.capacityKeyOut) (inner : Equiv.Perm SpongeState)
    (seed : MasterSeed) (input : HashInput)
    (h : ∀ capacity ∈ roundCapacities keys inner 0 (blocks padFirst input),
      keys'.rateKey capacity = keys.rateKey capacity) :
    (decomposedTable (keys', inner, seed)).keccakValue input =
      (decomposedTable (keys, inner, seed)).keccakValue input := by
  rw [HonestTable.keccakValue_eq, HonestTable.keccakValue_eq, decomposedTable_view,
    decomposedTable_view, spongeOutput_eq_of_rateKey_eq hin hout inner _ h]

/-- **SHAKE256 agrees** under two decompositions with the same capacity keys whose `rateKey`s
agree at the capacities the call's rounds read, the squeeze rounds of the read included. -/
theorem shakeValue_decomposedTable_eq {keys keys' : SpongeKeys RateBits CapacityBits}
    (hin : keys'.capacityKeyIn = keys.capacityKeyIn)
    (hout : keys'.capacityKeyOut = keys.capacityKeyOut) (inner : Equiv.Perm SpongeState)
    (seed : MasterSeed) (input : HashInput) (read : ShakeRead)
    (h : ∀ k < read.blocks, ∀ capacity ∈ roundCapacities keys inner 0
      (blocks shakePadFirst input ++ List.replicate k 0),
      keys'.rateKey capacity = keys.rateKey capacity) :
    (decomposedTable (keys', inner, seed)).shakeValue input read =
      (decomposedTable (keys, inner, seed)).shakeValue input read := by
  rw [HonestTable.shakeValue_eq, HonestTable.shakeValue_eq, decomposedTable_view,
    decomposedTable_view]
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [getLsbD_squeezeReading _ _ _ _ ht, getLsbD_squeezeReading _ _ _ _ ht]
  by_cases hlt : t < 8 * read.bytes
  · simp only [hlt, true_and]
    rw [spongeOutput_eq_of_rateKey_eq hin hout inner _ (h _ (div_rateBits_lt_blocks hlt))]
  · simp [hlt]

/-- **The public hash values of the seed stage.** On the good set, a Keccak-256 call none of whose
rounds reads `rateKey` at a hidden position has the same value under the staged keys as under the
table's. -/
theorem keccakValue_seedStage_eq {θ : SlottedTable} (hgood : GoodSeedStage θ) (input : HashInput)
    (h : ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0 (blocks padFirst input),
      hiddenPosition θ .keys 0 ≠ capacity ∧
        ∀ (domain : OtherDomain) (k : Fin derivationBlocks),
          hiddenPosition θ domain.1 k.val ≠ capacity) :
    (decomposedTable ((seedStage θ).1.1, θ.1.2.1, θ.1.2.2)).keccakValue input =
      (decomposedTable θ.1).keccakValue input :=
  keccakValue_decomposedTable_eq (seedStage_capacityKeyIn θ) (seedStage_capacityKeyOut θ) θ.1.2.1
    θ.1.2.2 input fun capacity hcapacity ↦ seedStage_rateKey_of_notMem hgood (h capacity hcapacity)

/-- On the good set, a SHAKE256 call none of whose rounds, the squeeze rounds of its read
included, reads `rateKey` at a hidden position has the same value under the staged keys as under
the table's. -/
theorem shakeValue_seedStage_eq {θ : SlottedTable} (hgood : GoodSeedStage θ) (input : HashInput)
    (read : ShakeRead)
    (h : ∀ k < read.blocks, ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0
      (blocks shakePadFirst input ++ List.replicate k 0),
      hiddenPosition θ .keys 0 ≠ capacity ∧
        ∀ (domain : OtherDomain) (k : Fin derivationBlocks),
          hiddenPosition θ domain.1 k.val ≠ capacity) :
    (decomposedTable ((seedStage θ).1.1, θ.1.2.1, θ.1.2.2)).shakeValue input read =
      (decomposedTable θ.1).shakeValue input read :=
  shakeValue_decomposedTable_eq (seedStage_capacityKeyIn θ) (seedStage_capacityKeyOut θ) θ.1.2.1
    θ.1.2.2 input read fun k hk capacity hcapacity ↦
      seedStage_rateKey_of_notMem hgood (h k hk capacity hcapacity)

/-! ## Averaging over the tables with slots -/

/-- The uniform average of a function of the first coordinate. -/
theorem inv_card_mul_sum_fst {α γ : Type} [Fintype α] [Fintype γ] [Nonempty γ] (f : α → ℝ≥0∞) :
    (Fintype.card (α × γ) : ℝ≥0∞)⁻¹ * ∑ pair : α × γ, f pair.1 =
      (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a, f a := by
  have hγ : (Fintype.card γ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hγ)]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [mul_assoc, ← mul_assoc (_ : ℝ≥0∞)⁻¹ (Fintype.card γ : ℝ≥0∞),
    ENNReal.inv_mul_cancel hγ (ENNReal.natCast_ne_top _), one_mul]

/-- **The slots average out**: the uniform average over the tables with slots of a function of
the table is the uniform average over the decomposed tables. -/
theorem inv_card_mul_sum_slottedTable (f : DecomposedTable → ℝ≥0∞) :
    (Fintype.card SlottedTable : ℝ≥0∞)⁻¹ * ∑ θ : SlottedTable, f θ.1 =
      (Fintype.card DecomposedTable : ℝ≥0∞)⁻¹ * ∑ θ : DecomposedTable, f θ :=
  inv_card_mul_sum_fst f

section view

variable {Memory : Type} [Fintype Memory] [DecidableEq Memory] {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- **The seed-level view lemma at the seed stage.** If, on the tables with slots of `G`, the
run is the program `x p` from `ρ p` for the public part `p` of `seedReparam`, the hidden mass of
the `j`-th call of the programmed runtime at the cells holding the table's seed, averaged over
the tables with slots, is at most `2^-256` plus the fraction of tables outside `G`. -/
theorem avg_hiddenMass_seedCells_seedReparam_le (memory₀ : Memory)
    (xθ : SlottedTable → QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρθ : SlottedTable → Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
      (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρθ : ∀ θ, (ρθ θ).PosSemidef) (hρθ₁ : ∀ θ, ENNReal.ofReal (ρθ θ).trace.re ≤ 1)
    (x : PublicTable → QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρ : PublicTable → Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
      (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρ : ∀ p, (ρ p).PosSemidef) (hρ₁ : ∀ p, ENNReal.ofReal (ρ p).trace.re ≤ 1)
    (G : Finset SlottedTable)
    (hG : ∀ θ ∈ G, xθ θ = x (seedReparam θ).1 ∧ ρθ θ = ρ (seedReparam θ).1) (j : ℕ) :
    (Fintype.card SlottedTable : ℝ≥0∞)⁻¹ *
        ∑ θ, (programmedRuntime RateBits CapacityBits memory₀).queryWeight I
          (hiddenMass (seedHiddenCells θ.1.2.2)) (xθ θ) (ρθ θ) j ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ +
        (Fintype.card SlottedTable : ℝ≥0∞)⁻¹ *
          ((Fintype.card SlottedTable - G.card : ℕ) : ℝ≥0∞) := by
  have h := avg_hiddenMass_seedCells_le I seedReparam memory₀ xθ ρθ hρθ hρθ₁ x ρ hρ hρ₁ G hG j
  simp only [seedReparam_snd] at h
  exact h

end view

end leanSphincs.Quantum

end
