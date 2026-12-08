module

public import Quantum.CellPositions
public import Quantum.LazyRandomizers

@[expose] public section

/-!
# The randomizer exchange: the honest randomizers of the signed messages into the slots

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 9: the per-transcript exchange of the
lazily sampled randomizers. The lazy challenger (`Quantum/LazyRandomizers.lean`) draws the
randomizers from fresh slots; the honest challenger computes them from the table. The two agree,
for the messages of a list `m`, on the tables obtained by exchanging `rateKey` at the positions
of those messages' randomizer cells with the slots: after the exchange the slot of each message
holds its honest randomizer output rate, and `rateKey` elsewhere is unchanged. The exchange is a
bijection of the tables with κ-slots and randomizer slots for every `m` whose positions are
distinct (nothing moves otherwise), so that the averaged honest and lazy games agree on the
branches where the signed messages are those of `m`, which is the comparison of §3.4; the
adversary's adaptive choice of `m` is handled at the level of the game (a later part). This file
has the exchange and the transfer: the lazy keys and signatures at the exchanged state are the
honest ones when the honest queries are lazily good.

* **Exchanging the cells of a finite set of labels.** `exchangeWithin S position hposition
  shift`: the cells of the labels of `S` (at distinct positions) take their slots' values and
  the slots take the cells' values shifted; a bijection of `(Cell → Value) × (Label → Value)`
  (`exchangeWithin_fst_of_notMem`, `exchangeWithin_fst_position`, `exchangeWithin_snd_of_mem`,
  `exchangeWithin_snd_of_notMem`).
* **Sponge values under keys that agree where the rounds read them.**
  `spongePerm_eq_of_keys_eq_at`, `absorbFrom_eq_of_keys_eq_on`, `spongeOutput_eq_of_keys_eq_on`,
  `keccakValue_eq_of_keys_eq_on`: two decompositions whose `capacityKeyIn` agree at the rates of
  the sponge tail, whose `capacityKeyOut` agree, and whose `rateKey` agree at the capacities the
  rounds read, absorb alike. This extends `absorbFrom_eq_of_rateKey_eq` of
  `Quantum/SeedStage.lean` to the `capacityKeyIn` entries the `SK.prf` stage exchanges.
* **The randomizer cells at a state of the `SK.prf` stage.** `PrfState`, a public part with its
  hidden coordinates; `PrfState.parameter`, `PrfState.randomizerCell`, `PrfState.randomizerSuffix`,
  `PrfState.position` (the cell's position, `positionOf` at the hidden entry of its suffix) and
  `PrfState.shift` (its inner rate), each the table's at `prfReparam θ`
  (`PrfState.position_prfReparam`, `PrfState.shift_prfReparam`); `walkOutput_eq_rateOutput`: the
  honest randomizer is the first `256` bits of the inner rate plus `rateKey` at the position.
* **The exchange.** `randomizerExchange s m`: at a state, for the messages of `m`, the exchange
  of `rateKey` at their positions with their slots, shifted by their inner rates, when the
  positions are distinct; `randomizerReparam m : PrfState × RandomizerSlots ≃ …`, a bijection
  for every `m`; `exchangedState θ slots m`, `exchangedSlots θ slots m`: the image of the
  table's state and slots. The hidden coordinates and the public coordinates other than
  `rateKey` are unchanged; `exchangedState_rateKey_of_notMem`: `rateKey` is unchanged off the
  positions; `rateOutput_exchangedSlots_of_mem`: the slot of a signed message holds its honest
  randomizer, on the good set of the seed stage when its position is no hidden position there.
* **The transfer.** `LazyGoodQuery θ m`: a Keccak-256 input is the randomizer input of a
  message of `m`, or names no message and no derivation, its tail's rates hold not `SK.prf`
  and its rounds read `rateKey` at no hidden position of the seed stage and at no position of
  a message of `m`; a SHAKE256 input is the honest input of a derivation other than the key
  derivation. `lazyHashes_exchangedState_eq_hashes`: the lazy implementation at the exchanged
  state agrees with the honest table on lazily good queries;
  `lazyTable_exchangedState_keys_eq`, `lazyTable_exchangedState_signature_eq`: when the queries
  of the rest of key generation and of a signature are lazily good, the lazy keys at the
  exchanged state are the honest ones (with `SK.prf` zeroed in the secret key) and the lazy
  signature is the honest one.
* **The view lemma at the composed reparametrization.** `composedReparam m`: the `SK.prf`
  stage, then the randomizer exchange for the messages of `m`, then the split into the public
  data (the exchanged state's public part with the exchanged slots) and the hidden coordinates,
  which are those of the `SK.prf` stage (`composedReparam_snd`);
  `avg_hiddenMass_prfKeyCells_composedReparam_le`: the key-level view lemma at it, `2^-256` per
  call plus the fraction of tables outside the good set.

**What is not here.** The bound on the fraction of tables with a query that is not lazily good
(the positions of the signed messages colliding with each other or with the seed stage's,
counted in `Quantum/CellPositions.lean`, a honest cell holding `SK.prf`, and the seed-stage
conditions), and the comparison of the honest and the lazy challengers at the level of the game,
where the adversary's choice of the signed messages enters.

**Status.** This file states no security bound: it is a bijection of tables and its
bookkeeping. No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open Matrix
open OracleComp OracleSpec
open scoped Kronecker ENNReal ComplexOrder
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Exchanging the cells of a finite set of labels -/

section exchange

variable {Cell Value Label : Type} [AddCommGroup Value] [DecidableEq Label]

/-- **Exchange the cells of the labels of `S`** (at distinct positions) with their slots: each such
cell takes its slot's value, and each such slot takes its cell's value shifted by `shift label`;
the other slots are unchanged. -/
noncomputable def exchangeWithin (S : Finset Label) (position : Label → Cell)
    (hposition : Function.Injective fun label : {label // label ∈ S} ↦ position label.1)
    (shift : Label → Value) :
    (Cell → Value) × (Label → Value) ≃ (Cell → Value) × (Label → Value) where
  toFun pair := (fun cell ↦
      match Function.partialInv (fun label : {label // label ∈ S} ↦ position label.1) cell with
      | some label => pair.2 label.1
      | none => pair.1 cell,
    fun label ↦ if label ∈ S then shift label + pair.1 (position label) else pair.2 label)
  invFun pair := (fun cell ↦
      match Function.partialInv (fun label : {label // label ∈ S} ↦ position label.1) cell with
      | some label => pair.2 label.1 - shift label.1
      | none => pair.1 cell,
    fun label ↦ if label ∈ S then pair.1 (position label) else pair.2 label)
  left_inv pair := by
    refine Prod.ext (funext fun cell ↦ ?_) (funext fun label ↦ ?_)
    · cases hcell : Function.partialInv (fun label : {label // label ∈ S} ↦ position label.1)
        cell with
      | none => simp only [hcell]
      | some label =>
        have hpos : position label.1 = cell := (hposition.isPartialInv label cell).1 hcell
        subst hpos
        simp only [Function.partialInv_left hposition, label.2, ite_true, add_sub_cancel_left]
    · by_cases hlabel : label ∈ S
      · simp only [hlabel, ite_true]
        have := Function.partialInv_left hposition ⟨label, hlabel⟩
        simp only [this]
      · simp only [hlabel, ite_false]
  right_inv pair := by
    refine Prod.ext (funext fun cell ↦ ?_) (funext fun label ↦ ?_)
    · cases hcell : Function.partialInv (fun label : {label // label ∈ S} ↦ position label.1)
        cell with
      | none => simp only [hcell]
      | some label =>
        have hpos : position label.1 = cell := (hposition.isPartialInv label cell).1 hcell
        subst hpos
        simp only [Function.partialInv_left hposition, label.2, ite_true]
    · by_cases hlabel : label ∈ S
      · simp only [hlabel, ite_true]
        have := Function.partialInv_left hposition ⟨label, hlabel⟩
        simp only [this, add_sub_cancel]
      · simp only [hlabel, ite_false]

theorem exchangeWithin_fst_of_notMem (S : Finset Label) (position : Label → Cell)
    (hposition : Function.Injective fun label : {label // label ∈ S} ↦ position label.1)
    (shift : Label → Value) (pair : (Cell → Value) × (Label → Value)) {cell : Cell}
    (hcell : ∀ label ∈ S, position label ≠ cell) :
    (exchangeWithin S position hposition shift pair).1 cell = pair.1 cell := by
  have hnone : Function.partialInv (fun label : {label // label ∈ S} ↦ position label.1) cell =
      none := by
    cases h : Function.partialInv (fun label : {label // label ∈ S} ↦ position label.1) cell with
    | none => rfl
    | some label =>
      exact absurd ((hposition.isPartialInv label cell).1 h) (hcell label.1 label.2)
  change (match Function.partialInv (fun label : {label // label ∈ S} ↦ position label.1) cell with
    | some label => pair.2 label.1
    | none => pair.1 cell) = pair.1 cell
  rw [hnone]

theorem exchangeWithin_fst_position (S : Finset Label) (position : Label → Cell)
    (hposition : Function.Injective fun label : {label // label ∈ S} ↦ position label.1)
    (shift : Label → Value) (pair : (Cell → Value) × (Label → Value)) {label : Label}
    (hlabel : label ∈ S) :
    (exchangeWithin S position hposition shift pair).1 (position label) = pair.2 label := by
  change (match Function.partialInv (fun label : {label // label ∈ S} ↦ position label.1)
      (position label) with
    | some label => pair.2 label.1
    | none => pair.1 (position label)) = pair.2 label
  rw [show position label = (fun label : {label // label ∈ S} ↦ position label.1) ⟨label, hlabel⟩
    from rfl, Function.partialInv_left hposition]

theorem exchangeWithin_snd_of_mem (S : Finset Label) (position : Label → Cell)
    (hposition : Function.Injective fun label : {label // label ∈ S} ↦ position label.1)
    (shift : Label → Value) (pair : (Cell → Value) × (Label → Value)) {label : Label}
    (hlabel : label ∈ S) :
    (exchangeWithin S position hposition shift pair).2 label =
      shift label + pair.1 (position label) := by
  change (if label ∈ S then shift label + pair.1 (position label) else pair.2 label) = _
  rw [ite_eq_left hlabel]

theorem exchangeWithin_snd_of_notMem (S : Finset Label) (position : Label → Cell)
    (hposition : Function.Injective fun label : {label // label ∈ S} ↦ position label.1)
    (shift : Label → Value) (pair : (Cell → Value) × (Label → Value)) {label : Label}
    (hlabel : label ∉ S) :
    (exchangeWithin S position hposition shift pair).2 label = pair.2 label := by
  change (if label ∈ S then shift label + pair.1 (position label) else pair.2 label) = _
  rw [ite_eq_right hlabel]

end exchange

variable [Params]

/-! ## Sponge values under keys that agree where the rounds read them -/

section rounds

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity]

/-- One round agrees under two decompositions whose `capacityKeyIn` agree at the rate entering
the permutation, whose `capacityKeyOut` agree, and whose `rateKey` agree at the capacity read. -/
theorem spongePerm_eq_of_keys_eq_at {keys keys' : SpongeKeys Rate Capacity}
    (inner : Equiv.Perm (Rate × Capacity)) (state : Rate × Capacity)
    (hin : keys'.capacityKeyIn state.1 = keys.capacityKeyIn state.1)
    (hout : keys'.capacityKeyOut = keys.capacityKeyOut)
    (h : keys'.rateKey (roundCapacity keys inner state) =
      keys.rateKey (roundCapacity keys inner state)) :
    spongePerm keys' inner state = spongePerm keys inner state := by
  rw [spongePerm_apply_round, spongePerm_apply_round]
  have hcap : roundCapacity keys' inner state = roundCapacity keys inner state := by
    rw [roundCapacity, roundCapacity, hin, hout]
  have hrate : roundRate keys' inner state = roundRate keys inner state := by
    rw [roundRate, roundRate, hin]
  rw [hcap, hrate, h]

/-- **Absorbing agrees** under two decompositions whose `capacityKeyIn` agree at every rate of the
sponge tail, whose `capacityKeyOut` agree, and whose `rateKey` agree at every capacity the rounds
read. -/
theorem absorbFrom_eq_of_keys_eq_on {keys keys' : SpongeKeys Rate Capacity}
    (inner : Equiv.Perm (Rate × Capacity)) (hout : keys'.capacityKeyOut = keys.capacityKeyOut)
    (state : Rate × Capacity) (blocks : List Rate)
    (hin : ∀ rate ∈ spongeTailFrom (spongePerm keys inner) state blocks,
      keys'.capacityKeyIn rate = keys.capacityKeyIn rate)
    (h : ∀ capacity ∈ roundCapacities keys inner state blocks,
      keys'.rateKey capacity = keys.rateKey capacity) :
    absorbFrom (spongePerm keys' inner) state blocks =
      absorbFrom (spongePerm keys inner) state blocks := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
    rw [absorbFrom_cons, absorbFrom_cons, absorbStep, absorbStep,
      spongePerm_eq_of_keys_eq_at inner (state.1 + block, state.2)
        (hin _ (List.mem_cons_self ..)) hout (h _ (List.mem_cons_self ..))]
    exact ih _ (fun rate hrate ↦ hin rate (List.mem_cons_of_mem _ hrate))
      fun capacity hcapacity ↦ h capacity (List.mem_cons_of_mem _ hcapacity)

theorem spongeOutput_eq_of_keys_eq_on {keys keys' : SpongeKeys Rate Capacity}
    (inner : Equiv.Perm (Rate × Capacity)) (hout : keys'.capacityKeyOut = keys.capacityKeyOut)
    (blocks : List Rate)
    (hin : ∀ rate ∈ spongeTail (spongePerm keys inner) blocks,
      keys'.capacityKeyIn rate = keys.capacityKeyIn rate)
    (h : ∀ capacity ∈ roundCapacities keys inner 0 blocks,
      keys'.rateKey capacity = keys.rateKey capacity) :
    spongeOutput (spongePerm keys' inner) blocks = spongeOutput (spongePerm keys inner) blocks := by
  rw [spongeOutput, spongeOutput, absorbBlocks, absorbBlocks,
    absorbFrom_eq_of_keys_eq_on inner hout 0 blocks hin h]

end rounds

/-- Keccak-256 agrees under two decompositions whose keys agree where the call's rounds read
them. -/
theorem keccakValue_eq_of_keys_eq_on {keys keys' : SpongeKeys RateBits CapacityBits}
    (inner : Equiv.Perm SpongeState) (hout : keys'.capacityKeyOut = keys.capacityKeyOut)
    (seed : MasterSeed) (input : HashInput)
    (hin : ∀ rate ∈ spongeTail (spongePerm keys inner) (blocks padFirst input),
      keys'.capacityKeyIn rate = keys.capacityKeyIn rate)
    (h : ∀ capacity ∈ roundCapacities keys inner 0 (blocks padFirst input),
      keys'.rateKey capacity = keys.rateKey capacity) :
    (decomposedTable (keys', inner, seed)).keccakValue input =
      (decomposedTable (keys, inner, seed)).keccakValue input := by
  rw [HonestTable.keccakValue_eq, HonestTable.keccakValue_eq, decomposedTable_view,
    decomposedTable_view, spongeOutput_eq_of_keys_eq_on inner hout _ hin h]

/-! ## The randomizer cells at a state of the `SK.prf` stage -/

/-- **A state of the `SK.prf` stage**: its public part with its hidden coordinates. -/
abbrev PrfState : Type := PrfPublic × (HashOutput × KappaSlots)

/-- The parameter of a state: `P`, read off the front of the key slot. -/
def PrfState.parameter (s : PrfState) : PublicParameter :=
  (bitsEquiv publicParameterBits).symm s.1.2.2.2.1.1

theorem PrfState.parameter_prfReparam (θ : PrfTable) :
    PrfState.parameter (prfReparam θ) = (decomposedTable θ.1.1).parameter := by
  rw [PrfState.parameter, prfReparam_keyFront, SeededHashes.parameter, keysOutput_eq_keySlot,
    ← slotParameter, slotParameter_eq_keySlotSplit]

/-- **The randomizer cell of a message at a state**: the padded randomizer input at the state's
`SK.prf` and parameter. -/
def PrfState.randomizerCell (s : PrfState) (message : Message) : RateBits :=
  blockBits (padBlock padFirst (randomizerHashInput s.2.1 s.parameter message))

theorem PrfState.randomizerCell_prfReparam (θ : PrfTable) (message : Message) :
    PrfState.randomizerCell (prfReparam θ) message =
      (decomposedTable θ.1.1).randomizerCell message := by
  rw [PrfState.randomizerCell, HonestTable.randomizerCell, prfReparam_prf, tablePrf_eq,
    PrfState.parameter_prfReparam]

/-- The suffix of the cell. -/
def PrfState.randomizerSuffix (s : PrfState) (message : Message) : PrfSuffix :=
  (cellSplit (s.randomizerCell message)).2

theorem PrfState.randomizerCell_eq_prfCell (s : PrfState) (message : Message) :
    s.randomizerCell message = prfCell s.2.1 (s.randomizerSuffix message) := by
  have h := prfCell_prfOf (s.randomizerCell message)
  rw [show prfOf (s.randomizerCell message) = s.2.1 from
    prfOf_padBlock_randomizerHashInput _ _ _] at h
  exact h.symm

/-- **The position of a message's randomizer cell at a state**: `positionOf` at the hidden
entry of the cell's suffix. -/
def PrfState.position (s : PrfState) (message : Message) : CapacityBits :=
  positionOf s.1.2.1 s.1.1.capacityKeyOut (s.randomizerCell message)
    (s.2.2 (s.randomizerSuffix message))

/-- **The inner rate of a message's randomizer cell at a state**: what its round adds `rateKey`
to. -/
def PrfState.shift (s : PrfState) (message : Message) : RateBits :=
  (s.1.2.1 (s.randomizerCell message, s.2.2 (s.randomizerSuffix message))).1

theorem PrfState.position_prfReparam (θ : PrfTable) (message : Message) :
    PrfState.position (prfReparam θ) message = randomizerPosition θ message := by
  rw [PrfState.position, randomizerPosition, roundCapacity_eq_positionOf, prfReparam_inner,
    prfReparam_capacityKeyOut, PrfState.randomizerCell_prfReparam]
  congr 1
  rw [PrfState.randomizerSuffix, PrfState.randomizerCell_prfReparam,
    ← show _root_.leanSphincs.Quantum.randomizerSuffix θ message =
      (cellSplit ((decomposedTable θ.1.1).randomizerCell message)).2 from rfl,
    prfReparam_kappa, ← _root_.leanSphincs.Quantum.randomizerCell_eq_prfCell]

theorem PrfState.shift_prfReparam (θ : PrfTable) (message : Message) :
    PrfState.shift (prfReparam θ) message =
      roundRate θ.1.1.1 θ.1.1.2.1 ((decomposedTable θ.1.1).randomizerCell message, 0) := by
  rw [PrfState.shift, roundRate_zero, prfReparam_inner, PrfState.randomizerCell_prfReparam]
  congr 2
  rw [PrfState.randomizerSuffix, PrfState.randomizerCell_prfReparam,
    ← show _root_.leanSphincs.Quantum.randomizerSuffix θ message =
      (cellSplit ((decomposedTable θ.1.1).randomizerCell message)).2 from rfl,
    prfReparam_kappa, ← _root_.leanSphincs.Quantum.randomizerCell_eq_prfCell]

/-- The honest randomizer output rate: the inner rate plus `rateKey` at the position. -/
theorem spongeOutput_randomizerCell (θ : PrfTable) (message : Message) :
    spongeOutput (spongePerm θ.1.1.1 θ.1.1.2.1) [(decomposedTable θ.1.1).randomizerCell message] =
      PrfState.shift (prfReparam θ) message + θ.1.1.1.rateKey (randomizerPosition θ message) := by
  rw [spongeOutput_spongePerm_singleton, PrfState.shift_prfReparam, randomizerPosition,
    roundRate_zero, roundCapacity_zero]
  rfl

/-- **The honest randomizer of a message**: the first `256` bits of the inner rate plus `rateKey`
at the position. -/
theorem walkOutput_eq_rateOutput (θ : PrfTable) (message : Message) :
    (decomposedTable θ.1.1).walkOutput message =
      rateOutput hashOutputBits (by decide)
        (PrfState.shift (prfReparam θ) message +
          θ.1.1.1.rateKey (randomizerPosition θ message)) := by
  rw [SeededHashes.walkOutput, HonestTable.keccakValue_of_lt _ _
    (by rw [length_randomizerHashInput, hashBytes_eq]; decide), decomposedTable_view,
    ← HonestTable.randomizerCell, spongeOutput_randomizerCell]

/-! ## The exchange at the randomizer cells of the signed messages -/

/-- **The randomizer exchange at a state, for the messages of `m`**: `rateKey` at the position
of each takes the message's slot, and the slot takes the honest randomizer output rate (the inner
rate plus the entry), when the positions are distinct; nothing moves otherwise. -/
noncomputable def randomizerExchange (s : PrfState) (m : Finset Message) :
    (CapacityBits → RateBits) × RandomizerSlots ≃ (CapacityBits → RateBits) × RandomizerSlots :=
  open scoped Classical in
  if hposition : Function.Injective fun message : {message // message ∈ m} ↦
      s.position message.1 then
    exchangeWithin m s.position hposition s.shift
  else Equiv.refl _

section exchanged

variable (s : PrfState) (m : Finset Message)
  (hposition : Function.Injective fun message : {message // message ∈ m} ↦ s.position message.1)
include hposition

theorem randomizerExchange_of_injective :
    randomizerExchange s m = exchangeWithin m s.position hposition s.shift := by
  rw [randomizerExchange, dite_eq_left hposition]

theorem randomizerExchange_fst_of_notMem (pair : (CapacityBits → RateBits) × RandomizerSlots)
    {capacity : CapacityBits} (hcapacity : ∀ message ∈ m, s.position message ≠ capacity) :
    (randomizerExchange s m pair).1 capacity = pair.1 capacity := by
  rw [randomizerExchange_of_injective s m hposition,
    exchangeWithin_fst_of_notMem _ _ _ _ _ hcapacity]

theorem randomizerExchange_fst_position (pair : (CapacityBits → RateBits) × RandomizerSlots)
    {message : Message} (hmessage : message ∈ m) :
    (randomizerExchange s m pair).1 (s.position message) = pair.2 message := by
  rw [randomizerExchange_of_injective s m hposition, exchangeWithin_fst_position _ _ _ _ _ hmessage]

theorem randomizerExchange_snd_of_mem (pair : (CapacityBits → RateBits) × RandomizerSlots)
    {message : Message} (hmessage : message ∈ m) :
    (randomizerExchange s m pair).2 message = s.shift message + pair.1 (s.position message) := by
  rw [randomizerExchange_of_injective s m hposition, exchangeWithin_snd_of_mem _ _ _ _ _ hmessage]

theorem randomizerExchange_snd_of_notMem (pair : (CapacityBits → RateBits) × RandomizerSlots)
    {message : Message} (hmessage : message ∉ m) :
    (randomizerExchange s m pair).2 message = pair.2 message := by
  rw [randomizerExchange_of_injective s m hposition,
    exchangeWithin_snd_of_notMem _ _ _ _ _ hmessage]

end exchanged

/-- A state with another `rateKey`. -/
def PrfState.withRateKey (s : PrfState) (rateKey : CapacityBits → RateBits) : PrfState :=
  ((⟨s.1.1.capacityKeyIn, s.1.1.capacityKeyOut, rateKey⟩, s.1.2), s.2)

theorem PrfState.position_withRateKey (s : PrfState) (rateKey : CapacityBits → RateBits)
    (message : Message) : (s.withRateKey rateKey).position message = s.position message :=
  rfl

theorem PrfState.shift_withRateKey (s : PrfState) (rateKey : CapacityBits → RateBits)
    (message : Message) : (s.withRateKey rateKey).shift message = s.shift message :=
  rfl

theorem PrfState.withRateKey_withRateKey (s : PrfState)
    (rateKey rateKey' : CapacityBits → RateBits) :
    (s.withRateKey rateKey).withRateKey rateKey' = s.withRateKey rateKey' :=
  rfl

theorem PrfState.withRateKey_rateKey (s : PrfState) : s.withRateKey s.1.1.rateKey = s :=
  rfl

theorem PrfState.rateKey_withRateKey (s : PrfState) (rateKey : CapacityBits → RateBits) :
    (s.withRateKey rateKey).1.1.rateKey = rateKey :=
  rfl

theorem randomizerExchange_withRateKey (s : PrfState) (rateKey : CapacityBits → RateBits)
    (m : Finset Message) : randomizerExchange (s.withRateKey rateKey) m = randomizerExchange s m :=
  rfl

/-- **The randomizer reparametrization for the messages of `m`**: the exchange at the state's
positions, on its `rateKey` and the slots. A bijection for every `m`. -/
noncomputable def randomizerReparam (m : Finset Message) :
    PrfState × RandomizerSlots ≃ PrfState × RandomizerSlots where
  toFun pair := (pair.1.withRateKey (randomizerExchange pair.1 m (pair.1.1.1.rateKey, pair.2)).1,
    (randomizerExchange pair.1 m (pair.1.1.1.rateKey, pair.2)).2)
  invFun pair :=
    (pair.1.withRateKey ((randomizerExchange pair.1 m).symm (pair.1.1.1.rateKey, pair.2)).1,
      ((randomizerExchange pair.1 m).symm (pair.1.1.1.rateKey, pair.2)).2)
  left_inv pair := by
    obtain ⟨s, slots⟩ := pair
    simp only [randomizerExchange_withRateKey, PrfState.withRateKey_withRateKey,
      PrfState.rateKey_withRateKey, Prod.mk.eta, Equiv.symm_apply_apply,
      PrfState.withRateKey_rateKey]
  right_inv pair := by
    obtain ⟨s, slots⟩ := pair
    simp only [randomizerExchange_withRateKey, PrfState.withRateKey_withRateKey,
      PrfState.rateKey_withRateKey, Prod.mk.eta, Equiv.apply_symm_apply,
      PrfState.withRateKey_rateKey]

/-! ## The exchanged state of a table and the lazy table at it -/

section exchanged

variable (θ : PrfTable) (slots : RandomizerSlots) (m : Finset Message)

/-- **The exchanged state** of a table with κ-slots and randomizer slots, for the messages of
`m`: the state of its `SK.prf` stage with `rateKey` exchanged at their positions. -/
noncomputable def exchangedState : PrfState := (randomizerReparam m (prfReparam θ, slots)).1

/-- **The exchanged slots**: the honest randomizer output rates of the messages of `m`. -/
noncomputable def exchangedSlots : RandomizerSlots := (randomizerReparam m (prfReparam θ, slots)).2

theorem exchangedState_eq :
    exchangedState θ slots m =
      PrfState.withRateKey (prfReparam θ)
        (randomizerExchange (prfReparam θ) m ((prfReparam θ).1.1.rateKey, slots)).1 :=
  rfl

theorem exchangedSlots_eq :
    exchangedSlots θ slots m =
      (randomizerExchange (prfReparam θ) m ((prfReparam θ).1.1.rateKey, slots)).2 :=
  rfl

theorem exchangedState_capacityKeyIn :
    (exchangedState θ slots m).1.1.capacityKeyIn = (prfReparam θ).1.1.capacityKeyIn :=
  rfl

theorem exchangedState_capacityKeyOut :
    (exchangedState θ slots m).1.1.capacityKeyOut = (prfReparam θ).1.1.capacityKeyOut :=
  rfl

theorem exchangedState_rest : (exchangedState θ slots m).1.2 = (prfReparam θ).1.2 :=
  rfl

theorem exchangedState_hidden : (exchangedState θ slots m).2 = (prfReparam θ).2 :=
  rfl

/-- The positions at the table, as positions at its state. -/
theorem position_prfReparam_eq :
    (fun message : {message // message ∈ m} ↦ PrfState.position (prfReparam θ) message.1) =
      fun message ↦ randomizerPosition θ message.1 :=
  funext fun message ↦ PrfState.position_prfReparam θ message.1

variable (hposition : Function.Injective fun message : {message // message ∈ m} ↦
  randomizerPosition θ message.1)
include hposition

theorem hposition' : Function.Injective fun message : {message // message ∈ m} ↦
    PrfState.position (prfReparam θ) message.1 := by
  rw [position_prfReparam_eq]
  exact hposition

/-- `rateKey` is unchanged off the positions of the messages of `m`. -/
theorem exchangedState_rateKey_of_notMem {capacity : CapacityBits}
    (hcapacity : ∀ message ∈ m, randomizerPosition θ message ≠ capacity) :
    (exchangedState θ slots m).1.1.rateKey capacity = (prfReparam θ).1.1.rateKey capacity := by
  rw [exchangedState_eq, PrfState.rateKey_withRateKey,
    randomizerExchange_fst_of_notMem _ _ (hposition' θ m hposition) _
      fun message hmessage ↦ by rw [PrfState.position_prfReparam]; exact hcapacity message hmessage]

/-- **The exchanged slot of a signed message holds its honest randomizer**, on the good set of the
seed stage, when its position is no hidden position of the seed stage. -/
theorem rateOutput_exchangedSlots_of_mem (hgood : GoodSeedStage θ.1) {message : Message}
    (hmessage : message ∈ m) (hseed : NotHidden θ.1 (randomizerPosition θ message)) :
    rateOutput hashOutputBits (by decide) (exchangedSlots θ slots m message) =
      (decomposedTable θ.1.1).walkOutput message := by
  rw [exchangedSlots_eq, randomizerExchange_snd_of_mem _ _ (hposition' θ m hposition) _ hmessage,
    PrfState.position_prfReparam, prfReparam_rateKey]
  dsimp only
  rw [seedStage_rateKey_of_notMem hgood hseed, walkOutput_eq_rateOutput]

end exchanged

/-! ## The lazy table at the exchanged state against the honest table -/

theorem toPublicTable_keys (p : PrfPublic) (prf : HashOutput) : (toPublicTable p prf).1 = p.1 :=
  rfl

theorem toPublicTable_inner (p : PrfPublic) (prf : HashOutput) :
    (toPublicTable p prf).2.1 = p.2.1 :=
  rfl

theorem toPublicTable_otherSlots (p : PrfPublic) (prf : HashOutput) :
    (toPublicTable p prf).2.2.2 = p.2.2.2.2 :=
  rfl

theorem exchangedState_inner (θ : PrfTable) (slots : RandomizerSlots) (m : Finset Message) :
    (exchangedState θ slots m).1.2.1 = θ.1.1.2.1 := by
  rw [show (exchangedState θ slots m).1.2.1 = (prfReparam θ).1.2.1 from
    congrArg (fun rest ↦ rest.1) (exchangedState_rest θ slots m), prfReparam_inner]

theorem exchangedState_otherSlots (θ : PrfTable) (slots : RandomizerSlots) (m : Finset Message) :
    (exchangedState θ slots m).1.2.2.2.2 = (seedStage θ.1).2.2 := by
  rw [show (exchangedState θ slots m).1.2.2.2.2 = (prfReparam θ).1.2.2.2.2 from
    congrArg (fun rest ↦ rest.2.2.2) (exchangedState_rest θ slots m), prfReparam_otherSlots]

/-- The parameter of the exchanged state's public table is the table's. -/
theorem publicParameter_exchangedState (θ : PrfTable) (slots : RandomizerSlots)
    (m : Finset Message) :
    publicParameter (toPublicTable (exchangedState θ slots m).1 0) =
      (decomposedTable θ.1.1).parameter := by
  rw [publicParameter_toPublicTable, ← PrfState.parameter_prfReparam]
  rfl

/-- **A lazily good query** of a table with κ-slots, relative to the messages of `m`. A Keccak-256
input is the randomizer input of a message of `m`, or names no message and no derivation, its
tail's rates hold not `SK.prf` and its rounds read `rateKey` at no hidden position of the seed
stage and at no position of a message of `m`. A SHAKE256 input is the honest input of a
derivation other than the key derivation. -/
def LazyGoodQuery (θ : PrfTable) (m : Finset Message) : SchemeHashSpec.Domain → Prop
  | .inl input =>
    (∃ message ∈ m, input = randomizerHashInput (decomposedTable θ.1.1).prf
      (decomposedTable θ.1.1).parameter message) ∨
    (randomizerOf (decomposedTable θ.1.1).parameter input = none ∧
      derivationOf (decomposedTable θ.1.1).parameter input = none ∧
      (∀ rate ∈ spongeTail (spongePerm θ.1.1.1 θ.1.1.2.1) (blocks padFirst input),
        rate ∉ prfKeyCells (decomposedTable θ.1.1).prf) ∧
      ∀ capacity ∈ roundCapacities θ.1.1.1 θ.1.1.2.1 0 (blocks padFirst input),
        NotHidden θ.1 capacity ∧ ∀ message ∈ m, randomizerPosition θ message ≠ capacity)
  | .inr (input, read) =>
    ∃ domain : KeygenDomain, domain ≠ .keys ∧ Reachable domain ∧
      derivationOf (decomposedTable θ.1.1).parameter input = some domain ∧
      input = keygenHashInput (decomposedTable θ.1.1).parameter domain θ.1.1.2.2 ∧
      read = read

section transfer

variable {θ : PrfTable} (hgood : GoodSeedStage θ.1) (slots : RandomizerSlots) {m : Finset Message}
  (hposition : Function.Injective fun message : {message // message ∈ m} ↦
    randomizerPosition θ message.1)
  (hseed : ∀ message ∈ m, NotHidden θ.1 (randomizerPosition θ message))
include hgood hposition hseed

/-- **The lazy implementation at the exchanged state agrees with the honest table on lazily good
queries.** -/
theorem lazyHashes_exchangedState_eq_hashes (t : SchemeHashSpec.Domain)
    (ht : LazyGoodQuery θ m t) :
    lazyHashes (exchangedState θ slots m).1 (exchangedSlots θ slots m) t =
      (decomposedTable θ.1.1).hashes t := by
  cases t with
  | inl input =>
    rcases ht with ⟨message, hmessage, rfl⟩ | ⟨hrandomizer, hderivation, hin, hrounds⟩
    · rw [lazyHashes, lazyHashesOf_inl_of_randomizerOf_eq_some _ _
        (by rw [publicParameter_exchangedState]; exact randomizerOf_randomizerHashInput _ _ _),
        rateOutput_exchangedSlots_of_mem θ slots m hposition hgood hmessage
          (hseed message hmessage)]
      rfl
    · rw [lazyHashes, lazyHashesOf_inl_of_randomizerOf_eq_none _ _
        (by rwa [publicParameter_exchangedState]),
        publicHashes_inl_of_derivationOf_eq_none _ (by rwa [publicParameter_exchangedState])]
      change _ = pure ((decomposedTable θ.1.1).keccakValue input)
      rw [HonestTable.keccakValue_eq, decomposedTable_view]
      congr 2
      rw [publicView, toPublicTable_keys, toPublicTable_inner, exchangedState_inner]
      refine spongeOutput_eq_of_keys_eq_on θ.1.1.2.1 ?_ _ ?_ ?_
      · rw [exchangedState_capacityKeyOut, prfReparam_capacityKeyOut]
      · intro rate hrate
        rw [exchangedState_capacityKeyIn, prfReparam_capacityKeyIn_of_notMem _
          (by rw [tablePrf_eq]; exact hin rate hrate)]
      · intro capacity hcapacity
        rw [exchangedState_rateKey_of_notMem θ slots m hposition (hrounds capacity hcapacity).2,
          prfReparam_rateKey, seedStage_rateKey_of_notMem hgood (hrounds capacity hcapacity).1]
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    obtain ⟨domain, hdomain, hreach, hderivation, hinput, -⟩ := ht
    rw [lazyHashes, lazyHashesOf_inr]
    have hanswer := publicHashes_keygenHashInput (toPublicTable (exchangedState θ slots m).1 0)
      domain θ.1.1.2.2 read
    rw [publicParameter_exchangedState, ite_eq_right hdomain, ← hinput] at hanswer
    rw [hanswer]
    change _ = pure ((decomposedTable θ.1.1).shakeValue input read)
    congr 1
    rw [hinput]
    change _ = (decomposedTable θ.1.1).secrets read domain
    rw [secrets_eq_slots hgood ⟨domain, hdomain, hreach⟩ read, slotsReading_eq_blocksReading]
    congr 1
    funext k
    rw [publicSlots_of_ne _ hdomain hreach, toPublicTable_otherSlots, exchangedState_otherSlots]

/-- **The lazy keys at the exchanged state are the honest ones** (with `SK.prf` zeroed in the
secret key), when the queries of the rest of key generation are lazily good. -/
theorem lazyTable_exchangedState_keys_eq
    (hkeygen : ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), LazyGoodQuery θ m t) :
    (lazyTable (exchangedState θ slots m).1 (exchangedSlots θ slots m) θ.1.1.2.2).publicKey =
        (decomposedTable θ.1.1).publicKey ∧
      (lazyTable (exchangedState θ slots m).1 (exchangedSlots θ slots m) θ.1.1.2.2).secretKey =
        updatePrf (decomposedTable θ.1.1).secretKey 0 :=
  lazyTable_keys_eq (decomposedTable θ.1.1).toSeededHashes _ _
    (publicParameter_exchangedState θ slots m).symm
    fun t ht ↦ lazyHashes_exchangedState_eq_hashes hgood slots hposition hseed t (hkeygen t ht)

/-- **The lazy signature at the exchanged state is the honest one**, when the queries of the
rest of key generation and of the signature are lazily good. -/
theorem lazyTable_exchangedState_signature_eq
    (hkeygen : ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), LazyGoodQuery θ m t)
    (message : Message)
    (hsign : ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (Seeded.sign (decomposedTable θ.1.1).secretKey message : OracleComp SchemeHashSpec _),
      LazyGoodQuery θ m t) :
    (lazyTable (exchangedState θ slots m).1 (exchangedSlots θ slots m) θ.1.1.2.2).signature
        message =
      (decomposedTable θ.1.1).signature message :=
  lazyTable_signature_eq (decomposedTable θ.1.1).toSeededHashes _ _
    (publicParameter_exchangedState θ slots m).symm
    (lazyTable_exchangedState_keys_eq hgood slots hposition hseed hkeygen).2 message
    fun t ht ↦ lazyHashes_exchangedState_eq_hashes hgood slots hposition hseed t (hsign t ht)

end transfer

/-! ## The key-level view lemma at the composed reparametrization -/

/-- A state with randomizer slots, as the public data with the slots and the hidden
coordinates. -/
def stateSplit :
    PrfState × RandomizerSlots ≃ (PrfPublic × RandomizerSlots) × (HashOutput × KappaSlots) where
  toFun pair := ((pair.1.1, pair.2), pair.1.2)
  invFun pair := ((pair.1.1, pair.2), pair.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The reparametrization of the tables with κ-slots and randomizer slots**, for the messages
of `m`: the `SK.prf` stage, then the randomizer exchange, then the split. Its hidden coordinates
are those of the `SK.prf` stage (`composedReparam_snd`). -/
noncomputable def composedReparam (m : Finset Message) :
    PrfTable × RandomizerSlots ≃ (PrfPublic × RandomizerSlots) × (HashOutput × KappaSlots) :=
  (Equiv.prodCongr prfReparam (Equiv.refl RandomizerSlots)).trans
    ((randomizerReparam m).trans stateSplit)

theorem composedReparam_snd (m : Finset Message) (pair : PrfTable × RandomizerSlots) :
    (composedReparam m pair).2 = (prfReparam pair.1).2 :=
  rfl

theorem composedReparam_fst (m : Finset Message) (pair : PrfTable × RandomizerSlots) :
    (composedReparam m pair).1 =
      ((exchangedState pair.1 pair.2 m).1, exchangedSlots pair.1 pair.2 m) :=
  rfl

/-- The tables with κ-slots and randomizer slots are a finite type (the instance is given
explicitly: the search over the product does not finish on its own). -/
instance instFintypePrfTableRandomizerSlots : Fintype (PrfTable × RandomizerSlots) :=
  instFintypeProd _ _

section view

variable {Memory : Type} [Fintype Memory] [DecidableEq Memory] {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- **The key-level view lemma at the composed reparametrization.** If, on the tables with
κ-slots and randomizer slots of `G`, the run is the program `x p` from `ρ p` for the public data
`p` (the exchanged state's public part and the exchanged slots, for the messages of `m`), the
hidden mass of the `j`-th call of the programmed runtime at the cells holding the table's
`SK.prf`, averaged over the tables, is at most `2^-256` plus the fraction of tables outside
`G`. -/
theorem avg_hiddenMass_prfKeyCells_composedReparam_le (m : Finset Message) (memory₀ : Memory)
    (xθ : PrfTable × RandomizerSlots →
      QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρθ : PrfTable × RandomizerSlots →
      Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
        (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρθ : ∀ θ, (ρθ θ).PosSemidef) (hρθ₁ : ∀ θ, ENNReal.ofReal (ρθ θ).trace.re ≤ 1)
    (x : PrfPublic × RandomizerSlots →
      QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρ : PrfPublic × RandomizerSlots →
      Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
        (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρ : ∀ p, (ρ p).PosSemidef) (hρ₁ : ∀ p, ENNReal.ofReal (ρ p).trace.re ≤ 1)
    (G : Finset (PrfTable × RandomizerSlots))
    (hG : ∀ θ ∈ G, xθ θ = x (composedReparam m θ).1 ∧ ρθ θ = ρ (composedReparam m θ).1)
    (j : ℕ) :
    (Fintype.card (PrfTable × RandomizerSlots) : ℝ≥0∞)⁻¹ *
        ∑ θ, (programmedRuntime RateBits CapacityBits memory₀).queryWeight I
          (hiddenMass (prfHiddenCells (decomposedTable θ.1.1.1).prf)) (xθ θ) (ρθ θ) j ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ +
        (Fintype.card (PrfTable × RandomizerSlots) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (PrfTable × RandomizerSlots) - G.card : ℕ) : ℝ≥0∞) := by
  have h := avg_hiddenMass_prod_le I (composedReparam m) prfHiddenCells
    prfHiddenCells_multiplicity memory₀ xθ ρθ hρθ hρθ₁ x ρ hρ hρ₁ G hG j
  simp only [composedReparam_snd, prfReparam_prf, tablePrf_eq, card_hashOutput, Nat.cast_pow,
    Nat.cast_ofNat] at h
  exact h

end view

end leanSphincs.Quantum

end
