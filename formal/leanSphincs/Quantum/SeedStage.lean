module

public import leanSphincs.Quantum.HiddenCells

@[expose] public section

/-!
# The seed stage: hiding the seed behind fresh slots

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 3: the reparametrization of the
honest table that the seed-level view lemma of `Quantum/HiddenCells.lean` asks for. The view
lemma needs the tables split into public data and the seed, with the seed uniform and independent
of the public part, and the challenger's run a function of the public part on a good set. The
seed enters the honest values only through the seed derivations, whose cells hold the seed and
whose outputs are read off `rateKey` at their hidden capacities. This file moves those `rateKey`
values into fresh uniform slots, after which the derivations' outputs are slots of the public
part, and shows what the public part determines.

* **Finiteness.** `keygenDomainEquiv`, `instFintypeKeygenDomain`: the seed derivations are a
  finite type.
* **Exchanges.** `exchangeOne cell shift`: the cell takes the slot's value and the slot the
  cell's value shifted by `shift`, a bijection of `(Cell → Value) × Value`; `exchangeMany
  position hposition shift`: the same for distinct cells `position label` and slots indexed by
  the labels. Both use the classical decidable equality of the cells, so that unfolding them
  never evaluates an equality test of two `512`-bit capacities.
* **The tables with slots** `SlottedTable`: a decomposed table and `DerivationSlots`, a fresh
  rate for the key derivation and one for every other derivation (`OtherDomain`). The slots are
  drawn uniformly and ignored by the game (`inv_card_mul_sum_slottedTable`: they average out).
* **Stage 0** `keyStage`: exchange `rateKey` at the key derivation's hidden capacity
  (`keyPosition`, a function of the capacity keys, the inner permutation and the seed, which
  the stage preserves) with the key slot, shifted by the inner rate (`keyShift`). **Stage A**
  `derivationStage`: exchange `rateKey` at the hidden capacities of the other derivations at the
  parameter read off the key slot (`derivationPositions`, `slotParameter`) with their slots,
  when those capacities are distinct (`derivationExchange`); nothing moves otherwise. The
  projections of both stages (`keyStage_rateKey_of_ne`, `keyStage_keySlot`,
  `derivationStage_rateKey_position`, `derivationStage_otherSlot`, …).
* **The reparametrization** `seedReparam = seedSplit ∘ seedStage : SlottedTable ≃ PublicTable ×
  MasterSeed`, `PublicTable` the keys, the inner permutation and the slots. Its hidden coordinate
  is the seed (`seedReparam_snd`), unchanged by the stages, so the seed is uniform and
  independent of the public part.
* **The good set** `GoodSeedStage θ`: the hidden positions `hiddenPositions θ` (the hidden
  capacities of all seed derivations at the table's own parameter) are distinct. On it
  (`GoodSeedStage.derivationPositions_injective`: stage A's guard holds, since stage A's
  positions are the hidden positions, `derivationPositions_keyStage`) the **transfer facts**:
  `seedStage_rateKey_of_notMem`, `rateKey` is unchanged off the hidden positions;
  `keysOutput_eq_keySlot`, the key derivation (so the parameter and `SK.prf`) is read off the
  key slot; `secrets_eq_otherSlot`, `derived_eq_otherSlot`, every other derivation (the chain
  starts, the FORS secrets, the surrogates) is read off its slot.
* **Sponge values off the changed capacities.** `roundCapacity`, `roundCapacities`: the
  capacities at which the rounds of a call read `rateKey`; `absorbFrom_eq_of_rateKey_eq`,
  `spongeOutput_eq_of_rateKey_eq`: two decompositions with the same capacity keys whose
  `rateKey`s agree at those capacities absorb alike; `keccakValue_seedStage_eq`,
  `shakeValue_seedStage_eq`: on the good set, a hash call none of whose rounds reads `rateKey`
  at a hidden position has the same value under the staged keys as under the table's. So the
  honest values of every public computation that avoids the hidden positions are functions of
  the public part, and the derivations' outputs are its slots.
* `avg_hiddenMass_seedCells_seedReparam_le`: the seed-level view lemma at `seedReparam`.

**What is not here.** The proof that the challenger's run is a function of the public part on
a good set (the public evaluation of the honest algorithms, with the derivations answered by the
slots, and its agreement with the table's evaluation when every public call avoids the hidden
positions), the bound on the fraction of tables outside the good set (distinct hidden positions,
no public computation reading a hidden position), and the charge of the `capacityKeyOut` and
`rateKey` cells of the seed derivations. These are the next part of S3.

**Status.** This file states no security bound: it is a bijection of tables and its bookkeeping.
No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open Matrix
open scoped Kronecker ENNReal ComplexOrder
open LeanVM.Protocol.KeccakHash (rate padFirst shakePadFirst padBlock)

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable [Params]

/-! ## Finiteness of the seed derivations -/

/-- The seed derivations as a sum of products of finite index types. -/
def keygenDomainEquiv : KeygenDomain ≃
    (Layer × TreeIndex × LeafIndex × ChainGroup) ⊕ (Index × FTree × LeafGroup) ⊕
      Fin maxLayerHeight ⊕ Unit where
  toFun
    | .ots lay tree leaf group => .inl (lay, tree, leaf, group)
    | .fors index κ group => .inr (.inl (index, κ, group))
    | .surrogate level => .inr (.inr (.inl level))
    | .keys => .inr (.inr (.inr ()))
  invFun
    | .inl (lay, tree, leaf, group) => .ots lay tree leaf group
    | .inr (.inl (index, κ, group)) => .fors index κ group
    | .inr (.inr (.inl level)) => .surrogate level
    | .inr (.inr (.inr ())) => .keys
  left_inv domain := by cases domain <;> rfl
  right_inv value := by
    rcases value with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | _ | ⟨⟩ <;> rfl

instance instFintypeKeygenDomain : Fintype KeygenDomain :=
  Fintype.ofEquiv _ keygenDomainEquiv.symm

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

/-! ## The tables with slots -/

/-- The seed derivations other than the key derivation. -/
abbrev OtherDomain : Type := {domain : KeygenDomain // domain ≠ .keys}

/-- The slots: a fresh rate for the key derivation and one for every other seed derivation. -/
abbrev DerivationSlots : Type := RateBits × (OtherDomain → RateBits)

/-- **A table with slots**: a decomposed table and the slots. The slots are drawn uniformly and
independently of the table and the game ignores them; the stages move the derivations'
outputs into them. The components are `θ.1.1` the keys, `θ.1.2.1` the inner permutation,
`θ.1.2.2` the seed, `θ.2.1` the key slot and `θ.2.2` the other slots. -/
abbrev SlottedTable : Type := DecomposedTable × DerivationSlots

/-- **The cell of the key derivation**: `keyTag ‖ ADRS(12) ‖ S` with the SHAKE padding, a
function of the seed alone. -/
def keyCell (seed : MasterSeed) : RateBits :=
  blockBits (padBlock shakePadFirst (keygenHashInput keyTag .keys seed))

theorem HonestTable.seedCell_keys (L : HonestTable) : L.seedCell .keys = keyCell L.seed :=
  rfl

/-- **The cell of a seed derivation at a parameter**: `P ‖ ADRS ‖ S` with the derivation's
padding. -/
def derivationCell (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    RateBits :=
  blockBits (padBlock (slotPadding (.keygen domain)) (keygenHashInput parameter domain seed))

theorem HonestTable.seedCell_eq (L : HonestTable) (domain : KeygenDomain) :
    L.seedCell domain = derivationCell (L.keygenParameter domain) domain L.seed :=
  rfl

/-- The parameter read off the key derivation's slot: its first `n` bytes. -/
def slotParameter (slot : RateBits) : PublicParameter :=
  keyParameter (rateOutput shakeOutputBits shakeOutputBits_le_rateBits slot)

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

/-! ### Stage A: the other derivations -/

/-- The hidden capacities of the other seed derivations at the parameter read off the key slot,
from the data stage `A` preserves: the capacity keys, the inner permutation, the seed and the
key slot. -/
def derivationPositions (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits) :
    OtherDomain → CapacityBits :=
  fun domain ↦ hiddenCapacity ⟨capacityKeyIn, capacityKeyOut, fun _ ↦ 0⟩ inner
    (derivationCell (slotParameter keySlot) domain.1 seed)

/-- The inner rates of the other seed derivations, from the data stage `A` preserves. -/
def derivationShifts (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits) :
    OtherDomain → RateBits :=
  fun domain ↦ innerRate ⟨capacityKeyIn, capacityKeyOut, fun _ ↦ 0⟩ inner
    (derivationCell (slotParameter keySlot) domain.1 seed)

theorem derivationPositions_eq (keys : SpongeKeys RateBits CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (domain : OtherDomain) :
    derivationPositions keys.capacityKeyIn keys.capacityKeyOut inner seed keySlot domain =
      hiddenCapacity keys inner (derivationCell (slotParameter keySlot) domain.1 seed) :=
  rfl

theorem derivationShifts_eq (keys : SpongeKeys RateBits CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (domain : OtherDomain) :
    derivationShifts keys.capacityKeyIn keys.capacityKeyOut inner seed keySlot domain =
      innerRate keys inner (derivationCell (slotParameter keySlot) domain.1 seed) :=
  rfl

/-- **The guarded exchange of stage `A`**: the exchange when the positions are distinct, the
identity otherwise. -/
noncomputable def derivationExchange (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits) :
    (CapacityBits → RateBits) × (OtherDomain → RateBits) ≃
      (CapacityBits → RateBits) × (OtherDomain → RateBits) :=
  open scoped Classical in
  if hposition : Function.Injective
      (derivationPositions capacityKeyIn capacityKeyOut inner seed keySlot) then
    exchangeMany _ hposition (derivationShifts capacityKeyIn capacityKeyOut inner seed keySlot)
  else Equiv.refl _

theorem derivationExchange_of_injective (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (hposition : Function.Injective
      (derivationPositions capacityKeyIn capacityKeyOut inner seed keySlot)) :
    derivationExchange capacityKeyIn capacityKeyOut inner seed keySlot =
      exchangeMany _ hposition
        (derivationShifts capacityKeyIn capacityKeyOut inner seed keySlot) := by
  classical
  rw [derivationExchange, dite_eq_left hposition]

theorem derivationExchange_of_not_injective (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (inner : Equiv.Perm SpongeState) (seed : MasterSeed) (keySlot : RateBits)
    (hposition : ¬ Function.Injective
      (derivationPositions capacityKeyIn capacityKeyOut inner seed keySlot)) :
    derivationExchange capacityKeyIn capacityKeyOut inner seed keySlot = Equiv.refl _ := by
  classical
  rw [derivationExchange, dite_eq_right hposition]

/-- **Stage A**: exchange `rateKey` at the hidden capacities of the other seed derivations (at
the parameter read off the key slot) with their slots, when those capacities are distinct. The
capacity keys, the inner permutation, the seed and the key slot are unchanged. -/
noncomputable def derivationStage : SlottedTable ≃ SlottedTable where
  toFun θ :=
    ((⟨θ.1.1.capacityKeyIn, θ.1.1.capacityKeyOut,
        (derivationExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1
          (θ.1.1.rateKey, θ.2.2)).1⟩, θ.1.2.1, θ.1.2.2),
      (θ.2.1, (derivationExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1
          (θ.1.1.rateKey, θ.2.2)).2))
  invFun θ :=
    ((⟨θ.1.1.capacityKeyIn, θ.1.1.capacityKeyOut,
        ((derivationExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1).symm
          (θ.1.1.rateKey, θ.2.2)).1⟩, θ.1.2.1, θ.1.2.2),
      (θ.2.1, ((derivationExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2
          θ.2.1).symm (θ.1.1.rateKey, θ.2.2)).2))
  left_inv θ := by
    obtain ⟨⟨⟨capacityKeyIn, capacityKeyOut, rateKey⟩, inner, seed⟩, keySlot, otherSlots⟩ := θ
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv θ := by
    obtain ⟨⟨⟨capacityKeyIn, capacityKeyOut, rateKey⟩, inner, seed⟩, keySlot, otherSlots⟩ := θ
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem derivationStage_capacityKeyIn (θ : SlottedTable) :
    (derivationStage θ).1.1.capacityKeyIn = θ.1.1.capacityKeyIn :=
  rfl

theorem derivationStage_capacityKeyOut (θ : SlottedTable) :
    (derivationStage θ).1.1.capacityKeyOut = θ.1.1.capacityKeyOut :=
  rfl

theorem derivationStage_inner (θ : SlottedTable) : (derivationStage θ).1.2.1 = θ.1.2.1 :=
  rfl

theorem derivationStage_seed (θ : SlottedTable) : (derivationStage θ).1.2.2 = θ.1.2.2 :=
  rfl

theorem derivationStage_keySlot (θ : SlottedTable) : (derivationStage θ).2.1 = θ.2.1 :=
  rfl

section injective

variable (θ : SlottedTable)
  (hposition : Function.Injective
    (derivationPositions θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1))
include hposition

theorem derivationStage_rateKey_of_notMem {capacity : CapacityBits}
    (h : ∀ domain : OtherDomain,
      hiddenCapacity θ.1.1 θ.1.2.1 (derivationCell (slotParameter θ.2.1) domain.1 θ.1.2.2) ≠
        capacity) :
    (derivationStage θ).1.1.rateKey capacity = θ.1.1.rateKey capacity := by
  change (derivationExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1
    (θ.1.1.rateKey, θ.2.2)).1 capacity = _
  rw [derivationExchange_of_injective _ _ _ _ _ hposition]
  exact exchangeMany_fst_of_notMem _ hposition _ _ h

theorem derivationStage_rateKey_position (domain : OtherDomain) :
    (derivationStage θ).1.1.rateKey
        (hiddenCapacity θ.1.1 θ.1.2.1 (derivationCell (slotParameter θ.2.1) domain.1 θ.1.2.2)) =
      θ.2.2 domain := by
  change (derivationExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1
    (θ.1.1.rateKey, θ.2.2)).1 _ = _
  rw [derivationExchange_of_injective _ _ _ _ _ hposition]
  exact exchangeMany_fst_position _ hposition _ _ domain

theorem derivationStage_otherSlot (domain : OtherDomain) :
    (derivationStage θ).2.2 domain =
      innerRate θ.1.1 θ.1.2.1 (derivationCell (slotParameter θ.2.1) domain.1 θ.1.2.2) +
        θ.1.1.rateKey
          (hiddenCapacity θ.1.1 θ.1.2.1
            (derivationCell (slotParameter θ.2.1) domain.1 θ.1.2.2)) := by
  change (derivationExchange θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1 θ.1.2.2 θ.2.1
    (θ.1.1.rateKey, θ.2.2)).2 domain = _
  rw [derivationExchange_of_injective _ _ _ _ _ hposition]
  rfl

end injective

/-! ### The seed stage and the split -/

/-- **The seed stage**: stage `0`, then stage `A`. -/
noncomputable def seedStage : SlottedTable ≃ SlottedTable := keyStage.trans derivationStage

theorem seedStage_apply (θ : SlottedTable) : seedStage θ = derivationStage (keyStage θ) :=
  rfl

theorem seedStage_capacityKeyIn (θ : SlottedTable) :
    (seedStage θ).1.1.capacityKeyIn = θ.1.1.capacityKeyIn := by
  rw [seedStage_apply, derivationStage_capacityKeyIn, keyStage_capacityKeyIn]

theorem seedStage_capacityKeyOut (θ : SlottedTable) :
    (seedStage θ).1.1.capacityKeyOut = θ.1.1.capacityKeyOut := by
  rw [seedStage_apply, derivationStage_capacityKeyOut, keyStage_capacityKeyOut]

theorem seedStage_inner (θ : SlottedTable) : (seedStage θ).1.2.1 = θ.1.2.1 :=
  rfl

theorem seedStage_seed (θ : SlottedTable) : (seedStage θ).1.2.2 = θ.1.2.2 :=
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
  rfl

theorem seedReparam_fst (θ : SlottedTable) :
    (seedReparam θ).1 = ((seedStage θ).1.1, (seedStage θ).1.2.1, (seedStage θ).2) :=
  rfl

/-! ### The hidden positions and the good set -/

/-- **The hidden positions** of a table: the hidden capacities of all its seed derivations, at
the table's own parameter. -/
def hiddenPositions (θ : SlottedTable) (domain : KeygenDomain) : CapacityBits :=
  hiddenCapacity θ.1.1 θ.1.2.1 ((decomposedTable θ.1).seedCell domain)

/-- **The good set of the seed stage**: the hidden positions are distinct. -/
def GoodSeedStage (θ : SlottedTable) : Prop := Function.Injective (hiddenPositions θ)

theorem slotParameter_keyStage (θ : SlottedTable) :
    slotParameter (keyStage θ).2.1 = (decomposedTable θ.1).parameter := by
  rw [keyStage_keySlot, slotParameter, HonestTable.parameter,
    HonestTable.keysOutput_decomposedTable]
  rfl

theorem HonestTable.keygenParameter_of_ne (L : HonestTable) {domain : KeygenDomain}
    (h : domain ≠ .keys) : L.keygenParameter domain = L.parameter := by
  cases domain with
  | keys => exact absurd rfl h
  | _ => rfl

theorem derivationCell_keyStage (θ : SlottedTable) (domain : OtherDomain) :
    derivationCell (slotParameter (keyStage θ).2.1) domain.1 θ.1.2.2 =
      (decomposedTable θ.1).seedCell domain.1 := by
  rw [slotParameter_keyStage, HonestTable.seedCell_eq,
    HonestTable.keygenParameter_of_ne _ domain.2]
  rfl

theorem derivationPositions_keyStage (θ : SlottedTable) (domain : OtherDomain) :
    derivationPositions (keyStage θ).1.1.capacityKeyIn (keyStage θ).1.1.capacityKeyOut
        (keyStage θ).1.2.1 (keyStage θ).1.2.2 (keyStage θ).2.1 domain =
      hiddenPositions θ domain.1 := by
  rw [derivationPositions_eq, keyStage_inner, keyStage_seed, derivationCell_keyStage]
  rfl

theorem GoodSeedStage.derivationPositions_injective {θ : SlottedTable} (hgood : GoodSeedStage θ) :
    Function.Injective (derivationPositions (keyStage θ).1.1.capacityKeyIn
      (keyStage θ).1.1.capacityKeyOut (keyStage θ).1.2.1 (keyStage θ).1.2.2 (keyStage θ).2.1) := by
  intro domain domain' h
  rw [derivationPositions_keyStage, derivationPositions_keyStage] at h
  exact Subtype.ext (hgood h)

theorem hiddenPositions_keys (θ : SlottedTable) :
    hiddenPositions θ .keys = hiddenCapacity θ.1.1 θ.1.2.1 (keyCell θ.1.2.2) :=
  rfl

/-! ### The transfer facts -/

section transfer

variable {θ : SlottedTable} (hgood : GoodSeedStage θ)
include hgood

/-- Off the hidden positions, `rateKey` is unchanged by the seed stage. -/
theorem seedStage_rateKey_of_notMem {capacity : CapacityBits}
    (h : ∀ domain, hiddenPositions θ domain ≠ capacity) :
    (seedStage θ).1.1.rateKey capacity = θ.1.1.rateKey capacity := by
  rw [seedStage_apply, derivationStage_rateKey_of_notMem _ hgood.derivationPositions_injective
    (fun domain ↦ by
      have := h domain.1
      rwa [← derivationPositions_keyStage, derivationPositions_eq, keyStage_inner,
        keyStage_seed] at this),
    keyStage_rateKey_of_ne _ (h .keys).symm]

/-- The key slot holds the key derivation's output. -/
theorem seedStage_keySlot :
    (seedStage θ).2.1 =
      innerRate θ.1.1 θ.1.2.1 (keyCell θ.1.2.2) + θ.1.1.rateKey (hiddenPositions θ .keys) := by
  rw [seedStage_apply, derivationStage_keySlot, keyStage_keySlot]
  rfl

/-- **The key derivation is read off the key slot.** -/
theorem keysOutput_eq_keySlot :
    (decomposedTable θ.1).keysOutput =
      rateOutput shakeOutputBits shakeOutputBits_le_rateBits (seedStage θ).2.1 := by
  rw [seedStage_keySlot hgood, HonestTable.keysOutput_decomposedTable]
  rfl

/-- A slot of another derivation holds that derivation's output. -/
theorem seedStage_otherSlot (domain : OtherDomain) :
    (seedStage θ).2.2 domain =
      innerRate θ.1.1 θ.1.2.1 ((decomposedTable θ.1).seedCell domain.1) +
        θ.1.1.rateKey (hiddenPositions θ domain.1) := by
  rw [seedStage_apply, derivationStage_otherSlot _ hgood.derivationPositions_injective,
    keyStage_inner, keyStage_seed, derivationCell_keyStage, keyStage_rateKey_of_ne]
  · rfl
  · intro h
    exact domain.2 (hgood h)

/-- **A SHAKE256 derivation (the chain starts, the FORS secrets) is read off its slot.** -/
theorem secrets_eq_otherSlot (domain : OtherDomain)
    (hpadding : slotPadding (.keygen domain.1) = shakePadFirst) :
    (decomposedTable θ.1).secrets domain.1 =
      rateOutput shakeOutputBits shakeOutputBits_le_rateBits ((seedStage θ).2.2 domain) := by
  rw [seedStage_otherSlot hgood, HonestTable.secrets,
    HonestTable.shakeValue_of_lt _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide),
    decomposedTable_view, spongeOutput_spongePerm_singleton, hiddenPositions,
    HonestTable.seedCell_eq, HonestTable.keygenParameter_of_ne _ domain.2, derivationCell, hpadding]

/-- **A Keccak-256 derivation (a surrogate) is read off its slot.** -/
theorem derived_eq_otherSlot (domain : OtherDomain)
    (hpadding : slotPadding (.keygen domain.1) = padFirst) :
    (decomposedTable θ.1).derived domain.1 =
      truncateHash (rateOutput hashOutputBits (by decide) ((seedStage θ).2.2 domain)) := by
  rw [seedStage_otherSlot hgood, HonestTable.derived,
    HonestTable.keccakValue_of_lt _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide),
    decomposedTable_view, spongeOutput_spongePerm_singleton, hiddenPositions,
    HonestTable.seedCell_eq, HonestTable.keygenParameter_of_ne _ domain.2, derivationCell, hpadding]

end transfer

/-! ## Sponge values off the changed capacities -/

section roundCapacities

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

end roundCapacities

/-- A one-block call reads `rateKey` at its hidden capacity only. -/
theorem roundCapacities_singleton (keys : SpongeKeys RateBits CapacityBits)
    (inner : Equiv.Perm SpongeState) (block : RateBits) :
    roundCapacities keys inner 0 [block] = [hiddenCapacity keys inner block] := by
  simp [roundCapacities, roundCapacity, hiddenCapacity, innerRate]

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
  rw [HonestTable.keccakValue, HonestTable.keccakValue, decomposedTable_view, decomposedTable_view,
    spongeOutput_eq_of_rateKey_eq hin hout inner _ h]

/-- **SHAKE256 agrees** under two decompositions with the same capacity keys whose `rateKey`s
agree at the capacities the call's rounds read. -/
theorem shakeValue_decomposedTable_eq {keys keys' : SpongeKeys RateBits CapacityBits}
    (hin : keys'.capacityKeyIn = keys.capacityKeyIn)
    (hout : keys'.capacityKeyOut = keys.capacityKeyOut) (inner : Equiv.Perm SpongeState)
    (seed : MasterSeed) (input : HashInput)
    (h : ∀ capacity ∈ roundCapacities keys inner 0 (blocks shakePadFirst input),
      keys'.rateKey capacity = keys.rateKey capacity) :
    (decomposedTable (keys', inner, seed)).shakeValue input =
      (decomposedTable (keys, inner, seed)).shakeValue input := by
  rw [HonestTable.shakeValue, HonestTable.shakeValue, decomposedTable_view, decomposedTable_view,
    spongeOutput_eq_of_rateKey_eq hin hout inner _ h]

/-- **The public hash values of the seed stage.** On the good set, a Keccak-256 call none of whose
rounds reads `rateKey` at a hidden position has the same value under the staged keys as under the
table's. -/
theorem keccakValue_seedStage_eq {θ : SlottedTable} (hgood : GoodSeedStage θ) (input : HashInput)
    (h : ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0 (blocks padFirst input),
      ∀ domain, hiddenPositions θ domain ≠ capacity) :
    (decomposedTable ((seedStage θ).1.1, θ.1.2.1, θ.1.2.2)).keccakValue input =
      (decomposedTable θ.1).keccakValue input :=
  keccakValue_decomposedTable_eq (seedStage_capacityKeyIn θ) (seedStage_capacityKeyOut θ) θ.1.2.1
    θ.1.2.2 input fun capacity hcapacity ↦ seedStage_rateKey_of_notMem hgood (h capacity hcapacity)

theorem shakeValue_seedStage_eq {θ : SlottedTable} (hgood : GoodSeedStage θ) (input : HashInput)
    (h : ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0 (blocks shakePadFirst input),
      ∀ domain, hiddenPositions θ domain ≠ capacity) :
    (decomposedTable ((seedStage θ).1.1, θ.1.2.1, θ.1.2.2)).shakeValue input =
      (decomposedTable θ.1).shakeValue input :=
  shakeValue_decomposedTable_eq (seedStage_capacityKeyIn θ) (seedStage_capacityKeyOut θ) θ.1.2.1
    θ.1.2.2 input fun capacity hcapacity ↦ seedStage_rateKey_of_notMem hgood (h capacity hcapacity)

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
          ((Fintype.card SlottedTable - G.card : ℕ) : ℝ≥0∞) :=
  avg_hiddenMass_seedCells_le I seedReparam memory₀ xθ ρθ hρθ hρθ₁ x ρ hρ hρ₁ G hG j

end view

end leanSphincs.Quantum

end
