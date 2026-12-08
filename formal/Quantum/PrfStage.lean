module

public import Quantum.SeedStage

@[expose] public section

/-!
# The `SK.prf` stage: hiding the randomizer key

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 6: the reparametrization of the
honest table that the key-level view lemma of `Quantum/HiddenCells.lean`
(`avg_hiddenMass_prfKeyCells_le`) asks for. The view lemma needs the tables split into public
data and the randomizer key `SK.prf`, with `SK.prf` uniform and independent of the public part,
and the challenger's run a function of the public part on a good set. `SK.prf` is bytes `18` to
`49` of the key derivation's output, which the seed stage (`Quantum/SeedStage.lean`) moves into
the key slot; so after the seed stage `SK.prf` is a slice of a uniform slot, and splitting the
key slot into `P`, `SK.prf` and the rest makes it a coordinate of its own. The randomizer hashes
`SK.prf ‖ P ‖ M'` are the only honest calls whose input holds `SK.prf`; their cells are the
`capacityKeyIn` cells `prfKeyCells prf`. This file hides, together with `SK.prf`, the
`capacityKeyIn` entries at those cells, by exchanging them with fresh uniform slots: the
positions at which the randomizer hashes read `rateKey` are then functions of hidden data that is
uniform and independent of the public part, which is what the count of the lazily sampled
randomizers (a later part) needs. The randomizers themselves are not touched here: the
challenger that draws them from fresh slots at signing time, and the comparison with the honest
challenger, are later parts of S3.

* **Splitting a bit vector at a prefix.** `prefixSplit len`: a vector of `n` bits as its first
  `len` bits and the remaining `n - len`, a bijection.
* **The cells keyed by a randomizer key.** `cellSplit`: a cell as its first `256` bits and its
  `PrfSuffix`, the remaining `832`; `prfCell prf suffix`, the cell with the randomizer key `prf`
  and the suffix `suffix`; `prfOf_prfCell`, `prfCell_prfOf`, `prfCell_injective`: the cells
  holding `prf` (`prfKeyCells prf`) are exactly the `prfCell prf suffix`, one per suffix.
* **The key slot.** `keySlotSplit`: the key slot as `P` (`KeyFront`, its first `144` bits),
  `SK.prf` (the next `256`) and the rest (`KeyRest`); `slotParameter_eq_keySlotSplit`,
  `slotPrf_eq_keySlotSplit`: `P` and `SK.prf` are read off the first two parts.
* **The tables with κ-slots** `PrfTable`: a table with slots and `KappaSlots`, a fresh capacity
  per suffix. The κ-slots are drawn uniformly and ignored by the game
  (`inv_card_mul_sum_prfTable`: they average out).
* **The exchange** `prfExchange prf`: `capacityKeyIn` at the cells `prfCell prf suffix` takes
  the κ-slot of `suffix` and the κ-slot takes the entry; a bijection for every `prf`
  (`exchangeMany` of the seed stage, unguarded, since the cells of distinct suffixes are
  distinct).
* **The reparametrization** `prfReparam : PrfTable ≃ PrfPublic × (HashOutput × KappaSlots)`:
  the seed stage, the split of the key slot, and the exchange at the table's `SK.prf`.
  `PrfPublic` is the keys (with the κ-slots' values at the cells of `SK.prf`), the inner
  permutation, the seed, the two public parts of the key slot and the other slots. Its hidden
  coordinates are the table's `SK.prf` (`prfReparam_prf`) and the honest `capacityKeyIn` entries
  at its cells (`prfReparam_kappa`); the public coordinates are those of the seed stage, with
  `capacityKeyIn` changed at the cells of `SK.prf` only (`prfReparam_capacityKeyIn_of_notMem`,
  `prfReparam_capacityKeyOut`, `prfReparam_rateKey`, `prfReparam_inner`, `prfReparam_seed`,
  `prfReparam_otherSlots`, `prfReparam_keyFront`, `prfReparam_keyRest`).
* `avg_hiddenMass_prfKeyCells_prfReparam_le`: the key-level view lemma at `prfReparam`: if, on
  the tables of `G`, the run is a function of the public part, the hidden mass of a call at the
  cells holding the table's `SK.prf` is at most `2^-256` on average, plus the fraction of tables
  outside `G`. The hidden coordinate is `SK.prf` and the `capacityKeyIn` entries jointly, and the
  hidden set depends on `SK.prf` alone (`avg_hiddenMass_prod_le`, the view lemma for a hidden
  set that depends on the first of two jointly uniform hidden coordinates).

**What is not here.** The challenger that draws the randomizers from fresh slots at signing time
(the lazy sampling of §3.4), the exchange of `rateKey` at the positions of the signed messages'
randomizer cells with those slots, the count of the tables on which those positions collide
with each other or with the seed derivations' positions, and the good set on which the honest
values are functions of `PrfPublic` are later parts of S3.

**Status.** This file states no security bound: it reparametrizes the honest table and
instantiates a generic view lemma. No theorem concludes `QuantumStronglyUnforgeableRpm` at this
stage.
-/

open Finset
open Matrix
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Splitting a bit vector at a prefix -/

section split

variable {α : Type} {n : ℕ}

/-- **The split of a vector at its first `len` entries**: the first `len` entries and the
remaining `n - len`. -/
def prefixSplit (len : ℕ) (hlen : len ≤ n) :
    (Fin n → α) ≃ (Fin len → α) × (Fin (n - len) → α) where
  toFun f := (fun i ↦ f ⟨i.val, by omega⟩, fun i ↦ f ⟨len + i.val, by omega⟩)
  invFun pair := fun i ↦
    if h : i.val < len then pair.1 ⟨i.val, h⟩ else pair.2 ⟨i.val - len, by omega⟩
  left_inv f := by
    funext i
    change (if h : i.val < len then f ⟨i.val, by omega⟩ else f ⟨len + (i.val - len), by omega⟩)
      = f i
    split_ifs with h
    · rfl
    · exact congrArg f (Fin.ext (by dsimp only; omega))
  right_inv pair := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · change (if h : i.val < len then pair.1 ⟨i.val, h⟩ else pair.2 ⟨i.val - len, by omega⟩) =
        pair.1 i
      rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
    · change (if h : len + i.val < len then pair.1 ⟨len + i.val, h⟩
        else pair.2 ⟨len + i.val - len, by omega⟩) = pair.2 i
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      exact congrArg pair.2 (Fin.ext (by dsimp only; omega))

theorem prefixSplit_fst (len : ℕ) (hlen : len ≤ n) (f : Fin n → α) (i : Fin len) :
    (prefixSplit len hlen f).1 i = f ⟨i.val, by omega⟩ :=
  rfl

theorem prefixSplit_snd (len : ℕ) (hlen : len ≤ n) (f : Fin n → α) (i : Fin (n - len)) :
    (prefixSplit len hlen f).2 i = f ⟨len + i.val, by omega⟩ :=
  rfl

theorem prefixSplit_symm_of_lt (len : ℕ) (hlen : len ≤ n)
    (pair : (Fin len → α) × (Fin (n - len) → α)) {i : Fin n} (h : i.val < len) :
    (prefixSplit len hlen).symm pair i = pair.1 ⟨i.val, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem prefixSplit_symm_of_le (len : ℕ) (hlen : len ≤ n)
    (pair : (Fin len → α) × (Fin (n - len) → α)) {i : Fin n} (h : len ≤ i.val) :
    (prefixSplit len hlen).symm pair i = pair.2 ⟨i.val - len, by omega⟩ :=
  dite_eq_right_of_eq_false (eq_false (not_lt.2 h))

end split

variable [Params]

/-! ## The cells keyed by a randomizer key -/

/-- The bits of a cell after its randomizer key: `832` of them. -/
abbrev PrfSuffix : Type := Fin (rateBits - hashOutputBits) → ZMod 2

theorem hashOutputBits_eq : hashOutputBits = 256 := rfl

theorem rateBits_eq : rateBits = 1088 := rfl

theorem hashOutputBits_le_rateBits : hashOutputBits ≤ rateBits := by decide

/-- A cell as its first `256` bits and its suffix. -/
def cellSplit : RateBits ≃ (Fin hashOutputBits → ZMod 2) × PrfSuffix :=
  prefixSplit hashOutputBits hashOutputBits_le_rateBits

/-- **The cell with the randomizer key `prf` and the suffix `suffix`.** -/
def prfCell (prf : HashOutput) (suffix : PrfSuffix) : RateBits :=
  cellSplit.symm (bitsEquiv hashOutputBits prf, suffix)

/-- The randomizer key a block holds is the first part of its split. -/
theorem prfOf_eq_cellSplit (block : RateBits) :
    prfOf block = (bitsEquiv hashOutputBits).symm (cellSplit block).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hout := hashOutputBits_eq
  have hrate := rateBits_eq
  have h1 : (prfOf block).getLsbD j = decide (block ⟨8 * 0 + j, by omega⟩ = 1) :=
    getLsbD_blockSlice 0 32 (by decide) block j hj
  rw [h1, getLsbD_bitsEquiv_symm _ _ j hj, cellSplit, prefixSplit_fst]
  have hidx : (⟨8 * 0 + j, by omega⟩ : Fin rateBits) = ⟨j, by omega⟩ := Fin.ext (by simp)
  rw [hidx]

theorem prfOf_prfCell (prf : HashOutput) (suffix : PrfSuffix) :
    prfOf (prfCell prf suffix) = prf := by
  rw [prfOf_eq_cellSplit, prfCell, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem prfCell_prfOf (block : RateBits) :
    prfCell (prfOf block) (cellSplit block).2 = block := by
  rw [prfCell, prfOf_eq_cellSplit, Equiv.apply_symm_apply]
  exact cellSplit.symm_apply_apply block

theorem prfCell_injective (prf : HashOutput) : Function.Injective (prfCell prf) := by
  intro suffix suffix' h
  have h' := congrArg (fun block ↦ (cellSplit block).2) h
  simpa only [prfCell, Equiv.apply_symm_apply] using h'

theorem prfCell_mem_prfKeyCells (prf : HashOutput) (suffix : PrfSuffix) :
    prfCell prf suffix ∈ prfKeyCells prf :=
  prfOf_prfCell prf suffix

theorem prfCell_ne_of_notMem {prf : HashOutput} {cell : RateBits} (h : cell ∉ prfKeyCells prf)
    (suffix : PrfSuffix) : prfCell prf suffix ≠ cell :=
  fun heq ↦ h (heq ▸ prfCell_mem_prfKeyCells prf suffix)

/-! ## The key slot: `P`, `SK.prf` and the rest -/

theorem publicParameterBits_eq : publicParameterBits = 144 := by
  rw [publicParameterBits, digestBits, hashBytes_eq]

theorem digestBits_eq : digestBits = 144 := by rw [digestBits, hashBytes_eq]

theorem frontIndex_lt (i : Fin publicParameterBits) : i.val < rateBits := by
  have := publicParameterBits_eq; have := rateBits_eq; have := i.isLt; omega

theorem prfIndex_lt (i : Fin hashOutputBits) : publicParameterBits + i.val < rateBits := by
  have := publicParameterBits_eq; have := rateBits_eq; have := hashOutputBits_eq
  have := i.isLt; omega

theorem restIndex_lt (i : Fin (rateBits - publicParameterBits - hashOutputBits)) :
    publicParameterBits + (hashOutputBits + i.val) < rateBits := by
  have := publicParameterBits_eq; have := rateBits_eq; have := hashOutputBits_eq
  have := i.isLt; omega

theorem publicParameterBits_le_rateBits : publicParameterBits ≤ rateBits := by
  rw [publicParameterBits_eq]; decide

theorem hashOutputBits_le_rateBits_sub : hashOutputBits ≤ rateBits - publicParameterBits := by
  rw [publicParameterBits_eq]; decide

/-- The first `144` bits of the key slot: `P`. -/
abbrev KeyFront : Type := Fin publicParameterBits → ZMod 2

/-- The bits of the key slot after `SK.prf`. -/
abbrev KeyRest : Type := Fin (rateBits - publicParameterBits - hashOutputBits) → ZMod 2

/-- **The key slot as `P`, `SK.prf` and the rest.** -/
def keySlotSplit : RateBits ≃ KeyFront × (HashOutput × KeyRest) :=
  (prefixSplit publicParameterBits publicParameterBits_le_rateBits).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((prefixSplit hashOutputBits hashOutputBits_le_rateBits_sub).trans
        (Equiv.prodCongr (bitsEquiv hashOutputBits).symm (Equiv.refl _))))

theorem keySlotSplit_front (slot : RateBits) :
    (keySlotSplit slot).1 = fun i ↦ slot ⟨i.val, frontIndex_lt i⟩ :=
  rfl

theorem keySlotSplit_prf (slot : RateBits) :
    (keySlotSplit slot).2.1 =
      (bitsEquiv hashOutputBits).symm fun i ↦ slot ⟨publicParameterBits + i.val, prfIndex_lt i⟩ :=
  rfl

theorem keySlotSplit_rest (slot : RateBits) :
    (keySlotSplit slot).2.2 =
      fun i ↦ slot ⟨publicParameterBits + (hashOutputBits + i.val), restIndex_lt i⟩ :=
  rfl

/-- `SK.prf` read off the key slot. -/
def slotPrf (slot : RateBits) : HashOutput :=
  keyPrf (rateReading (ShakeRead.bytes .keys) HonestTable.keysBytes_le slot)

theorem keysBytes_eq : ShakeRead.bytes .keys = 50 := by
  rw [ShakeRead.bytes, hashBytes_eq]

theorem keysBits_le_shakeOutputBits : 8 * ShakeRead.bytes .keys ≤ shakeOutputBits :=
  Nat.mul_le_mul_left 8 (ShakeRead.bytes_le .keys)

/-- `P` is read off the first part of the split key slot. -/
theorem slotParameter_eq_keySlotSplit (slot : RateBits) :
    slotParameter slot = (bitsEquiv publicParameterBits).symm (keySlotSplit slot).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hkeys := keysBytes_eq
  have hshake := keysBits_le_shakeOutputBits
  have hpar := publicParameterBits_eq
  have hd := digestBits_eq
  rw [slotParameter, keyParameter, BitVec.getLsbD_extractLsb',
    getLsbD_rateReading _ _ _ _ (by omega), getLsbD_bitsEquiv_symm _ _ j hj, keySlotSplit_front]
  have hlt : j < 8 * ShakeRead.bytes .keys := by omega
  simp only [hj, decide_true, Bool.true_and, Nat.zero_add, hlt, exists_true_left]

/-- `SK.prf` is read off the second part of the split key slot. -/
theorem slotPrf_eq_keySlotSplit (slot : RateBits) : slotPrf slot = (keySlotSplit slot).2.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hkeys := keysBytes_eq
  have hshake := keysBits_le_shakeOutputBits
  have hpar := publicParameterBits_eq
  have hd := digestBits_eq
  have hout := hashOutputBits_eq
  rw [slotPrf, keyPrf, BitVec.getLsbD_extractLsb', getLsbD_rateReading _ _ _ _ (by omega),
    keySlotSplit_prf, getLsbD_bitsEquiv_symm _ _ j hj]
  have hlt : digestBits + j < 8 * ShakeRead.bytes .keys := by omega
  simp only [hj, decide_true, Bool.true_and, hlt, exists_true_left]
  rfl

/-! ## The tables with κ-slots -/

/-- **The κ-slots**: a fresh capacity per suffix, drawn uniformly and ignored by the game. -/
abbrev KappaSlots : Type := PrfSuffix → CapacityBits

/-- **A table with κ-slots**: a table with slots and the κ-slots. -/
abbrev PrfTable : Type := SlottedTable × KappaSlots

/-- **The κ-slots average out**: the uniform average over the tables with κ-slots of a function
of the table with slots is the uniform average over the tables with slots. -/
theorem inv_card_mul_sum_prfTable (f : SlottedTable → ℝ≥0∞) :
    (Fintype.card PrfTable : ℝ≥0∞)⁻¹ * ∑ θ : PrfTable, f θ.1 =
      (Fintype.card SlottedTable : ℝ≥0∞)⁻¹ * ∑ θ : SlottedTable, f θ :=
  inv_card_mul_sum_fst f

/-! ## The exchange of the `capacityKeyIn` entries at the cells of `SK.prf` -/

/-- **The exchange at `prf`**: `capacityKeyIn` at the cell `prfCell prf suffix` takes the κ-slot
of `suffix`, and the κ-slot takes the entry. -/
noncomputable def prfExchange (prf : HashOutput) :
    (RateBits → CapacityBits) × KappaSlots ≃ (RateBits → CapacityBits) × KappaSlots :=
  exchangeMany (prfCell prf) (prfCell_injective prf) fun _ ↦ 0

theorem prfExchange_fst_of_notMem (prf : HashOutput)
    (pair : (RateBits → CapacityBits) × KappaSlots) {cell : RateBits}
    (hcell : cell ∉ prfKeyCells prf) : (prfExchange prf pair).1 cell = pair.1 cell :=
  exchangeMany_fst_of_notMem _ _ _ _ fun suffix ↦ prfCell_ne_of_notMem hcell suffix

theorem prfExchange_fst_prfCell (prf : HashOutput)
    (pair : (RateBits → CapacityBits) × KappaSlots) (suffix : PrfSuffix) :
    (prfExchange prf pair).1 (prfCell prf suffix) = pair.2 suffix :=
  exchangeMany_fst_position _ _ _ _ suffix

theorem prfExchange_snd (prf : HashOutput) (pair : (RateBits → CapacityBits) × KappaSlots)
    (suffix : PrfSuffix) : (prfExchange prf pair).2 suffix = pair.1 (prfCell prf suffix) := by
  rw [prfExchange, exchangeMany_snd, zero_add]

/-- The exchange, at the randomizer key of the first coordinate. -/
noncomputable def prfDependentExchange :
    HashOutput × ((RateBits → CapacityBits) × KappaSlots) ≃
      HashOutput × ((RateBits → CapacityBits) × KappaSlots) where
  toFun pair := (pair.1, prfExchange pair.1 pair.2)
  invFun pair := (pair.1, (prfExchange pair.1).symm pair.2)
  left_inv pair := by simp only [Equiv.symm_apply_apply]
  right_inv pair := by simp only [Equiv.apply_symm_apply]

/-! ## The reparametrization -/

/-- The coordinates of a table with κ-slots other than `SK.prf`, `capacityKeyIn` and the
κ-slots: `capacityKeyOut`, `rateKey`, the inner permutation, the seed, the two public parts of
the key slot and the other slots. -/
abbrev PrfRest : Type :=
  (RateBits → CapacityBits) × (CapacityBits → RateBits) × Equiv.Perm SpongeState × MasterSeed ×
    KeyFront × KeyRest × OtherSlots

/-- **The public part of the `SK.prf` stage**: the keys, the inner permutation, the seed, the
two public parts of the key slot and the other slots. -/
abbrev PrfPublic : Type :=
  SpongeKeys RateBits CapacityBits × Equiv.Perm SpongeState × MasterSeed ×
    (KeyFront × KeyRest) × OtherSlots

/-- A table with κ-slots as its coordinates: `SK.prf` (read off the key slot) with
`capacityKeyIn` and the κ-slots in front, the rest behind. -/
def prfCoordinates :
    PrfTable ≃ (HashOutput × ((RateBits → CapacityBits) × KappaSlots)) × PrfRest where
  toFun θ := (((keySlotSplit θ.1.2.1).2.1, (θ.1.1.1.capacityKeyIn, θ.2)),
    (θ.1.1.1.capacityKeyOut, θ.1.1.1.rateKey, θ.1.1.2.1, θ.1.1.2.2, (keySlotSplit θ.1.2.1).1,
      (keySlotSplit θ.1.2.1).2.2, θ.1.2.2))
  invFun pair := (((SpongeKeys.mk pair.1.2.1 pair.2.1 pair.2.2.1, pair.2.2.2.1, pair.2.2.2.2.1),
    (keySlotSplit.symm (pair.2.2.2.2.2.1, pair.1.1, pair.2.2.2.2.2.2.1), pair.2.2.2.2.2.2.2)),
    pair.1.2.2)
  left_inv θ := by
    obtain ⟨⟨⟨keys, inner, seed⟩, slot, others⟩, κ⟩ := θ
    show (((SpongeKeys.mk keys.capacityKeyIn keys.capacityKeyOut keys.rateKey, inner, seed),
      (keySlotSplit.symm
        ((keySlotSplit slot).1, (keySlotSplit slot).2.1, (keySlotSplit slot).2.2), others)), κ) = _
    rw [show ((keySlotSplit slot).1, (keySlotSplit slot).2.1, (keySlotSplit slot).2.2) =
      keySlotSplit slot from rfl, Equiv.symm_apply_apply]
  right_inv pair := by
    obtain ⟨⟨prf, capacityKeyIn, κ⟩, capacityKeyOut, rateKey, inner, seed, front, rest, others⟩ :=
      pair
    show (((keySlotSplit (keySlotSplit.symm (front, prf, rest))).2.1, (capacityKeyIn, κ)),
      (capacityKeyOut, rateKey, inner, seed,
        (keySlotSplit (keySlotSplit.symm (front, prf, rest))).1,
        (keySlotSplit (keySlotSplit.symm (front, prf, rest))).2.2, others)) = _
    rw [Equiv.apply_symm_apply]

/-- The coordinates after the exchange, as the public part and the hidden coordinates. -/
def prfSplit :
    (HashOutput × ((RateBits → CapacityBits) × KappaSlots)) × PrfRest ≃
      PrfPublic × (HashOutput × KappaSlots) where
  toFun pair := ((SpongeKeys.mk pair.1.2.1 pair.2.1 pair.2.2.1, pair.2.2.2.1, pair.2.2.2.2.1,
    (pair.2.2.2.2.2.1, pair.2.2.2.2.2.2.1), pair.2.2.2.2.2.2.2), (pair.1.1, pair.1.2.2))
  invFun pair := ((pair.2.1, (pair.1.1.capacityKeyIn, pair.2.2)),
    (pair.1.1.capacityKeyOut, pair.1.1.rateKey, pair.1.2.1, pair.1.2.2.1, pair.1.2.2.2.1.1,
      pair.1.2.2.2.1.2, pair.1.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The reparametrization hiding `SK.prf`**: the seed stage, the coordinates, the exchange at
the table's `SK.prf`, and the split into the public part and the hidden coordinates. -/
noncomputable def prfReparam : PrfTable ≃ PrfPublic × (HashOutput × KappaSlots) :=
  (Equiv.prodCongr seedStage (Equiv.refl KappaSlots)).trans
    (prfCoordinates.trans
      ((Equiv.prodCongr prfDependentExchange (Equiv.refl PrfRest)).trans prfSplit))

/-- `SK.prf` of a table with κ-slots: read off the key slot of its seed stage. -/
noncomputable def tablePrf (θ : PrfTable) : HashOutput := (keySlotSplit (seedStage θ.1).2.1).2.1

theorem prfReparam_apply (θ : PrfTable) :
    prfReparam θ = prfSplit ((prfDependentExchange
      ((prfCoordinates (seedStage θ.1, θ.2)).1), (prfCoordinates (seedStage θ.1, θ.2)).2)) :=
  rfl

/-- **The hidden coordinate `SK.prf`** is the table's randomizer key. -/
theorem prfReparam_prf (θ : PrfTable) : (prfReparam θ).2.1 = tablePrf θ :=
  rfl

/-- The table's randomizer key is the honest table's `SK.prf`. -/
theorem tablePrf_eq (θ : PrfTable) : tablePrf θ = (decomposedTable θ.1.1).prf := by
  rw [tablePrf, SeededHashes.prf, keysOutput_eq_keySlot, ← slotPrf, slotPrf_eq_keySlotSplit]

/-- **The hidden coordinate κ** holds the honest `capacityKeyIn` entries at the cells of
`SK.prf`. -/
theorem prfReparam_kappa (θ : PrfTable) (suffix : PrfSuffix) :
    (prfReparam θ).2.2 suffix = θ.1.1.1.capacityKeyIn (prfCell (tablePrf θ) suffix) := by
  rw [prfReparam_apply]
  change (prfExchange (tablePrf θ) ((seedStage θ.1).1.1.capacityKeyIn, θ.2)).2 suffix = _
  rw [prfExchange_snd, seedStage_capacityKeyIn]

theorem prfReparam_capacityKeyIn_of_notMem (θ : PrfTable) {cell : RateBits}
    (hcell : cell ∉ prfKeyCells (tablePrf θ)) :
    (prfReparam θ).1.1.capacityKeyIn cell = θ.1.1.1.capacityKeyIn cell := by
  rw [prfReparam_apply]
  change (prfExchange (tablePrf θ) ((seedStage θ.1).1.1.capacityKeyIn, θ.2)).1 cell = _
  rw [prfExchange_fst_of_notMem _ _ hcell, seedStage_capacityKeyIn]

theorem prfReparam_capacityKeyIn_prfCell (θ : PrfTable) (suffix : PrfSuffix) :
    (prfReparam θ).1.1.capacityKeyIn (prfCell (tablePrf θ) suffix) = θ.2 suffix := by
  rw [prfReparam_apply]
  change (prfExchange (tablePrf θ) ((seedStage θ.1).1.1.capacityKeyIn, θ.2)).1
    (prfCell (tablePrf θ) suffix) = _
  rw [prfExchange_fst_prfCell]

theorem prfReparam_capacityKeyOut (θ : PrfTable) :
    (prfReparam θ).1.1.capacityKeyOut = θ.1.1.1.capacityKeyOut :=
  seedStage_capacityKeyOut θ.1

theorem prfReparam_rateKey (θ : PrfTable) :
    (prfReparam θ).1.1.rateKey = (seedStage θ.1).1.1.rateKey :=
  rfl

theorem prfReparam_inner (θ : PrfTable) : (prfReparam θ).1.2.1 = θ.1.1.2.1 :=
  seedStage_inner θ.1

theorem prfReparam_seed (θ : PrfTable) : (prfReparam θ).1.2.2.1 = θ.1.1.2.2 :=
  seedStage_seed θ.1

theorem prfReparam_keyFront (θ : PrfTable) :
    (prfReparam θ).1.2.2.2.1.1 = (keySlotSplit (seedStage θ.1).2.1).1 :=
  rfl

theorem prfReparam_keyRest (θ : PrfTable) :
    (prfReparam θ).1.2.2.2.1.2 = (keySlotSplit (seedStage θ.1).2.1).2.2 :=
  rfl

theorem prfReparam_otherSlots (θ : PrfTable) :
    (prfReparam θ).1.2.2.2.2 = (seedStage θ.1).2.2 :=
  -- Pointwise: a `rfl` between the functions makes the elaborator unfold `seedStage`.
  funext fun _ ↦ funext fun _ ↦ rfl

/-- The key slot of the seed stage is recovered from the public part and `SK.prf`. -/
theorem keySlot_seedStage_eq (θ : PrfTable) :
    (seedStage θ.1).2.1 =
      keySlotSplit.symm ((prfReparam θ).1.2.2.2.1.1, (prfReparam θ).2.1,
        (prfReparam θ).1.2.2.2.1.2) := by
  rw [prfReparam_keyFront, prfReparam_prf, prfReparam_keyRest, tablePrf,
    show ((keySlotSplit (seedStage θ.1).2.1).1, (keySlotSplit (seedStage θ.1).2.1).2.1,
      (keySlotSplit (seedStage θ.1).2.1).2.2) = keySlotSplit (seedStage θ.1).2.1 from rfl,
    Equiv.symm_apply_apply]

/-! ## The key-level view lemma at the `SK.prf` stage -/

section view

variable {Memory : Type} [Fintype Memory] [DecidableEq Memory] {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- **The view lemma for a hidden set that depends on the first of two hidden coordinates.**
Reparametrize the uniformly drawn tables by `e : Θ ≃ P × (V₁ × V₂)` into public data and two
jointly uniform hidden coordinates, and let the hidden sets depend on the first, each cell
hidden for at most one value of it. If, on `G`, the run is a function of the public data, the
hidden mass of the `j`-th call of the programmed runtime, averaged over the tables, is at most
`1 / |V₁|` plus the fraction of tables outside `G`. -/
theorem avg_hiddenMass_prod_le {Θ P V₁ V₂ : Type} [Fintype Θ] [Fintype P] [Fintype V₁]
    [Nonempty V₁] [Fintype V₂] [Nonempty V₂] (e : Θ ≃ P × (V₁ × V₂))
    (hidden : V₁ → HiddenCells RateBits CapacityBits)
    (hmult : HiddenCells.Multiplicity hidden 1) (memory₀ : Memory)
    (xθ : Θ → QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρθ : Θ → Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
      (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρθ : ∀ θ, (ρθ θ).PosSemidef) (hρθ₁ : ∀ θ, ENNReal.ofReal (ρθ θ).trace.re ≤ 1)
    (x : P → QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρ : P → Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
      (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρ : ∀ p, (ρ p).PosSemidef) (hρ₁ : ∀ p, ENNReal.ofReal (ρ p).trace.re ≤ 1)
    (G : Finset Θ) (hG : ∀ θ ∈ G, xθ θ = x (e θ).1 ∧ ρθ θ = ρ (e θ).1) (j : ℕ) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, (programmedRuntime RateBits CapacityBits memory₀).queryWeight
        I (hiddenMass (hidden (e θ).2.1)) (xθ θ) (ρθ θ) j ≤
      (Fintype.card V₁ : ℝ≥0∞)⁻¹ +
        (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ - G.card : ℕ) : ℝ≥0∞) := by
  have hw : ∀ (_ : P) port σ, σ.PosSemidef →
      ∑ v : V₁ × V₂, hiddenMass (Memory := Memory) (hidden v.1) port σ ≤
        (Fintype.card V₂ : ℝ≥0∞) * ENNReal.ofReal σ.trace.re := by
    intro _ port σ hσ
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    gcongr
    exact (sum_hiddenMass_le (Memory := Memory) hidden 1 hmult port hσ).trans (by rw [one_mul])
  have h := avg_queryWeight_le (programmedRuntime RateBits CapacityBits memory₀) I e
    (fun θ ↦ (programmedRuntime RateBits CapacityBits memory₀).queryWeight I
      (hiddenMass (hidden (e θ).2.1)) (xθ θ) (ρθ θ) j)
    x ρ hρ hρ₁ (fun _ v ↦ hiddenMass (hidden v.1)) _ hw j G
    (fun θ hθ ↦ by rw [(hG θ hθ).1, (hG θ hθ).2])
    (fun θ _ ↦ ((programmedRuntime RateBits CapacityBits memory₀).queryWeight_le_ofReal_trace I
      (fun port _ hσ ↦ hiddenMass_le _ port hσ) _ (hρθ θ) j).trans (hρθ₁ θ))
  have hcard : (Fintype.card V₂ : ℝ≥0∞) * (Fintype.card (V₁ × V₂) : ℝ≥0∞)⁻¹ =
      (Fintype.card V₁ : ℝ≥0∞)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
      mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), mul_one]
  rwa [hcard] at h

/-- **The key-level view lemma at the `SK.prf` stage.** If, on the tables with κ-slots of `G`,
the run is the program `x p` from `ρ p` for the public part `p` of `prfReparam`, the hidden mass
of the `j`-th call of the programmed runtime at the cells holding the table's `SK.prf`, averaged
over the tables with κ-slots, is at most `2^-256` plus the fraction of tables outside `G`. -/
theorem avg_hiddenMass_prfKeyCells_prfReparam_le (memory₀ : Memory)
    (xθ : PrfTable → QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρθ : PrfTable → Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
      (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρθ : ∀ θ, (ρθ θ).PosSemidef) (hρθ₁ : ∀ θ, ENNReal.ofReal (ρθ θ).trace.re ≤ 1)
    (x : PrfPublic → QuantumComp L (hardwiredSpec RateBits CapacityBits Memory) W A)
    (ρ : PrfPublic → Matrix (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory))
      (A × QReg.of (HardwiredRegister RateBits CapacityBits Memory)) ℂ)
    (hρ : ∀ p, (ρ p).PosSemidef) (hρ₁ : ∀ p, ENNReal.ofReal (ρ p).trace.re ≤ 1)
    (G : Finset PrfTable)
    (hG : ∀ θ ∈ G, xθ θ = x (prfReparam θ).1 ∧ ρθ θ = ρ (prfReparam θ).1) (j : ℕ) :
    (Fintype.card PrfTable : ℝ≥0∞)⁻¹ *
        ∑ θ, (programmedRuntime RateBits CapacityBits memory₀).queryWeight I
          (hiddenMass (prfHiddenCells (decomposedTable θ.1.1).prf)) (xθ θ) (ρθ θ) j ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ +
        (Fintype.card PrfTable : ℝ≥0∞)⁻¹ *
          ((Fintype.card PrfTable - G.card : ℕ) : ℝ≥0∞) := by
  have h := avg_hiddenMass_prod_le I prfReparam prfHiddenCells prfHiddenCells_multiplicity
    memory₀ xθ ρθ hρθ hρθ₁ x ρ hρ hρ₁ G hG j
  simp only [prfReparam_prf, tablePrf_eq, card_hashOutput, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end view

end leanSphincs.Quantum

end
