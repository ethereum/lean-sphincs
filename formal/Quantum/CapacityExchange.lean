module

public import Quantum.DigestExchange
public import Quantum.KeygenPrfFraction

@[expose] public section

/-!
# The capacity exchange: the digest positions of the signed messages' attempts are fresh

Slice S5 of `quantum-security/qrpm-design.md` (§3.5, §3.8), part 6: the fraction of tables
that are not good for the digest exchange of `Quantum/DigestExchange.lean`, as far as the
positions of the digest cells go. The position of a digest cell is `positionOf` at
`capacityKeyIn` of the cell, and the cells (the parameter off the key slot, the root, `R_0` off
the randomizer slot, the message, the attempt) do not depend on `capacityKeyIn`, so the
exchange of `capacityKeyIn` at the cells with fresh **capacity slots** is a bijection of the
states with slots for every root and every injective list of messages, and under it the
positions of the original table are `positionOf` at the exchanged slots, a uniform family
independent of everything else. Under the fiber condition of `Quantum/CellPositions.lean` the
positions then collide with each other, or land in any set of `t` capacities computed from the
rest, for a fraction at most `(L² + L t) · 320 / 2^512` of the tables (`L` the number of
attempts of the signed messages), plus `2^-448` for the tables failing the fiber condition. A
digest cell holds `SK.prf` for a `L / 2^256` fraction.

The sets the positions are compared with (the hidden positions of the seed stage, the
randomizer positions, the capacities a lazy run of the honest calls reads) are taken as a
function of the exchanged state. They are functions of the original table that agree with those
of the exchanged state when no derivation round and no honest round enters at a digest cell: a
random block with the parameter and the padding in place, an event of the schedule's kind that
slice S6 counts with its siblings.

* **Collisions of a uniform family of positions.** `card_filter_collision_le`,
  `card_filter_mem_le`: the keys at which two cells' positions agree, or one cell's position
  lies in a set, under the fiber condition; `card_filter_not_injective_le`,
  `card_filter_exists_mem_le`: the unions over the labels.
* **The capacity slots and the exchange.** `CapacitySlots`, `labelCell` (the cell of a
  labelled attempt at a state), `labelCell_injective` (distinct labels have distinct cells for
  an injective list of messages, by the slot parser), `capacityExchange d root messages` (the
  swap of `capacityKeyIn` at the cells with the slots, when the cells are distinct),
  `capacityReparam root messages : DigestState × CapacitySlots ≃ …` (a bijection for every root
  and list of messages), `capacityComposedReparam m root messages` (after the `SK.prf` stage
  and the randomizer exchange).
* **The positions of a table at the exchanged slots.** `honestDigestPosition_eq_image`: on a
  table good for the randomizer exchange whose digest cells hold not `SK.prf`, the honest
  position of an attempt is `positionOf` at the exchanged slot.
* **The bad fraction.** `DigestPositionBad m root messages T`: a table good for the randomizer
  exchange, with digest cells not holding `SK.prf`, whose honest digest positions are not
  pairwise distinct or meet `T` of the exchanged state; `fraction_digestPositionBad_le`: at most
  `(L² + L t) · 320 / 2^capacityBits + 2^-448` of the tables with randomizer and capacity slots,
  when `T` has at most `t` elements; `fraction_le_of_digestPositionBad`: the same for any
  event on the tables with randomizer slots that implies it for every capacity slots.
  `DigestPrfHit`, `fraction_digestPrfHit_le`: a table good for the randomizer exchange with a
  digest cell holding `SK.prf`, at most `L / 2^256` of the tables with randomizer slots.

**What is not here.** The sets the positions are compared with, and the fraction of tables at
which a derivation round or an honest round enters at a digest cell (slice S6); the assembly
of the terms into the fraction of tables that are not good for the digest exchange.

**Status.** This file counts tables: no security bound is stated. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst padBlock)

namespace leanSphincs.Quantum

variable [Params]

/-! ## Collisions of a uniform family of positions -/

section coordinates

variable {S D Rate : Type} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
  [AddCommGroup D] [Fintype Rate] [DecidableEq Rate] {π : Equiv.Perm (Rate × D)} {k' : Rate → D}
  {bound : ℕ} (hgood : GoodFibers π k' bound) (cell : S → Rate)
include hgood

/-- **Two cells' positions agree for few key families**: at most a `bound / |D|` fraction. -/
theorem card_filter_collision_le {s s' : S} (hne : s ≠ s') :
    #(univ.filter fun v : S → D ↦
        positionOf π k' (cell s) (v s) = positionOf π k' (cell s') (v s')) * Fintype.card D ≤
      bound * Fintype.card (S → D) := by
  have hpairs := card_collision_le hgood (cell s) (cell s')
    (univ.filter fun pair : D × D ↦
      positionOf π k' (cell s) pair.1 = positionOf π k' (cell s') pair.2)
    (by intro pair; simp only [mem_filter, mem_univ, true_and]; exact id)
  have h := card_pair_le hne
    (univ.filter fun v : S → D ↦
      positionOf π k' (cell s) (v s) = positionOf π k' (cell s') (v s'))
    (univ.filter fun pair : D × D ↦
      positionOf π k' (cell s) pair.1 = positionOf π k' (cell s') pair.2)
    (by intro v; simp only [mem_filter, mem_univ, true_and]; exact id)
  rw [Fintype.card_fun]
  exact kappa_collision_arith _ _ _ _ _ (Fintype.one_lt_card_iff.2 ⟨s, s', hne⟩) h hpairs

/-- **A cell's position lies in a set for few key families**: at most a `|T| · bound / |D|`
fraction. -/
theorem card_filter_mem_le (s : S) (T : Finset D) :
    #(univ.filter fun v : S → D ↦ positionOf π k' (cell s) (v s) ∈ T) * Fintype.card D ≤
      #T * bound * Fintype.card (S → D) := by
  have hmem := card_mem_le hgood (cell s) T
    (univ.filter fun a : D ↦ positionOf π k' (cell s) a ∈ T)
    (by intro a; simp only [mem_filter, mem_univ, true_and]; exact id)
  have h := card_coordinate_le s
    (univ.filter fun v : S → D ↦ positionOf π k' (cell s) (v s) ∈ T)
    (univ.filter fun a : D ↦ positionOf π k' (cell s) a ∈ T)
    (by intro v; simp only [mem_filter, mem_univ, true_and]; exact id)
  rw [Fintype.card_fun]
  exact kappa_mem_arith _ _ _ _ _ _ (Fintype.card_pos_iff.2 ⟨s⟩) h hmem

open scoped Classical in
/-- **The positions of the cells are not pairwise distinct for few key families**: at most a
`|S|² · bound / |D|` fraction. -/
theorem card_filter_not_injective_le :
    #(univ.filter fun v : S → D ↦
        ¬ Function.Injective fun s ↦ positionOf π k' (cell s) (v s)) * Fintype.card D ≤
      Fintype.card S * Fintype.card S * bound * Fintype.card (S → D) := by
  have hunion := card_filter_exists_le (K := S → D) (univ.filter fun p : S × S ↦ p.1 ≠ p.2)
    (fun p v ↦ positionOf π k' (cell p.1) (v p.1) = positionOf π k' (cell p.2) (v p.2))
    (fun v ↦ ¬ Function.Injective fun s ↦ positionOf π k' (cell s) (v s)) fun v hv ↦ by
      simp only [Function.Injective, not_forall] at hv
      obtain ⟨s, s', heq, hne⟩ := hv
      exact ⟨(s, s'), mem_filter.2 ⟨mem_univ _, hne⟩, heq⟩
  have hpairs : #(univ.filter fun p : S × S ↦ p.1 ≠ p.2) ≤ Fintype.card S * Fintype.card S := by
    rw [← Fintype.card_prod]
    exact card_le_univ _
  calc _ ≤ (∑ p ∈ univ.filter fun p : S × S ↦ p.1 ≠ p.2, #(univ.filter fun v : S → D ↦
          positionOf π k' (cell p.1) (v p.1) = positionOf π k' (cell p.2) (v p.2))) *
          Fintype.card D :=
        Nat.mul_le_mul_right _ hunion
    _ = ∑ p ∈ univ.filter fun p : S × S ↦ p.1 ≠ p.2, #(univ.filter fun v : S → D ↦
          positionOf π k' (cell p.1) (v p.1) = positionOf π k' (cell p.2) (v p.2)) *
          Fintype.card D :=
        sum_mul _ _ _
    _ ≤ ∑ _p ∈ univ.filter fun p : S × S ↦ p.1 ≠ p.2, bound * Fintype.card (S → D) :=
        sum_le_sum fun p hp ↦ card_filter_collision_le hgood cell (mem_filter.1 hp).2
    _ = #(univ.filter fun p : S × S ↦ p.1 ≠ p.2) * (bound * Fintype.card (S → D)) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ Fintype.card S * Fintype.card S * (bound * Fintype.card (S → D)) :=
        Nat.mul_le_mul_right _ hpairs
    _ = Fintype.card S * Fintype.card S * bound * Fintype.card (S → D) := by ring

/-- **Some cell's position lies in a set for few key families**: at most a
`|S| · |T| · bound / |D|` fraction. -/
theorem card_filter_exists_mem_le (T : Finset D) :
    #(univ.filter fun v : S → D ↦ ∃ s, positionOf π k' (cell s) (v s) ∈ T) * Fintype.card D ≤
      Fintype.card S * (#T * bound) * Fintype.card (S → D) := by
  have hunion := card_filter_exists_le (K := S → D) univ
    (fun s v ↦ positionOf π k' (cell s) (v s) ∈ T)
    (fun v ↦ ∃ s, positionOf π k' (cell s) (v s) ∈ T) fun v hv ↦ by
      obtain ⟨s, hs⟩ := hv
      exact ⟨s, mem_univ _, hs⟩
  calc _ ≤ (∑ s, #(univ.filter fun v : S → D ↦ positionOf π k' (cell s) (v s) ∈ T)) *
          Fintype.card D :=
        Nat.mul_le_mul_right _ hunion
    _ = ∑ s, #(univ.filter fun v : S → D ↦ positionOf π k' (cell s) (v s) ∈ T) *
          Fintype.card D :=
        sum_mul _ _ _
    _ ≤ ∑ _s : S, #T * bound * Fintype.card (S → D) :=
        sum_le_sum fun s _ ↦ card_filter_mem_le hgood cell s T
    _ = Fintype.card S * (#T * bound) * Fintype.card (S → D) := by
        rw [sum_const, card_univ, smul_eq_mul]
        ring

end coordinates

section pair

variable {A B : Type} [Fintype A] [Fintype B]

/-- A count on a product, as a sum over the first coordinate. -/
theorem card_filter_pair_sum (F : A × B → Prop) [DecidablePred F] (f : A → B → Prop)
    [∀ a b, Decidable (f a b)] (hF : ∀ x, F x ↔ f x.1 x.2) :
    #(univ.filter F) = ∑ a, #(univ.filter fun b ↦ f a b) := by
  rw [filter_congr fun x _ ↦ hF x, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ ↦ (card_filter _ _).symm

end pair

/-- The arithmetic of the two terms of the bad fraction, over plain variables. -/
theorem digestPosition_arith (a b n s c k x : ℕ) (hc : c ≠ 0) (hk : k ≠ 0)
    (ha : a * c ≤ n * (x * s)) (hb : b * k ≤ n * s) :
    ((a + b : ℕ) : ℝ≥0∞) / (n * s : ℕ) ≤ (x : ℕ) / (c : ℕ) + ((1 : ℕ) : ℝ≥0∞) / (k : ℕ) := by
  rw [Nat.cast_add, ENNReal.add_div]
  refine add_le_add ?_ ?_
  · refine natCast_div_le_natCast_div hc ?_
    calc a * c ≤ n * (x * s) := ha
      _ = n * s * x := by ring
  · refine natCast_div_le_natCast_div hk ?_
    rw [Nat.mul_one]
    exact hb

/-- The arithmetic of the `SK.prf` term, over plain variables. -/
theorem digestPrfHit_arith (e q l h k : ℕ) (hh : h ≠ 0) (he : e ≤ q * (l * k)) :
    (e : ℝ≥0∞) / (q * (h * k) : ℕ) ≤ (l : ℕ) / (h : ℕ) := by
  refine natCast_div_le_natCast_div hh ?_
  calc e * h ≤ q * (l * k) * h := Nat.mul_le_mul_right _ he
    _ = q * (h * k) * l := by ring

/-- The arithmetic of lifting a count to a product, over plain variables. -/
theorem lift_arith (b c y p : ℕ) (h : b * y ≤ p) : b * c * y ≤ p * c := by
  calc b * c * y = b * y * c := by ring
    _ ≤ p * c := Nat.mul_le_mul_right _ h

/-- The arithmetic of lifting a count to a triple product, over plain variables. -/
theorem lift_arith₂ (b h r y p : ℕ) (hb : b * y ≤ p) : b * h * r * y ≤ p * h * r := by
  calc b * h * r * y = b * y * (h * r) := by ring
    _ ≤ p * (h * r) := Nat.mul_le_mul_right _ hb
    _ = p * h * r := by ring

/-! ## The capacity slots and the exchange -/

/-- **The capacity slots**: a fresh capacity per signature and attempt, drawn uniformly. -/
abbrev CapacitySlots : Type := AttemptLabel → CapacityBits

/-- The digest cell of a labelled attempt at a state, at a root. -/
def labelCell (d : DigestState) (root : Digest) (messages : Fin signatureLimit → Message)
    (label : AttemptLabel) : RateBits :=
  d.digestCell root (messages label.1) label.2

/-- The position of a labelled attempt is `positionOf` at `capacityKeyIn` of its cell. -/
theorem labelPosition_eq_positionOf (d : DigestState) (root : Digest)
    (messages : Fin signatureLimit → Message) (label : AttemptLabel) :
    labelPosition d root messages label =
      positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (labelCell d root messages label)
        (d.1.1.1.capacityKeyIn (labelCell d root messages label)) :=
  rfl

theorem length_messageDigestInput_lt (parameter : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) :
    (messageDigestInput parameter root message randomness).length < rate := by
  rw [length_messageDigestInput, hashBytes_eq]
  decide

/-- The attempts of a walk from a start are distinct. -/
theorem attemptRandomness_injective (start : Randomness) :
    Function.Injective (attemptRandomness start) := by
  intro i i' h
  have h2 : BitVec.ofNat digestBits i.val = BitVec.ofNat digestBits i'.val := add_left_cancel h
  have hlt : digestAttemptLimit ≤ 2 ^ digestBits := by
    rw [digestAttemptLimit, digestBits_eq]
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h3 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hlt),
    Nat.mod_eq_of_lt (lt_of_lt_of_le i'.isLt hlt)] at h3
  exact Fin.ext h3

/-- **Distinct labels have distinct cells**, for an injective list of messages: the slot parser
reads the randomness and the message off a digest cell. -/
theorem labelCell_injective (d : DigestState) (root : Digest)
    (messages : Fin signatureLimit → Message) (hmessages : Function.Injective messages) :
    Function.Injective (labelCell d root messages) := by
  intro label label' h
  have hslot : ∀ label : AttemptLabel,
      slotOfOneBlock ⟨root, PrfState.parameter d.1⟩ (padBlock padFirst
        (messageDigestInput (PrfState.parameter d.1) root (messages label.1)
          (attemptRandomness (d.walkStart (messages label.1)) label.2))) =
      some (.digest (attemptRandomness (d.walkStart (messages label.1)) label.2)
        (messages label.1)) := fun label ↦ by
    rw [← slotOf_spongeTail_of_lt (Equiv.refl SpongeState) _ _ _
      (length_messageDigestInput_lt _ _ _ _)]
    exact slotOf_messageDigestInput (Equiv.refl SpongeState) ⟨root, PrfState.parameter d.1⟩ _ _
  have h2 := congrArg blockBytes h
  rw [labelCell, labelCell, DigestState.digestCell, DigestState.digestCell,
    blockBytes_blockBits _ (length_padBlock _ _ (length_messageDigestInput_lt _ _ _ _)),
    blockBytes_blockBits _ (length_padBlock _ _ (length_messageDigestInput_lt _ _ _ _))] at h2
  have h3 := (hslot label).symm.trans
    ((congrArg (slotOfOneBlock ⟨root, PrfState.parameter d.1⟩) h2).trans (hslot label'))
  rw [Option.some.injEq, Slot.digest.injEq] at h3
  obtain ⟨hR, hM⟩ := h3
  have hj : label.1 = label'.1 := hmessages hM
  refine Prod.ext hj ?_
  rw [hj] at hR
  exact attemptRandomness_injective _ hR

namespace DigestState

variable (d : DigestState)

/-- A state with another `capacityKeyIn`. -/
def withCapacityKeyIn (capacityKeyIn : RateBits → CapacityBits) : DigestState :=
  (((⟨capacityKeyIn, d.1.1.1.capacityKeyOut, d.1.1.1.rateKey⟩, d.1.1.2), d.1.2), d.2)

theorem labelCell_withCapacityKeyIn (capacityKeyIn : RateBits → CapacityBits) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    labelCell (d.withCapacityKeyIn capacityKeyIn) root messages = labelCell d root messages :=
  rfl

theorem withCapacityKeyIn_withCapacityKeyIn
    (capacityKeyIn capacityKeyIn' : RateBits → CapacityBits) :
    (d.withCapacityKeyIn capacityKeyIn).withCapacityKeyIn capacityKeyIn' =
      d.withCapacityKeyIn capacityKeyIn' :=
  rfl

theorem withCapacityKeyIn_capacityKeyIn : d.withCapacityKeyIn d.1.1.1.capacityKeyIn = d :=
  rfl

theorem capacityKeyIn_withCapacityKeyIn (capacityKeyIn : RateBits → CapacityBits) :
    (d.withCapacityKeyIn capacityKeyIn).1.1.1.capacityKeyIn = capacityKeyIn :=
  rfl

end DigestState

/-- **The capacity exchange at a state, for the messages, at a root**: `capacityKeyIn` at the
cell of each attempt of each message takes the attempt's slot, and the slot takes the entry,
when the cells are distinct; nothing moves otherwise. -/
noncomputable def capacityExchange (d : DigestState) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    (RateBits → CapacityBits) × CapacitySlots ≃ (RateBits → CapacityBits) × CapacitySlots :=
  open scoped Classical in
  if hcell : Function.Injective (labelCell d root messages) then
    exchangeWithin univ (labelCell d root messages) (injective_subtype_of_injective hcell univ)
      fun _ ↦ 0
  else Equiv.refl _

section exchanged

variable (d : DigestState) (root : Digest) (messages : Fin signatureLimit → Message)
  (hcell : Function.Injective (labelCell d root messages))
include hcell

theorem capacityExchange_of_injective :
    capacityExchange d root messages =
      exchangeWithin univ (labelCell d root messages)
        (injective_subtype_of_injective hcell univ) fun _ ↦ 0 := by
  rw [capacityExchange, dite_eq_left hcell]

theorem capacityExchange_fst_of_notMem (pair : (RateBits → CapacityBits) × CapacitySlots)
    {cell : RateBits} (hcapacity : ∀ label, labelCell d root messages label ≠ cell) :
    (capacityExchange d root messages pair).1 cell = pair.1 cell := by
  rw [capacityExchange_of_injective d root messages hcell,
    exchangeWithin_fst_of_notMem _ _ _ _ _ fun label _ ↦ hcapacity label]

theorem capacityExchange_fst_cell (pair : (RateBits → CapacityBits) × CapacitySlots)
    (label : AttemptLabel) :
    (capacityExchange d root messages pair).1 (labelCell d root messages label) =
      pair.2 label := by
  rw [capacityExchange_of_injective d root messages hcell,
    exchangeWithin_fst_position _ _ _ _ _ (mem_univ label)]

/-- The exchanged slot of an attempt holds the entry at its cell. -/
theorem capacityExchange_snd (pair : (RateBits → CapacityBits) × CapacitySlots)
    (label : AttemptLabel) :
    (capacityExchange d root messages pair).2 label =
      pair.1 (labelCell d root messages label) := by
  rw [capacityExchange_of_injective d root messages hcell,
    exchangeWithin_snd_of_mem _ _ _ _ _ (mem_univ label), zero_add]

end exchanged

theorem capacityExchange_withCapacityKeyIn (d : DigestState)
    (capacityKeyIn : RateBits → CapacityBits) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    capacityExchange (d.withCapacityKeyIn capacityKeyIn) root messages =
      capacityExchange d root messages :=
  rfl

/-- **The capacity reparametrization at a root, for the messages**: the exchange at the state's
cells, on its `capacityKeyIn` and the slots. A bijection for every root and every list of
messages. -/
noncomputable def capacityReparam (root : Digest) (messages : Fin signatureLimit → Message) :
    DigestState × CapacitySlots ≃ DigestState × CapacitySlots where
  toFun pair :=
    (pair.1.withCapacityKeyIn
        (capacityExchange pair.1 root messages (pair.1.1.1.1.capacityKeyIn, pair.2)).1,
      (capacityExchange pair.1 root messages (pair.1.1.1.1.capacityKeyIn, pair.2)).2)
  invFun pair :=
    (pair.1.withCapacityKeyIn
        ((capacityExchange pair.1 root messages).symm (pair.1.1.1.1.capacityKeyIn, pair.2)).1,
      ((capacityExchange pair.1 root messages).symm (pair.1.1.1.1.capacityKeyIn, pair.2)).2)
  left_inv pair := by
    obtain ⟨d, slots⟩ := pair
    simp only [capacityExchange_withCapacityKeyIn, DigestState.withCapacityKeyIn_withCapacityKeyIn,
      DigestState.capacityKeyIn_withCapacityKeyIn, Prod.mk.eta, Equiv.symm_apply_apply,
      DigestState.withCapacityKeyIn_capacityKeyIn]
  right_inv pair := by
    obtain ⟨d, slots⟩ := pair
    simp only [capacityExchange_withCapacityKeyIn, DigestState.withCapacityKeyIn_withCapacityKeyIn,
      DigestState.capacityKeyIn_withCapacityKeyIn, Prod.mk.eta, Equiv.apply_symm_apply,
      DigestState.withCapacityKeyIn_capacityKeyIn]

/-- **The randomized reparametrization**: the `SK.prf` stage, then the randomizer exchange for
the messages of `m`, as a bijection of the tables with randomizer slots onto the states. -/
noncomputable def randomizedReparam (m : Finset Message) :
    PrfTable × RandomizerSlots ≃ DigestState :=
  (Equiv.prodCongr prfReparam (Equiv.refl RandomizerSlots)).trans (randomizerReparam m)

theorem randomizedReparam_apply (m : Finset Message) (θ : PrfTable) (rslots : RandomizerSlots) :
    randomizedReparam m (θ, rslots) = randomizedState θ rslots m :=
  rfl

/-- **The composed reparametrization**: the randomized reparametrization, then the capacity
exchange for the messages at the root. -/
noncomputable def capacityComposedReparam (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    (PrfTable × RandomizerSlots) × CapacitySlots ≃ DigestState × CapacitySlots :=
  (Equiv.prodCongr (randomizedReparam m) (Equiv.refl CapacitySlots)).trans
    (capacityReparam root messages)

theorem capacityComposedReparam_apply (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (θ : PrfTable) (rslots : RandomizerSlots)
    (cslots : CapacitySlots) :
    capacityComposedReparam m root messages ((θ, rslots), cslots) =
      capacityReparam root messages (randomizedState θ rslots m, cslots) :=
  rfl

/-! ## The positions of a table at the exchanged slots -/

/-- The position of a labelled attempt at a state with capacity slots: `positionOf` at the
slot. -/
def imagePosition (root : Digest) (messages : Fin signatureLimit → Message)
    (y : DigestState × CapacitySlots) (label : AttemptLabel) : CapacityBits :=
  positionOf y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut (labelCell y.1 root messages label) (y.2 label)

/-- **On a table good for the randomizer exchange whose digest cells hold not `SK.prf`, the
honest position of an attempt is `positionOf` at the exchanged capacity slot.** -/
theorem honestDigestPosition_eq_image {m : Finset Message} {root : Digest}
    {messages : Fin signatureLimit → Message} {θ : PrfTable}
    (hθ : GoodRandomizerTable m root messages θ) (hmessages : Function.Injective messages)
    (hcell : ∀ label, honestDigestCell θ messages label ∉ prfKeyCells (tablePrf θ))
    (rslots : RandomizerSlots) (cslots : CapacitySlots) (label : AttemptLabel) :
    honestDigestPosition θ messages label =
      imagePosition root messages (capacityComposedReparam m root messages ((θ, rslots), cslots))
        label := by
  rw [← randomizedState_position θ rslots m root messages hθ label (hcell label),
    labelPosition_eq_positionOf, imagePosition, capacityComposedReparam_apply]
  change _ = positionOf (randomizedState θ rslots m).1.1.2.1
    (randomizedState θ rslots m).1.1.1.capacityKeyOut
    (labelCell (randomizedState θ rslots m) root messages label)
    ((capacityExchange (randomizedState θ rslots m) root messages
      ((randomizedState θ rslots m).1.1.1.capacityKeyIn, cslots)).2 label)
  rw [capacityExchange_snd _ _ _ (labelCell_injective _ _ _ hmessages)]

/-! ## The bad fraction of the digest positions -/

/-- **The bad event of the digest positions**, for a set `T` of capacities computed from the
exchanged state: a table good for the randomizer exchange whose digest cells hold not `SK.prf`,
at which the honest digest positions of the attempts are not pairwise distinct, or one of them
lies in `T`. -/
def DigestPositionBad (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (T : DigestState → Finset CapacityBits)
    (x : (PrfTable × RandomizerSlots) × CapacitySlots) : Prop :=
  GoodRandomizerTable m root messages x.1.1 ∧
    (∀ label, honestDigestCell x.1.1 messages label ∉ prfKeyCells (tablePrf x.1.1)) ∧
    (¬ Function.Injective (honestDigestPosition x.1.1 messages) ∨
      ∃ label, honestDigestPosition x.1.1 messages label ∈
        T (capacityComposedReparam m root messages x).1)

/-- The bad event at the exchanged state: the positions at the slots are not pairwise
distinct, or one of them lies in `T`. -/
def ImageBad (root : Digest) (messages : Fin signatureLimit → Message)
    (T : DigestState → Finset CapacityBits) (y : DigestState × CapacitySlots) : Prop :=
  ¬ Function.Injective (imagePosition root messages y) ∨
    ∃ label, imagePosition root messages y label ∈ T y.1

theorem imageBad_of_digestPositionBad {m : Finset Message} {root : Digest}
    {messages : Fin signatureLimit → Message} (hmessages : Function.Injective messages)
    {T : DigestState → Finset CapacityBits} {x : (PrfTable × RandomizerSlots) × CapacitySlots}
    (h : DigestPositionBad m root messages T x) :
    ImageBad root messages T (capacityComposedReparam m root messages x) := by
  obtain ⟨⟨θ, rslots⟩, cslots⟩ := x
  obtain ⟨hθ, hcell, h⟩ := h
  have heq : honestDigestPosition θ messages =
      imagePosition root messages (capacityComposedReparam m root messages ((θ, rslots), cslots)) :=
    funext fun label ↦ honestDigestPosition_eq_image hθ hmessages hcell rslots cslots label
  rw [ImageBad, ← heq]
  exact h

/-- The states with capacity slots are a finite type (the instances of this and the next
declaration are given explicitly, as in `Quantum/RandomizerExchange.lean`). -/
instance instFintypeDigestStateCapacity : Fintype (DigestState × CapacitySlots) :=
  instFintypeProd _ _

/-- The tables with randomizer slots and capacity slots are a finite type. -/
instance instFintypeTableCapacity : Fintype ((PrfTable × RandomizerSlots) × CapacitySlots) :=
  instFintypeProd _ _

open scoped Classical in
/-- The states failing the fiber condition, times `2^448`, are at most all states. -/
theorem card_filter_not_goodFibers_digestState_mul_le :
    #(univ.filter fun d : DigestState ↦ ¬ GoodFibers d.1.1.2.1 d.1.1.1.capacityKeyOut 320) *
        2 ^ 448 ≤
      Fintype.card DigestState := by
  rw [card_filter_fst_pair_eq
      (fun d : DigestState ↦ ¬ GoodFibers d.1.1.2.1 d.1.1.1.capacityKeyOut 320)
      (fun s : PrfState ↦ ¬ GoodFibers s.1.2.1 s.1.1.capacityKeyOut 320) fun _ ↦ Iff.rfl,
    card_filter_fst_pair_eq (fun s : PrfState ↦ ¬ GoodFibers s.1.2.1 s.1.1.capacityKeyOut 320)
      (fun p : PrfPublic ↦ ¬ GoodFibers p.2.1 p.1.capacityKeyOut 320) fun _ ↦ Iff.rfl,
    show Fintype.card DigestState = Fintype.card PrfPublic *
      Fintype.card (HashOutput × KappaSlots) * Fintype.card RandomizerSlots by
        rw [Fintype.card_prod, Fintype.card_prod]]
  exact lift_arith₂ _ _ _ _ _ card_filter_not_goodFibers_prfPublic_mul_le

theorem imagePosition_mk (root : Digest) (messages : Fin signatureLimit → Message)
    (d : DigestState) (v : CapacitySlots) (label : AttemptLabel) :
    imagePosition root messages (d, v) label =
      positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (labelCell d root messages label) (v label) :=
  rfl

open scoped Classical in
/-- **At a state satisfying the fiber condition, the bad event holds for few capacity slots.** -/
theorem card_filter_imageBad_at_le (root : Digest) (messages : Fin signatureLimit → Message)
    (T : DigestState → Finset CapacityBits) {t : ℕ} (hT : ∀ d, #(T d) ≤ t) (d : DigestState)
    (hgood : GoodFibers d.1.1.2.1 d.1.1.1.capacityKeyOut 320) :
    #(univ.filter fun v : CapacitySlots ↦ ImageBad root messages T (d, v)) *
        Fintype.card CapacityBits ≤
      (Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
        Fintype.card AttemptLabel * (t * 320)) * Fintype.card CapacitySlots := by
  have hinj := card_filter_not_injective_le hgood (labelCell d root messages)
  have hmem := card_filter_exists_mem_le hgood (labelCell d root messages) (T d)
  have hsplit : #(univ.filter fun v : CapacitySlots ↦ ImageBad root messages T (d, v)) ≤
      #(univ.filter fun v : CapacitySlots ↦ ¬ Function.Injective fun label ↦
        positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (labelCell d root messages label)
          (v label)) +
      #(univ.filter fun v : CapacitySlots ↦ ∃ label,
        positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (labelCell d root messages label)
          (v label) ∈ T d) := by
    calc _ ≤ #(univ.filter fun v : CapacitySlots ↦ (¬ Function.Injective fun label ↦
          positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (labelCell d root messages label)
            (v label)) ∨ ∃ label, positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut
              (labelCell d root messages label) (v label) ∈ T d) :=
          card_filter_le_card_filter_of_imp
            (fun v : CapacitySlots ↦ ImageBad root messages T (d, v)) _ fun v h ↦ h
      _ ≤ _ := by
          rw [filter_or]
          exact card_union_le _ _
  calc #(univ.filter fun v : CapacitySlots ↦ ImageBad root messages T (d, v)) *
        Fintype.card CapacityBits
      ≤ (#(univ.filter fun v : CapacitySlots ↦ ¬ Function.Injective fun label ↦
          positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (labelCell d root messages label)
            (v label)) +
        #(univ.filter fun v : CapacitySlots ↦ ∃ label,
          positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (labelCell d root messages label)
            (v label) ∈ T d)) * Fintype.card CapacityBits :=
        Nat.mul_le_mul_right _ hsplit
    _ = #(univ.filter fun v : CapacitySlots ↦ ¬ Function.Injective fun label ↦
          positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (labelCell d root messages label)
            (v label)) * Fintype.card CapacityBits +
        #(univ.filter fun v : CapacitySlots ↦ ∃ label,
          positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (labelCell d root messages label)
            (v label) ∈ T d) * Fintype.card CapacityBits :=
        Nat.add_mul _ _ _
    _ ≤ Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 *
          Fintype.card CapacitySlots +
        Fintype.card AttemptLabel * (#(T d) * 320) * Fintype.card CapacitySlots :=
        Nat.add_le_add hinj hmem
    _ ≤ Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 *
          Fintype.card CapacitySlots +
        Fintype.card AttemptLabel * (t * 320) * Fintype.card CapacitySlots :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (hT d)))) _
    _ = _ := by ring

open scoped Classical in
/-- **The bad event at the exchanged states**: the states satisfying the fiber condition, with
few slots each, and the states failing it. -/
theorem card_filter_imageBad_le (root : Digest) (messages : Fin signatureLimit → Message)
    (T : DigestState → Finset CapacityBits) :
    #(univ.filter (ImageBad root messages T)) ≤
      #(univ.filter fun y : DigestState × CapacitySlots ↦ ImageBad root messages T y ∧
        GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320) +
      #(univ.filter fun y : DigestState × CapacitySlots ↦
        ¬ GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320) := by
  calc _ ≤ #(univ.filter fun y : DigestState × CapacitySlots ↦ (ImageBad root messages T y ∧
        GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320) ∨
        ¬ GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320) :=
        card_filter_le_card_filter_of_imp _ _ fun y h ↦ by
          by_cases hgood : GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320
          · exact Or.inl ⟨h, hgood⟩
          · exact Or.inr hgood
    _ ≤ _ := by
        rw [filter_or]
        exact card_union_le _ _

open scoped Classical in
/-- The first term: at most `(L² + L t) · 320 / |CapacityBits|` of the states with slots. -/
theorem card_filter_imageBad_good_mul_le (root : Digest) (messages : Fin signatureLimit → Message)
    (T : DigestState → Finset CapacityBits) {t : ℕ} (hT : ∀ d, #(T d) ≤ t) :
    #(univ.filter fun y : DigestState × CapacitySlots ↦ ImageBad root messages T y ∧
        GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320) * Fintype.card CapacityBits ≤
      Fintype.card DigestState *
        ((Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
          Fintype.card AttemptLabel * (t * 320)) * Fintype.card CapacitySlots) := by
  rw [card_filter_pair_sum
    (fun y : DigestState × CapacitySlots ↦ ImageBad root messages T y ∧
      GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320)
    (fun d v ↦ ImageBad root messages T (d, v) ∧ GoodFibers d.1.1.2.1 d.1.1.1.capacityKeyOut 320)
    (fun _ ↦ Iff.rfl), sum_mul]
  calc _ ≤ ∑ _d : DigestState, (Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
        Fintype.card AttemptLabel * (t * 320)) * Fintype.card CapacitySlots := by
        refine sum_le_sum fun d _ ↦ ?_
        by_cases hgood : GoodFibers d.1.1.2.1 d.1.1.1.capacityKeyOut 320
        · refine (Nat.mul_le_mul_right _ (card_filter_le_card_filter_of_imp _
            (fun v : CapacitySlots ↦ ImageBad root messages T (d, v)) fun v h ↦ h.1)).trans ?_
          exact card_filter_imageBad_at_le root messages T hT d hgood
        · rw [card_filter_eq_zero_of_forall _ fun v h ↦ hgood h.2, Nat.zero_mul]
          exact Nat.zero_le _
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

open scoped Classical in
/-- The second term: at most `2^-448` of the states with slots. -/
theorem card_filter_imageBad_bad_mul_le :
    #(univ.filter fun y : DigestState × CapacitySlots ↦
        ¬ GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320) * 2 ^ 448 ≤
      Fintype.card DigestState * Fintype.card CapacitySlots := by
  rw [card_filter_fst_pair_eq
    (fun y : DigestState × CapacitySlots ↦ ¬ GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320)
    (fun d : DigestState ↦ ¬ GoodFibers d.1.1.2.1 d.1.1.1.capacityKeyOut 320) fun _ ↦ Iff.rfl]
  exact lift_arith _ _ _ _ card_filter_not_goodFibers_digestState_mul_le

open scoped Classical in
/-- **The bad fraction of the digest positions**: for an injective list of messages and a set
`T` of at most `t` capacities computed from the exchanged state, the tables with randomizer and
capacity slots at which the honest digest positions of the attempts collide or meet `T` are at
most a `(L² + L t) · 320 / 2^capacityBits + 2^-448` fraction, `L` the number of attempts. -/
theorem fraction_digestPositionBad_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (hmessages : Function.Injective messages)
    (T : DigestState → Finset CapacityBits) {t : ℕ} (hT : ∀ d, #(T d) ≤ t) :
    (#(univ.filter (DigestPositionBad m root messages T)) : ℝ≥0∞) /
        Fintype.card ((PrfTable × RandomizerSlots) × CapacitySlots) ≤
      ((Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
          Fintype.card AttemptLabel * (t * 320) : ℕ) : ℝ≥0∞) / ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
        ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞) := by
  have hle : #(univ.filter (DigestPositionBad m root messages T)) ≤
      #(univ.filter (ImageBad root messages T)) :=
    calc _ ≤ #(univ.filter fun x ↦ ImageBad root messages T
          (capacityComposedReparam m root messages x)) :=
          card_filter_le_card_filter_of_imp _ _ fun x h ↦ imageBad_of_digestPositionBad hmessages h
      _ = _ := card_filter_equiv_eq (capacityComposedReparam m root messages) _ _ fun _ ↦ Iff.rfl
  have hA := card_filter_imageBad_good_mul_le root messages T hT
  have hB := card_filter_imageBad_bad_mul_le
  rw [card_capacityBits] at hA
  rw [show Fintype.card ((PrfTable × RandomizerSlots) × CapacitySlots) =
    Fintype.card DigestState * Fintype.card CapacitySlots by
      rw [Fintype.card_congr (capacityComposedReparam m root messages), Fintype.card_prod]]
  refine (ENNReal.div_le_div_right
    (Nat.cast_le.2 (hle.trans (card_filter_imageBad_le root messages T))) _).trans ?_
  exact digestPosition_arith _ _ _ _ _ _ _ (two_pow_ne_zero _) (two_pow_ne_zero _) hA hB

open scoped Classical in
/-- **An event on the tables with randomizer slots that implies the bad event for every
capacity slots** has the same bound. -/
theorem fraction_le_of_digestPositionBad (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (hmessages : Function.Injective messages)
    (T : DigestState → Finset CapacityBits) {t : ℕ} (hT : ∀ d, #(T d) ≤ t)
    (E : PrfTable × RandomizerSlots → Prop)
    (hE : ∀ z cslots, E z → DigestPositionBad m root messages T (z, cslots)) :
    (#(univ.filter E) : ℝ≥0∞) / Fintype.card (PrfTable × RandomizerSlots) ≤
      ((Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
          Fintype.card AttemptLabel * (t * 320) : ℕ) : ℝ≥0∞) / ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
        ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞) := by
  have h := fraction_digestPositionBad_le m root messages hmessages T hT
  have hcount : #(univ.filter E) * Fintype.card CapacitySlots ≤
      #(univ.filter (DigestPositionBad m root messages T)) := by
    rw [← card_filter_fst_pair_eq
      (fun x : (PrfTable × RandomizerSlots) × CapacitySlots ↦ E x.1) E fun _ ↦ Iff.rfl]
    exact card_filter_le_card_filter_of_imp _ _ fun x hx ↦ hE x.1 x.2 hx
  rw [show Fintype.card ((PrfTable × RandomizerSlots) × CapacitySlots) =
    Fintype.card (PrfTable × RandomizerSlots) * Fintype.card CapacitySlots from
    Fintype.card_prod _ _, Nat.cast_mul] at h
  refine le_trans ?_ h
  rw [← ENNReal.mul_div_mul_right _ _
    (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := CapacitySlots))) (ENNReal.natCast_ne_top _)]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcount) _

/-! ## The digest cells holding `SK.prf` -/

/-- The digest cell of a labelled attempt at a public part with randomizer slots, at a root:
the cell of `labelCell`, which reads no hidden coordinate. -/
def publicCell (q : PrfPublic × RandomizerSlots) (root : Digest)
    (messages : Fin signatureLimit → Message) (label : AttemptLabel) : RateBits :=
  blockBits (padBlock padFirst (messageDigestInput
    ((bitsEquiv publicParameterBits).symm q.1.2.2.2.1.1) root (messages label.1)
    (attemptRandomness
      (truncateHashBE (rateOutput hashOutputBits (by decide) (q.2 (messages label.1)))) label.2)))

theorem labelCell_eq_publicCell (d : DigestState) (root : Digest)
    (messages : Fin signatureLimit → Message) (label : AttemptLabel) :
    labelCell d root messages label = publicCell (d.1.1, d.2) root messages label :=
  rfl

/-- **A digest cell holds the table's `SK.prf`**, in the coordinates of the composed
reparametrization of `Quantum/RandomizerExchange.lean`. -/
def DigestPrfHit (root : Digest) (messages : Fin signatureLimit → Message)
    (c : (PrfPublic × RandomizerSlots) × (HashOutput × KappaSlots)) : Prop :=
  ∃ label, prfOf (publicCell c.1 root messages label) = c.2.1

/-- The coordinates of the composed reparametrization are a finite type. -/
instance instFintypeComposedCoordinates :
    Fintype ((PrfPublic × RandomizerSlots) × (HashOutput × KappaSlots)) :=
  instFintypeProd _ _

/-- On a table good for the randomizer exchange, a digest cell holding `SK.prf` is a hit. -/
theorem digestPrfHit_of {m : Finset Message} {root : Digest}
    {messages : Fin signatureLimit → Message} {θ : PrfTable}
    (hθ : GoodRandomizerTable m root messages θ) (rslots : RandomizerSlots) (label : AttemptLabel)
    (h : honestDigestCell θ messages label ∈ prfKeyCells (tablePrf θ)) :
    DigestPrfHit root messages (composedReparam m (θ, rslots)) := by
  refine ⟨label, ?_⟩
  rw [← randomizedState_digestCell θ rslots m root messages hθ label] at h
  rw [composedReparam_snd, prfReparam_prf]
  exact h

open scoped Classical in
theorem card_filter_digestPrfHit_le (root : Digest) (messages : Fin signatureLimit → Message) :
    #(univ.filter (DigestPrfHit root messages)) ≤
      Fintype.card (PrfPublic × RandomizerSlots) *
        (Fintype.card AttemptLabel * Fintype.card KappaSlots) :=
  card_filter_fst_snd_le (DigestPrfHit root messages)
    (fun q prf ↦ ∃ label, prfOf (publicCell q root messages label) = prf) (fun _ ↦ Iff.rfl)
    fun q ↦ (card_filter_exists_eq_le (univ : Finset AttemptLabel).toList
      (fun label ↦ prfOf (publicCell q root messages label)) _ fun prf h ↦ by
        obtain ⟨label, hl⟩ := h
        exact ⟨label, mem_toList.2 (mem_univ _), hl⟩).trans (by rw [length_toList, card_univ])

open scoped Classical in
/-- **The tables good for the randomizer exchange with a digest cell holding `SK.prf`** are at
most a `L / 2^256` fraction of the tables with randomizer slots. -/
theorem fraction_digestPrfHit_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    (#(univ.filter fun z : PrfTable × RandomizerSlots ↦ GoodRandomizerTable m root messages z.1 ∧
        ∃ label, honestDigestCell z.1 messages label ∈ prfKeyCells (tablePrf z.1)) : ℝ≥0∞) /
        Fintype.card (PrfTable × RandomizerSlots) ≤
      ((Fintype.card AttemptLabel : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
  have hle : #(univ.filter fun z : PrfTable × RandomizerSlots ↦
      GoodRandomizerTable m root messages z.1 ∧
        ∃ label, honestDigestCell z.1 messages label ∈ prfKeyCells (tablePrf z.1)) ≤
      #(univ.filter (DigestPrfHit root messages)) :=
    calc _ ≤ #(univ.filter fun z : PrfTable × RandomizerSlots ↦
          DigestPrfHit root messages (composedReparam m z)) :=
          card_filter_le_card_filter_of_imp _ _ fun z h ↦ by
            obtain ⟨θ, rslots⟩ := z
            obtain ⟨hθ, label, hl⟩ := h
            exact digestPrfHit_of hθ rslots label hl
      _ = _ := card_filter_equiv_eq (composedReparam m) _ _ fun _ ↦ Iff.rfl
  rw [show Fintype.card (PrfTable × RandomizerSlots) =
    Fintype.card (PrfPublic × RandomizerSlots) * (Fintype.card HashOutput * Fintype.card KappaSlots)
    by rw [Fintype.card_congr (composedReparam m), Fintype.card_prod,
      Fintype.card_prod HashOutput KappaSlots], card_hashOutput]
  refine (ENNReal.div_le_div_right
    (Nat.cast_le.2 (hle.trans (card_filter_digestPrfHit_le root messages))) _).trans ?_
  exact digestPrfHit_arith _ _ _ _ _ (two_pow_ne_zero _) le_rfl

end leanSphincs.Quantum

end
