module

public import Quantum.DigestLazyEvents

@[expose] public section

/-!
# The fraction of tables with a digest position hit

Slice S6 of `quantum-security/qrpm-design.md` (§3.4, §3.8), part 3: the count of the digest
position hits of `Quantum/DigestLazyEvents.lean`, in the coordinates of the capacity exchange of
`Quantum/CapacityExchange.lean`. The honest digest positions are `positionOf` at the exchanged
capacity slots, a uniform family, and the set they must avoid is a function of the rest of the
exchanged coordinates: the capacities of the rounds of the digest-lazy run at the exchanged
public part, with the exchanged randomizer and digest slots, and the randomizer positions of the
signed messages (read off the hidden κ-slots, which the exchanges keep). On a table good for the
randomizer exchange, with the digest cells holding not `SK.prf` and the digest positions no
hidden position, a digest position hit falls into one of three cases: the digest positions are
not pairwise distinct; one of them is a randomizer position; or the table is good for the digest
exchange, and the replay of `Quantum/DigestLazyEvents.lean` puts the hit's capacity among the
public rounds. Each case is the bad event of the capacity count, so the tables with a hit are at
most a `(L² + L (roundBound + |m|)) · 320 / 2^512 + 2^-448` fraction, `L` the number of attempts,
unless some honest round enters a digest-shaped cell (counted elsewhere).

The digest slots are carried along as a further coordinate of the capacity exchange, since the
digest-lazy run reads them (`capacityReparamWith`, `ImageBadWith`,
`fraction_digestPositionBadWith_le`, `fraction_le_of_digestPositionBadWith`).

* **The capacity exchange with the digest slots.** `capacityReparamWith root messages`,
  `digestCapacityReparam m root messages` (the `SK.prf` stage, the randomizer exchange, the
  digest exchange, then the capacity exchange), `honestDigestPosition_eq_imageWith`.
* **The count with a set depending on the digest slots.** `ImageBadWith`,
  `DigestPositionBadWith`, `fraction_digestPositionBadWith_le`,
  `fraction_le_of_digestPositionBadWith`.
* **The avoided set.** `randomizerPositionAt` (the randomizer position of a message at a state,
  `randomizerPositionAt_image`), `avoidedSet F root messages` (the capacities of the public
  rounds and the randomizer positions of `m`), `card_avoidedSet_le`.
* **The agreement at the exchanged public part.** `agreesOffDigest_image`: the exchanged
  public part agrees with the table off the digest cells and positions, on a table good for
  the digest exchange.
* **The hit fraction.** `DigestHit F m root messages`, `fraction_digestHit_le`.

**What is not here.** The digest positions at hidden positions (counted over the seed), the
digest entries, and the assembly into the fraction of tables not good for the digest exchange.

**Status.** This file counts tables: no security bound is stated. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst padBlock)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The capacity exchange with the digest slots -/

/-- **The capacity exchange carrying the digest slots along**: the capacity reparametrization on
the state and the capacity slots, the digest slots unchanged. -/
noncomputable def capacityReparamWith (root : Digest) (messages : Fin signatureLimit → Message) :
    (DigestState × DigestSlots) × CapacitySlots ≃ (DigestState × DigestSlots) × CapacitySlots where
  toFun x := (((capacityReparam root messages (x.1.1, x.2)).1, x.1.2),
    (capacityReparam root messages (x.1.1, x.2)).2)
  invFun y := ((((capacityReparam root messages).symm (y.1.1, y.2)).1, y.1.2),
    ((capacityReparam root messages).symm (y.1.1, y.2)).2)
  left_inv x := by
    obtain ⟨⟨d, δ⟩, c⟩ := x
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv y := by
    obtain ⟨⟨d, δ⟩, c⟩ := y
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem capacityReparamWith_apply (root : Digest) (messages : Fin signatureLimit → Message)
    (d : DigestState) (δ : DigestSlots) (c : CapacitySlots) :
    capacityReparamWith root messages ((d, δ), c) =
      (((capacityReparam root messages (d, c)).1, δ), (capacityReparam root messages (d, c)).2) :=
  rfl

/-- **The composed reparametrization with the capacity slots**: the `SK.prf` stage, the
randomizer exchange for the messages of `m`, the digest exchange and the capacity exchange for
the messages at the root. -/
noncomputable def digestCapacityReparam (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    ((PrfTable × RandomizerSlots) × DigestSlots) × CapacitySlots ≃
      (DigestState × DigestSlots) × CapacitySlots :=
  (Equiv.prodCongr (digestComposedReparam m root messages) (Equiv.refl CapacitySlots)).trans
    (capacityReparamWith root messages)

theorem digestCapacityReparam_apply (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (θ : PrfTable) (rslots : RandomizerSlots)
    (dslots : DigestSlots) (cslots : CapacitySlots) :
    digestCapacityReparam m root messages (((θ, rslots), dslots), cslots) =
      (((capacityReparam root messages
          (exchangedDigestState θ rslots m dslots root messages, cslots)).1,
        exchangedDigestSlots θ rslots m dslots root messages),
        (capacityReparam root messages
          (exchangedDigestState θ rslots m dslots root messages, cslots)).2) :=
  rfl

/-- The hidden coordinates of the exchanged digest state are the `SK.prf` stage's. -/
theorem exchangedDigestState_hidden (θ : PrfTable) (rslots : RandomizerSlots)
    (m : Finset Message) (dslots : DigestSlots) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    (exchangedDigestState θ rslots m dslots root messages).1.2 = (prfReparam θ).2 :=
  rfl

/-- The randomizer slots of the exchanged digest state are the exchanged slots. -/
theorem exchangedDigestState_snd (θ : PrfTable) (rslots : RandomizerSlots) (m : Finset Message)
    (dslots : DigestSlots) (root : Digest) (messages : Fin signatureLimit → Message) :
    (exchangedDigestState θ rslots m dslots root messages).2 = exchangedSlots θ rslots m :=
  rfl

/-- **On a table good for the randomizer exchange whose digest cells hold not `SK.prf`, the
honest position of an attempt is `positionOf` at the exchanged capacity slot** of the composed
reparametrization. -/
theorem honestDigestPosition_eq_imageWith {m : Finset Message} {root : Digest}
    {messages : Fin signatureLimit → Message} {θ : PrfTable}
    (hθ : GoodRandomizerTable m root messages θ) (hmessages : Function.Injective messages)
    (hcell : ∀ label, honestDigestCell θ messages label ∉ prfKeyCells (tablePrf θ))
    (rslots : RandomizerSlots) (dslots : DigestSlots) (cslots : CapacitySlots)
    (label : AttemptLabel) :
    honestDigestPosition θ messages label =
      imagePosition root messages
        ((digestCapacityReparam m root messages (((θ, rslots), dslots), cslots)).1.1,
          (digestCapacityReparam m root messages (((θ, rslots), dslots), cslots)).2) label := by
  rw [← randomizedState_position θ rslots m root messages hθ label (hcell label),
    labelPosition_eq_positionOf, imagePosition, digestCapacityReparam_apply]
  change _ = positionOf (randomizedState θ rslots m).1.1.2.1
    (randomizedState θ rslots m).1.1.1.capacityKeyOut
    (labelCell (randomizedState θ rslots m) root messages label)
    ((capacityExchange (exchangedDigestState θ rslots m dslots root messages) root messages
      ((randomizedState θ rslots m).1.1.1.capacityKeyIn, cslots)).2 label)
  rw [capacityExchange_snd _ _ _ (labelCell_injective _ _ _ hmessages)]
  rfl

/-! ## The count with a set depending on the digest slots -/

/-- The bad event at the exchanged state with digest slots, for a set `T` of capacities computed
from the state and the digest slots. -/
def ImageBadWith (root : Digest) (messages : Fin signatureLimit → Message)
    (T : DigestState × DigestSlots → Finset CapacityBits)
    (y : (DigestState × DigestSlots) × CapacitySlots) : Prop :=
  ImageBad root messages (fun d ↦ T (d, y.1.2)) (y.1.1, y.2)

/-- **The bad event of the digest positions** with a set computed from the exchanged state and
the exchanged digest slots. -/
def DigestPositionBadWith (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (T : DigestState × DigestSlots → Finset CapacityBits)
    (x : ((PrfTable × RandomizerSlots) × DigestSlots) × CapacitySlots) : Prop :=
  GoodRandomizerTable m root messages x.1.1.1 ∧
    (∀ label, honestDigestCell x.1.1.1 messages label ∉ prfKeyCells (tablePrf x.1.1.1)) ∧
    (¬ Function.Injective (honestDigestPosition x.1.1.1 messages) ∨
      ∃ label, honestDigestPosition x.1.1.1 messages label ∈
        T (digestCapacityReparam m root messages x).1)

theorem imageBadWith_of_digestPositionBadWith {m : Finset Message} {root : Digest}
    {messages : Fin signatureLimit → Message} (hmessages : Function.Injective messages)
    {T : DigestState × DigestSlots → Finset CapacityBits}
    {x : ((PrfTable × RandomizerSlots) × DigestSlots) × CapacitySlots}
    (h : DigestPositionBadWith m root messages T x) :
    ImageBadWith root messages T (digestCapacityReparam m root messages x) := by
  obtain ⟨⟨⟨θ, rslots⟩, dslots⟩, cslots⟩ := x
  obtain ⟨hθ, hcell, h⟩ := h
  have heq : honestDigestPosition θ messages = imagePosition root messages
      ((digestCapacityReparam m root messages (((θ, rslots), dslots), cslots)).1.1,
        (digestCapacityReparam m root messages (((θ, rslots), dslots), cslots)).2) :=
    funext fun label ↦ honestDigestPosition_eq_imageWith hθ hmessages hcell rslots dslots cslots
      label
  rw [ImageBadWith, ImageBad, ← heq]
  exact h

/-- The states with digest slots and capacity slots are a finite type (the instances of this and
the next two declarations are given explicitly). -/
instance instFintypeDigestStateSlotsCapacity :
    Fintype ((DigestState × DigestSlots) × CapacitySlots) :=
  instFintypeProd _ _

instance instFintypeDigestStateSlots' : Fintype (DigestState × DigestSlots) :=
  instFintypeProd _ _

instance instFintypeTableSlotsCapacity :
    Fintype (((PrfTable × RandomizerSlots) × DigestSlots) × CapacitySlots) :=
  instFintypeProd _ _

open scoped Classical in
/-- The states with digest slots failing the fiber condition, times `2^448`, are at most all. -/
theorem card_filter_not_goodFibers_withSlots_mul_le :
    #(univ.filter fun y : DigestState × DigestSlots ↦
        ¬ GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320) * 2 ^ 448 ≤
      Fintype.card (DigestState × DigestSlots) := by
  rw [card_filter_fst_pair_eq
    (fun y : DigestState × DigestSlots ↦ ¬ GoodFibers y.1.1.1.2.1 y.1.1.1.1.capacityKeyOut 320)
    (fun d : DigestState ↦ ¬ GoodFibers d.1.1.2.1 d.1.1.1.capacityKeyOut 320) fun _ ↦ Iff.rfl,
    Fintype.card_prod]
  exact lift_arith _ _ _ _ card_filter_not_goodFibers_digestState_mul_le

open scoped Classical in
theorem card_filter_imageBadWith_le (root : Digest) (messages : Fin signatureLimit → Message)
    (T : DigestState × DigestSlots → Finset CapacityBits) :
    #(univ.filter (ImageBadWith root messages T)) ≤
      #(univ.filter fun y : (DigestState × DigestSlots) × CapacitySlots ↦
        ImageBadWith root messages T y ∧
          GoodFibers y.1.1.1.1.2.1 y.1.1.1.1.1.capacityKeyOut 320) +
      #(univ.filter fun y : (DigestState × DigestSlots) × CapacitySlots ↦
        ¬ GoodFibers y.1.1.1.1.2.1 y.1.1.1.1.1.capacityKeyOut 320) := by
  calc _ ≤ #(univ.filter fun y : (DigestState × DigestSlots) × CapacitySlots ↦
        (ImageBadWith root messages T y ∧
          GoodFibers y.1.1.1.1.2.1 y.1.1.1.1.1.capacityKeyOut 320) ∨
        ¬ GoodFibers y.1.1.1.1.2.1 y.1.1.1.1.1.capacityKeyOut 320) :=
        card_filter_le_card_filter_of_imp _ _ fun y h ↦ by
          by_cases hgood : GoodFibers y.1.1.1.1.2.1 y.1.1.1.1.1.capacityKeyOut 320
          · exact Or.inl ⟨h, hgood⟩
          · exact Or.inr hgood
    _ ≤ _ := by
        rw [filter_or]
        exact card_union_le _ _

open scoped Classical in
theorem card_filter_imageBadWith_good_mul_le (root : Digest)
    (messages : Fin signatureLimit → Message)
    (T : DigestState × DigestSlots → Finset CapacityBits) {t : ℕ} (hT : ∀ y, #(T y) ≤ t) :
    #(univ.filter fun y : (DigestState × DigestSlots) × CapacitySlots ↦
        ImageBadWith root messages T y ∧
          GoodFibers y.1.1.1.1.2.1 y.1.1.1.1.1.capacityKeyOut 320) * Fintype.card CapacityBits ≤
      Fintype.card (DigestState × DigestSlots) *
        ((Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
          Fintype.card AttemptLabel * (t * 320)) * Fintype.card CapacitySlots) := by
  rw [card_filter_pair_sum
    (fun y : (DigestState × DigestSlots) × CapacitySlots ↦ ImageBadWith root messages T y ∧
      GoodFibers y.1.1.1.1.2.1 y.1.1.1.1.1.capacityKeyOut 320)
    (fun z v ↦ ImageBad root messages (fun d ↦ T (d, z.2)) (z.1, v) ∧
      GoodFibers z.1.1.1.2.1 z.1.1.1.1.capacityKeyOut 320)
    (fun _ ↦ Iff.rfl), sum_mul]
  calc _ ≤ ∑ _z : DigestState × DigestSlots,
        (Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
          Fintype.card AttemptLabel * (t * 320)) * Fintype.card CapacitySlots := by
        refine sum_le_sum fun z _ ↦ ?_
        by_cases hgood : GoodFibers z.1.1.1.2.1 z.1.1.1.1.capacityKeyOut 320
        · refine (Nat.mul_le_mul_right _ (card_filter_le_card_filter_of_imp _
            (fun v : CapacitySlots ↦ ImageBad root messages (fun d ↦ T (d, z.2)) (z.1, v))
            fun v h ↦ h.1)).trans ?_
          exact card_filter_imageBad_at_le root messages (fun d ↦ T (d, z.2))
            (fun d ↦ hT (d, z.2)) z.1 hgood
        · rw [card_filter_eq_zero_of_forall _ fun v h ↦ hgood h.2, Nat.zero_mul]
          exact Nat.zero_le _
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

open scoped Classical in
theorem card_filter_imageBadWith_bad_mul_le :
    #(univ.filter fun y : (DigestState × DigestSlots) × CapacitySlots ↦
        ¬ GoodFibers y.1.1.1.1.2.1 y.1.1.1.1.1.capacityKeyOut 320) * 2 ^ 448 ≤
      Fintype.card (DigestState × DigestSlots) * Fintype.card CapacitySlots := by
  rw [card_filter_fst_pair_eq
    (fun y : (DigestState × DigestSlots) × CapacitySlots ↦
      ¬ GoodFibers y.1.1.1.1.2.1 y.1.1.1.1.1.capacityKeyOut 320)
    (fun z : DigestState × DigestSlots ↦ ¬ GoodFibers z.1.1.1.2.1 z.1.1.1.1.capacityKeyOut 320)
    fun _ ↦ Iff.rfl]
  exact lift_arith _ _ _ _ card_filter_not_goodFibers_withSlots_mul_le

open scoped Classical in
/-- **The bad fraction of the digest positions, with a set computed from the exchanged state and
digest slots**: at most `(L² + L t) · 320 / 2^capacityBits + 2^-448` of the tables with
randomizer, digest and capacity slots. -/
theorem fraction_digestPositionBadWith_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (hmessages : Function.Injective messages)
    (T : DigestState × DigestSlots → Finset CapacityBits) {t : ℕ} (hT : ∀ y, #(T y) ≤ t) :
    (#(univ.filter (DigestPositionBadWith m root messages T)) : ℝ≥0∞) /
        Fintype.card (((PrfTable × RandomizerSlots) × DigestSlots) × CapacitySlots) ≤
      ((Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
          Fintype.card AttemptLabel * (t * 320) : ℕ) : ℝ≥0∞) / ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
        ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞) := by
  have hle : #(univ.filter (DigestPositionBadWith m root messages T)) ≤
      #(univ.filter (ImageBadWith root messages T)) :=
    calc _ ≤ #(univ.filter fun x ↦ ImageBadWith root messages T
          (digestCapacityReparam m root messages x)) :=
          card_filter_le_card_filter_of_imp _ _ fun x h ↦
            imageBadWith_of_digestPositionBadWith hmessages h
      _ = _ := card_filter_equiv_eq (digestCapacityReparam m root messages) _ _ fun _ ↦ Iff.rfl
  have hA := card_filter_imageBadWith_good_mul_le root messages T hT
  have hB := card_filter_imageBadWith_bad_mul_le
  rw [card_capacityBits] at hA
  rw [show Fintype.card (((PrfTable × RandomizerSlots) × DigestSlots) × CapacitySlots) =
    Fintype.card (DigestState × DigestSlots) * Fintype.card CapacitySlots by
      rw [Fintype.card_congr (digestCapacityReparam m root messages), Fintype.card_prod]]
  refine (ENNReal.div_le_div_right
    (Nat.cast_le.2 (hle.trans (card_filter_imageBadWith_le root messages T))) _).trans ?_
  exact digestPosition_arith _ _ _ _ _ _ _ (two_pow_ne_zero _) (two_pow_ne_zero _) hA hB

open scoped Classical in
/-- **An event on the tables with randomizer and digest slots that implies the bad event for every
capacity slots** has the same bound. -/
theorem fraction_le_of_digestPositionBadWith (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (hmessages : Function.Injective messages)
    (T : DigestState × DigestSlots → Finset CapacityBits) {t : ℕ} (hT : ∀ y, #(T y) ≤ t)
    (E : (PrfTable × RandomizerSlots) × DigestSlots → Prop)
    (hE : ∀ z cslots, E z → DigestPositionBadWith m root messages T (z, cslots)) :
    (#(univ.filter E) : ℝ≥0∞) / Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤
      ((Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
          Fintype.card AttemptLabel * (t * 320) : ℕ) : ℝ≥0∞) / ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
        ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞) := by
  have h := fraction_digestPositionBadWith_le m root messages hmessages T hT
  have hcount : #(univ.filter E) * Fintype.card CapacitySlots ≤
      #(univ.filter (DigestPositionBadWith m root messages T)) := by
    rw [← card_filter_fst_pair_eq
      (fun x : ((PrfTable × RandomizerSlots) × DigestSlots) × CapacitySlots ↦ E x.1) E
      fun _ ↦ Iff.rfl]
    exact card_filter_le_card_filter_of_imp _ _ fun x hx ↦ hE x.1 x.2 hx
  rw [show Fintype.card (((PrfTable × RandomizerSlots) × DigestSlots) × CapacitySlots) =
    Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) * Fintype.card CapacitySlots from
    Fintype.card_prod _ _, Nat.cast_mul] at h
  refine le_trans ?_ h
  rw [← ENNReal.mul_div_mul_right _ _
    (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := CapacitySlots))) (ENNReal.natCast_ne_top _)]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcount) _

/-! ## The avoided set -/

/-- **The randomizer position of a message at a state**: `positionOf` at the hidden entry of the
message's suffix, as `randomizerPosition_eq_positionOf`. -/
noncomputable def randomizerPositionAt (d : DigestState) (message : Message) : CapacityBits :=
  positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (prfCell d.1.2.1 (suffixOf d.1.1 d.1.2.1 message))
    (d.1.2.2 (suffixOf d.1.1 d.1.2.1 message))

/-- The suffix of a message's randomizer cell depends on the public part through the parameter
alone. -/
theorem suffixOf_eq_of_parameter {p p' : PrfPublic}
    (h : publicParameter (toPublicTable p 0) = publicParameter (toPublicTable p' 0))
    (prf : HashOutput) (message : Message) : suffixOf p prf message = suffixOf p' prf message := by
  rw [suffixOf, suffixOf, h]

/-- **At the exchanged state of a table, the randomizer position of a message is the table's.** -/
theorem randomizerPositionAt_image (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (θ : PrfTable) (rslots : RandomizerSlots)
    (dslots : DigestSlots) (cslots : CapacitySlots) (message : Message) :
    randomizerPositionAt
        (digestCapacityReparam m root messages (((θ, rslots), dslots), cslots)).1.1 message =
      randomizerPosition θ message := by
  rw [randomizerPositionAt, digestCapacityReparam_apply, randomizerPosition_eq_positionOf,
    randomizerSuffix_eq]
  change positionOf (randomizedState θ rslots m).1.1.2.1
    (randomizedState θ rslots m).1.1.1.capacityKeyOut
    (prfCell (prfReparam θ).2.1 (suffixOf (randomizedState θ rslots m).1.1 (prfReparam θ).2.1
      message))
    ((prfReparam θ).2.2 (suffixOf (randomizedState θ rslots m).1.1 (prfReparam θ).2.1 message)) =
    positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut (prfCell (tablePrf θ) (suffixOf (prfReparam θ).1
      (tablePrf θ) message)) ((prfReparam θ).2.2 (suffixOf (prfReparam θ).1 (tablePrf θ) message))
  rw [prfReparam_prf, suffixOf_eq_of_parameter (p := (randomizedState θ rslots m).1.1)
    (p' := (prfReparam θ).1) (by
      change publicParameter (toPublicTable (exchangedState θ rslots m).1 0) = _
      rw [publicParameter_exchangedState, publicParameter_prfReparam])]
  change positionOf (prfReparam θ).1.2.1 (prfReparam θ).1.1.capacityKeyOut _ _ = _
  rw [prfReparam_inner, prfReparam_capacityKeyOut]

variable (F : LazyFamily)

/-- **The avoided set** at an exchanged state with digest slots: the capacities of the rounds of
the digest-lazy run at the state's public part, with its randomizer slots and the digest slots,
and the randomizer positions of the messages of `m`. -/
noncomputable def avoidedSet (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (y : DigestState × DigestSlots) :
    Finset CapacityBits :=
  ((digestPublicRounds F y.1.1.1 y.1.2 y.2 root messages).map fun x ↦
    roundCapacity y.1.1.1.1 y.1.1.1.2.1 x).toFinset ∪ m.image (randomizerPositionAt y.1)

theorem card_avoidedSet_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (y : DigestState × DigestSlots) :
    #(avoidedSet F m root messages y) ≤ F.roundBound + #m := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  exact length_digestPublicRounds_le F _ _ _ _ _

/-! ## The agreement at the exchanged public part -/

/-- **The exchanged public part**, with the capacity exchange, of a table with randomizer,
digest and capacity slots. -/
noncomputable def imagePublic (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (θ : PrfTable) (rslots : RandomizerSlots)
    (dslots : DigestSlots) (cslots : CapacitySlots) : PrfPublic :=
  (digestCapacityReparam m root messages (((θ, rslots), dslots), cslots)).1.1.1.1

section agree

variable {m : Finset Message} {root : Digest} {messages : Fin signatureLimit → Message}
  {θ : PrfTable} (hθ : GoodDigestTable m root messages θ)
  (hmessages : Function.Injective messages) (rslots : RandomizerSlots) (dslots : DigestSlots)
  (cslots : CapacitySlots)
include hθ hmessages

/-- **The exchanged public part agrees with the table off the digest cells and positions.** -/
theorem agreesOffDigest_image :
    AgreesOffDigest θ m messages (imagePublic m root messages θ rslots dslots cslots) where
  parameter := by
    rw [publicParameter_toPublicTable, ← PrfState.parameter_prfReparam]
    rfl
  seed := prfReparam_seed θ
  inner := exchangedState_inner θ rslots m
  otherSlots := exchangedState_otherSlots θ rslots m
  capacityKeyOut := by
    change (prfReparam θ).1.1.capacityKeyOut = _
    exact prfReparam_capacityKeyOut θ
  capacityKeyIn := fun cell hprf hshape ↦ by
    rw [imagePublic, digestCapacityReparam_apply]
    change (capacityExchange (exchangedDigestState θ rslots m dslots root messages) root messages
      ((prfReparam θ).1.1.capacityKeyIn, cslots)).1 cell = _
    rw [capacityExchange_fst_of_notMem _ _ _ (labelCell_injective _ _ _ hmessages) _
      fun label h ↦ hshape (by rw [← h]; exact digestShaped_labelCell _ _ _ _)]
    exact prfReparam_capacityKeyIn_of_notMem _ hprf
  rateKey := fun capacity hhidden hrandomizer hdigest ↦ by
    change (exchangedDigestState θ rslots m dslots root messages).1.1.1.rateKey capacity = _
    rw [exchangedDigestState_rateKey_of_notMem θ rslots m dslots root messages hθ hdigest,
      exchangedState_rateKey_of_notMem θ rslots m hθ.randomizer_injective hrandomizer,
      prfReparam_rateKey, seedStage_rateKey_of_notMem hθ.seedStage hhidden]

end agree

/-! ## The hit fraction -/

/-- **A digest position hit at a table good enough for the count**: good for the randomizer
exchange, its digest cells holding not `SK.prf`, its digest positions no hidden position, bad
neither for the family nor for the `SK.prf` stage, with no digest entry, and with a digest
position hit of the family's computation. -/
def DigestHit (m : Finset Message) (root : Digest) (messages : Fin signatureLimit → Message)
    (z : (PrfTable × RandomizerSlots) × DigestSlots) : Prop :=
  GoodRandomizerTable m root messages z.1.1 ∧
    (∀ label, honestDigestCell z.1.1 messages label ∉ prfKeyCells (tablePrf z.1.1)) ∧
    (∀ label, NotHidden z.1.1.1 (honestDigestPosition z.1.1 messages label)) ∧
    ¬ BadTable F.full z.1.1.1 ∧ ¬ PrfBad F z.1.1 m ∧
    ¬ DigestEntry z.1.1 (F.rest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0) ∧
    DigestPositionHit z.1.1 messages (F.rest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0)

/-- **A digest position hit is the bad event of the capacity count** at the avoided set, for
every capacity slots. -/
theorem digestPositionBadWith_of_digestHit {m : Finset Message} {root : Digest}
    {messages : Fin signatureLimit → Message} (hmessages : Function.Injective messages)
    {z : (PrfTable × RandomizerSlots) × DigestSlots} (hz : DigestHit F m root messages z)
    (cslots : CapacitySlots) :
    DigestPositionBadWith m root messages (avoidedSet F m root messages) (z, cslots) := by
  obtain ⟨⟨θ, rslots⟩, dslots⟩ := z
  obtain ⟨hθ, hcell, hhidden, hbad, hprf, hentry, hhit⟩ := hz
  refine ⟨hθ, hcell, ?_⟩
  by_cases hinj : Function.Injective (honestDigestPosition θ messages)
  · refine Or.inr ?_
    by_cases hrandomizer : ∃ label, ∃ message ∈ m,
        randomizerPosition θ message = honestDigestPosition θ messages label
    · obtain ⟨label, message, hmessage, heq⟩ := hrandomizer
      refine ⟨label, mem_union_right _ (mem_image.2 ⟨message, hmessage, ?_⟩)⟩
      rw [randomizerPositionAt_image, heq]
    · have hθ' : GoodDigestTable m root messages θ :=
        { hθ with
          digest_injective := hinj
          digest_notHidden := hhidden
          digest_ne_randomizer := fun label message hmessage heq ↦
            hrandomizer ⟨label, message, hmessage, heq⟩
          digest_notMem_prfKeyCells := hcell }
      have hagree := agreesOffDigest_image hθ' hmessages rslots dslots cslots
      have hrand : ∀ message ∈ m, rateOutput hashOutputBits hashOutputBits_le_rateBits
          ((digestCapacityReparam m root messages (((θ, rslots), dslots), cslots)).1.1.2 message) =
          (decomposedTable θ.1.1).walkOutput message := fun message hmessage ↦
        rateOutput_exchangedSlots_of_mem θ rslots m hθ.randomizer_injective hθ.seedStage hmessage
          (hθ.randomizer_notHidden message hmessage)
      have hdig : ∀ label, rateOutput hashOutputBits hashOutputBits_le_rateBits
          ((digestCapacityReparam m root messages (((θ, rslots), dslots), cslots)).1.2 label) =
          (decomposedTable θ.1.1).digestOutput (messages label.1)
            (attemptRandomness ((decomposedTable θ.1.1).walkStart (messages label.1)) label.2) :=
        fun label ↦ rateOutput_exchangedDigestSlots θ rslots m dslots root messages hθ' label
      rcases exists_digestPublicRound_of_hit F hbad hprf hagree hmessages hrand hθ.mem hθ.root_eq
          hdig hentry hhit with ⟨x, hx, label, hlabel⟩ | ⟨message, hmessage, label, heq⟩
      · refine ⟨label, mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, ?_⟩))⟩
        rw [← hlabel]
        rfl
      · exact absurd ⟨label, message, hmessage, heq⟩ hrandomizer
  · exact Or.inl hinj

open scoped Classical in
/-- **The tables with a digest position hit** are at most a
`(L² + L (roundBound + |m|)) · 320 / 2^capacityBits + 2^-448` fraction of the tables with
randomizer and digest slots. -/
theorem fraction_digestHit_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (hmessages : Function.Injective messages) :
    (#(univ.filter (DigestHit F m root messages)) : ℝ≥0∞) /
        Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤
      ((Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
          Fintype.card AttemptLabel * ((F.roundBound + #m) * 320) : ℕ) : ℝ≥0∞) /
          ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
        ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞) :=
  fraction_le_of_digestPositionBadWith m root messages hmessages (avoidedSet F m root messages)
    (card_avoidedSet_le F m root messages) (DigestHit F m root messages)
    fun _ cslots hz ↦ digestPositionBadWith_of_digestHit F hmessages hz cslots

end leanSphincs.Quantum

end
