module

public import Quantum.DigestHiddenFraction

@[expose] public section

/-!
# The fraction of tables that are not good for the lazy challenger with digest slots

Slice S6 of `quantum-security/qrpm-design.md` (§3.4, §3.8), part 5: the assembly of the counts
of the earlier parts. On a table good for the randomizer exchange and bad neither for the
honest calls nor for the `SK.prf` stage (the good set of slice S3, at the signed messages), the
lazy challenger with digest slots computes the honest signatures when the table is good for the
digest exchange and every query of the honest calls is lazily good with digest slots
(`Quantum/LazyDigests.lean`). The tables where this fails fall into four events: a digest cell
holds `SK.prf` (`DigestPrf`, at most `L / 2^256`); a digest position is a hidden position
(`DigestHidden`, `Quantum/DigestHiddenFraction.lean`); some honest round enters a digest-shaped
cell (`DigestEntry`, counted elsewhere, here a hypothesis); or, none of these, the digest
positions collide, one is a randomizer position, or an honest round reads one (`DigestBad`,
the bad event of the capacity count with the collisions added to the hit of
`Quantum/DigestHitFraction.lean`). `fraction_notDigestGood_le` adds the four fractions.

* `DigestBad`, `digestPositionBadWith_of_digestBad`, `fraction_digestBad_le`: the hit fraction
  with the collisions.
* `DigestPrf`, `fraction_digestPrf_le`: the `SK.prf` fraction, over the tables with digest
  slots.
* `NotDigestGood`, `notDigestGood_imp`, `fraction_notDigestGood_le`: the assembly.

**What is not here.** The fraction of tables with a digest entry, and the numbers.

**Status.** This file counts tables: no security bound is stated. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

variable [Params]

/-! ## The hit fraction with the collisions -/

/-- **The bad event of the digest positions at a table good enough for the count**: as
`DigestHit` for the honest calls, with the positions not pairwise distinct or one of them a
randomizer position of `m` as further cases. -/
def DigestBad (m : Finset Message) (root : Digest) (messages : Fin signatureLimit → Message)
    (z : (PrfTable × RandomizerSlots) × DigestSlots) : Prop :=
  GoodRandomizerTable m root messages z.1.1 ∧
    (∀ label, honestDigestCell z.1.1 messages label ∉ prfKeyCells (tablePrf z.1.1)) ∧
    (∀ label, NotHidden z.1.1.1 (honestDigestPosition z.1.1 messages label)) ∧
    ¬ BadTable honestCallsOf z.1.1.1 ∧ ¬ PrfBad honestFamily z.1.1 m ∧
    ¬ DigestEntry z.1.1 (honestRest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0) ∧
    (¬ Function.Injective (honestDigestPosition z.1.1 messages) ∨
      (∃ label, ∃ message ∈ m,
        randomizerPosition z.1.1 message = honestDigestPosition z.1.1 messages label) ∨
      DigestPositionHit z.1.1 messages
        (honestRest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0))

/-- **The bad event is the bad event of the capacity count** at the avoided set of the honest
calls, for every capacity slots. -/
theorem digestPositionBadWith_of_digestBad {m : Finset Message} {root : Digest}
    {messages : Fin signatureLimit → Message} (hmessages : Function.Injective messages)
    {z : (PrfTable × RandomizerSlots) × DigestSlots} (hz : DigestBad m root messages z)
    (cslots : CapacitySlots) :
    DigestPositionBadWith m root messages (avoidedSet honestFamily m root messages)
      (z, cslots) := by
  obtain ⟨⟨θ, rslots⟩, dslots⟩ := z
  obtain ⟨hθ, hcell, hhidden, hbad, hprf, hentry, hcase⟩ := hz
  rcases hcase with hninj | ⟨label, message, hmessage, heq⟩ | hhit
  · exact ⟨hθ, hcell, Or.inl hninj⟩
  · refine ⟨hθ, hcell, Or.inr ⟨label, mem_union_right _ (mem_image.2 ⟨message, hmessage, ?_⟩)⟩⟩
    rw [randomizerPositionAt_image, heq]
  · exact digestPositionBadWith_of_digestHit honestFamily hmessages
      ⟨hθ, hcell, hhidden, hbad, hprf, hentry, hhit⟩ cslots

open scoped Classical in
/-- **The tables with the bad event of the digest positions** are at most a
`(L² + L (honestRoundBound + |m|)) · 320 / 2^capacityBits + 2^-448` fraction. -/
theorem fraction_digestBad_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (hmessages : Function.Injective messages) :
    (#(univ.filter (DigestBad m root messages)) : ℝ≥0∞) /
        Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤
      ((Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
          Fintype.card AttemptLabel * ((honestRoundBound + #m) * 320) : ℕ) : ℝ≥0∞) /
          ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
        ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞) :=
  fraction_le_of_digestPositionBadWith m root messages hmessages
    (avoidedSet honestFamily m root messages) (card_avoidedSet_le honestFamily m root messages)
    (DigestBad m root messages) fun _ cslots hz ↦
      digestPositionBadWith_of_digestBad hmessages hz cslots

/-! ## The `SK.prf` fraction over the tables with digest slots -/

/-- **A digest cell holds `SK.prf`**, on a table good for the randomizer exchange. -/
def DigestPrf (m : Finset Message) (root : Digest) (messages : Fin signatureLimit → Message)
    (z : (PrfTable × RandomizerSlots) × DigestSlots) : Prop :=
  GoodRandomizerTable m root messages z.1.1 ∧
    ∃ label, honestDigestCell z.1.1 messages label ∈ prfKeyCells (tablePrf z.1.1)

open scoped Classical in
theorem fraction_digestPrf_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    (#(univ.filter (DigestPrf m root messages)) : ℝ≥0∞) /
        Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤
      ((Fintype.card AttemptLabel : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
  have h := fraction_digestPrfHit_le m root messages
  rw [card_filter_fst_pair_eq (DigestPrf m root messages)
      (fun y : PrfTable × RandomizerSlots ↦ GoodRandomizerTable m root messages y.1 ∧
        ∃ label, honestDigestCell y.1 messages label ∈ prfKeyCells (tablePrf y.1)) fun _ ↦ Iff.rfl,
    Fintype.card_prod (PrfTable × RandomizerSlots) DigestSlots, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := DigestSlots)))
      (ENNReal.natCast_ne_top _)]
  exact h

/-! ## The assembly -/

/-- **A table of the good set of slice S3 that is not good for the lazy challenger with digest
slots**: good for the randomizer exchange, bad neither for the honest calls nor for the
`SK.prf` stage, but not good for the digest exchange, or with some query of the honest calls not
lazily good with digest slots. -/
def NotDigestGood (m : Finset Message) (root : Digest) (messages : Fin signatureLimit → Message)
    (z : (PrfTable × RandomizerSlots) × DigestSlots) : Prop :=
  GoodRandomizerTable m root messages z.1.1 ∧ ¬ BadTable honestCallsOf z.1.1.1 ∧
    ¬ PrfBad honestFamily z.1.1 m ∧
    ¬ (GoodDigestTable m root messages z.1.1 ∧
      ∀ t ∈ queries (decomposedTable z.1.1.1.1).hashes
        (honestRest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0),
        DigestLazyGoodQuery z.1.1 m messages t)

/-- **Such a table is in one of the four events.** -/
theorem notDigestGood_imp {m : Finset Message} {root : Digest}
    {messages : Fin signatureLimit → Message} {z : (PrfTable × RandomizerSlots) × DigestSlots}
    (h : NotDigestGood m root messages z) :
    DigestPrf m root messages z ∨ DigestHidden m root messages z ∨
      DigestEntry z.1.1 (honestRest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0) ∨
      DigestBad m root messages z := by
  obtain ⟨hθ, hbad, hprf, hnot⟩ := h
  by_cases hcells : ∀ label, honestDigestCell z.1.1 messages label ∉ prfKeyCells (tablePrf z.1.1)
  swap
  · obtain ⟨label, hl⟩ := not_forall.1 hcells
    exact Or.inl ⟨hθ, label, not_not.1 hl⟩
  by_cases hhidden : ∀ label, NotHidden z.1.1.1 (honestDigestPosition z.1.1 messages label)
  swap
  · obtain ⟨label, hl⟩ := not_forall.1 hhidden
    exact Or.inr (Or.inl ⟨hθ, hbad, label, hl⟩)
  by_cases hentry : DigestEntry z.1.1
    (honestRest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0)
  · exact Or.inr (Or.inr (Or.inl hentry))
  refine Or.inr (Or.inr (Or.inr ⟨hθ, hcells, hhidden, hbad, hprf, hentry, ?_⟩))
  by_cases hinj : Function.Injective (honestDigestPosition z.1.1 messages)
  swap
  · exact Or.inl hinj
  by_cases hrand : ∃ label, ∃ message ∈ m,
    randomizerPosition z.1.1 message = honestDigestPosition z.1.1 messages label
  · exact Or.inr (Or.inl hrand)
  refine Or.inr (Or.inr ?_)
  by_contra hhit
  refine hnot ⟨{ hθ with
      digest_injective := hinj
      digest_notHidden := hhidden
      digest_ne_randomizer := fun label message hmessage heq ↦
        hrand ⟨label, message, hmessage, heq⟩
      digest_notMem_prfKeyCells := hcells }, ?_⟩
  exact digestLazyGoodQuery_of_not_bad honestFamily hbad hprf messages hhit

/-- An event implying one of four is at most their sum. -/
theorem card_filter_le_add_four {K : Type} [Fintype K] [DecidableEq K] (F A B C D : K → Prop)
    [DecidablePred F] [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred D]
    (h : ∀ k, F k → A k ∨ B k ∨ C k ∨ D k) :
    #(univ.filter F) ≤
      #(univ.filter A) + #(univ.filter B) + #(univ.filter C) + #(univ.filter D) := by
  calc #(univ.filter F) ≤ #(univ.filter fun k ↦ A k ∨ B k ∨ C k ∨ D k) :=
        card_filter_le_card_filter_of_imp _ _ h
    _ ≤ #(univ.filter A) + #(univ.filter fun k ↦ B k ∨ C k ∨ D k) := by
        rw [filter_or]
        exact card_union_le _ _
    _ ≤ #(univ.filter A) + (#(univ.filter B) + #(univ.filter fun k ↦ C k ∨ D k)) := by
        rw [filter_or]
        exact Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ #(univ.filter A) + (#(univ.filter B) + (#(univ.filter C) + #(univ.filter D))) := by
        rw [filter_or]
        exact Nat.add_le_add_left (Nat.add_le_add_left (card_union_le _ _) _) _
    _ = _ := by ring

open scoped Classical in
/-- **The fraction of tables of the good set of slice S3 that are not good for the lazy
challenger with digest slots**: at most the `SK.prf` fraction, the hidden-position fraction,
the digest-entry fraction `x` and the bad fraction of the digest positions. -/
theorem fraction_notDigestGood_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (hmessages : Function.Injective messages)
    {x : ℝ≥0∞}
    (hx : (#(univ.filter fun z : (PrfTable × RandomizerSlots) × DigestSlots ↦
      DigestEntry z.1.1 (honestRest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0)) :
        ℝ≥0∞) / Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤ x) :
    (#(univ.filter (NotDigestGood m root messages)) : ℝ≥0∞) /
        Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤
      ((Fintype.card AttemptLabel : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Fintype.card AttemptLabel : ℕ) *
            ((#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) : ℝ≥0∞) /
              Fintype.card SlottedTable) +
          ((Fintype.card AttemptLabel * (2 * chainSteps) : ℕ) : ℝ≥0∞) /
            ((2 ^ 256 : ℕ) : ℝ≥0∞) +
          (#(univ.filter fun P : PublicTable ↦ ¬ GoodPublicFibers P 2) : ℝ≥0∞) /
            Fintype.card PublicTable) +
        x +
        (((Fintype.card AttemptLabel * Fintype.card AttemptLabel * 320 +
            Fintype.card AttemptLabel * ((honestRoundBound + #m) * 320) : ℕ) : ℝ≥0∞) /
            ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
          ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞)) := by
  have hcount := card_filter_le_add_four (NotDigestGood m root messages)
    (DigestPrf m root messages) (DigestHidden m root messages)
    (fun z : (PrfTable × RandomizerSlots) × DigestSlots ↦
      DigestEntry z.1.1 (honestRest (decomposedTable z.1.1.1.1).parameter z.1.1.1.1.2.2 0))
    (DigestBad m root messages) fun _ h ↦ notDigestGood_imp h
  refine (ENNReal.div_le_div_right (Nat.cast_le.2 hcount) _).trans ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, ENNReal.add_div, ENNReal.add_div,
    ENNReal.add_div]
  exact add_le_add (add_le_add (add_le_add (fraction_digestPrf_le m root messages)
    (fraction_digestHidden_le m root messages)) hx)
    (fraction_digestBad_le m root messages hmessages)

end leanSphincs.Quantum

end
