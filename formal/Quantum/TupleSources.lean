module

public import Quantum.AdaptiveView

@[expose] public section

/-!
# The adaptive view lemma with sources in tuples

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
The adaptive view lemma (`sum_queryWeight_adaptive_le`, `Quantum/AdaptiveView.lean`) names,
for every charged input state, one undisclosed source coordinate whose value lies in a set not
depending on that coordinate. Over the bits of the coins (`Quantum/BitAgreement.lean`) a digest
carried by a head cell is a tuple of bit coordinates. This file gives the lemma with sources
that are finite sets of undisclosed coordinates, the tuple of their values lying in a set not
depending on them (`sum_queryWeight_adaptive_le_tuple`): a tuple over `S` counts as
`|G| / |∏_{s ∈ S} Value s|` (`card_mul_sum_agreeOn_mem_tuple`, `sum_agreeOn_and_le_tuple`).
The view lemma is first factored through a pointwise count
(`sum_queryWeight_adaptive_le_of_count`). The variants `_on` restrict the family to the values
satisfying a predicate closed under agreement on the labels containing a base
(`sum_queryWeight_adaptive_le_tuple_on`): the traces on the right are summed over those values
alone.

Status: no security theorem is proved here.
-/

open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Updating a tuple of coordinates -/

section tuples

variable {Slot : Type} [DecidableEq Slot] {Value : Slot → Type}

/-- The family with the coordinates in `S` replaced by a tuple. -/
def updateOn (S : Finset Slot) (other : (slot : Slot) → Value slot)
    (tuple : (s : S) → Value s.1) : (slot : Slot) → Value slot :=
  fun slot ↦ if h : slot ∈ S then tuple ⟨slot, h⟩ else other slot

/-- The tuple of the coordinates of a family in `S`. -/
def restrictOn (S : Finset Slot) (other : (slot : Slot) → Value slot) : (s : S) → Value s.1 :=
  fun s ↦ other s.1

theorem restrictOn_updateOn (S : Finset Slot) (other : (slot : Slot) → Value slot)
    (tuple : (s : S) → Value s.1) : restrictOn S (updateOn S other tuple) = tuple := by
  funext s
  simp only [restrictOn, updateOn, s.2, dite_true]

theorem updateOn_restrictOn (S : Finset Slot) (other : (slot : Slot) → Value slot) :
    updateOn S other (restrictOn S other) = other := by
  funext slot
  unfold updateOn restrictOn
  split_ifs <;> rfl

theorem updateOn_updateOn (S : Finset Slot) (other : (slot : Slot) → Value slot)
    (tuple tuple' : (s : S) → Value s.1) :
    updateOn S (updateOn S other tuple) tuple' = updateOn S other tuple' := by
  funext slot
  unfold updateOn
  split_ifs <;> rfl

theorem updateOn_apply_of_notMem (S : Finset Slot) (other : (slot : Slot) → Value slot)
    (tuple : (s : S) → Value s.1) {slot : Slot} (h : slot ∉ S) :
    updateOn S other tuple slot = other slot := by
  simp only [updateOn, h, dite_false]

theorem updateOn_apply_of_mem (S : Finset Slot) (other : (slot : Slot) → Value slot)
    (tuple : (s : S) → Value s.1) {slot : Slot} (h : slot ∈ S) :
    updateOn S other tuple slot = tuple ⟨slot, h⟩ := by
  simp only [updateOn, h, dite_true]

/-- Two families agreeing on a set agree on it after the same update. -/
theorem agreeOn_updateOn_updateOn {disclosed : Finset Slot} (S : Finset Slot)
    {other other' : (slot : Slot) → Value slot} (h : AgreeOn disclosed other other')
    (tuple : (s : S) → Value s.1) :
    AgreeOn disclosed (updateOn S other tuple) (updateOn S other' tuple) := by
  intro slot hslot
  by_cases hS : slot ∈ S
  · rw [updateOn_apply_of_mem S other tuple hS, updateOn_apply_of_mem S other' tuple hS]
  · rw [updateOn_apply_of_notMem S other tuple hS, updateOn_apply_of_notMem S other' tuple hS]
    exact h slot hslot

/-- Agreement on a set disjoint from `S` passes through an update on `S`. -/
theorem agreeOn_updateOn_iff {disclosed S : Finset Slot} (hS : ∀ s ∈ S, s ∉ disclosed)
    (values other : (slot : Slot) → Value slot) (tuple : (s : S) → Value s.1) :
    AgreeOn disclosed values (updateOn S other tuple) ↔ AgreeOn disclosed values other := by
  unfold AgreeOn
  refine forall₂_congr fun slot hslot ↦ ?_
  rw [updateOn_apply_of_notMem S other tuple fun h ↦ hS slot h hslot]

/-- Replacing the coordinates in `S` and remembering the old ones is an involution of the
pairs. -/
theorem updateOn_restrictOn_involutive (S : Finset Slot) :
    Function.Involutive fun p : ((slot : Slot) → Value slot) × ((s : S) → Value s.1) ↦
      (updateOn S p.1 p.2, restrictOn S p.1) := by
  rintro ⟨other, tuple⟩
  simp only [updateOn_updateOn, updateOn_restrictOn, restrictOn_updateOn]

variable [Fintype Slot] [∀ slot, Fintype (Value slot)]

/-- Updating the coordinates in `S` in every way covers every family `|∏_{s ∈ S} Value s|`
times. -/
theorem sum_sum_updateOn (S : Finset Slot) (g : ((slot : Slot) → Value slot) → ℝ≥0∞) :
    ∑ other, ∑ tuple : (s : S) → Value s.1, g (updateOn S other tuple) =
      Fintype.card ((s : S) → Value s.1) * ∑ other, g other := by
  have h := Fintype.sum_equiv (updateOn_restrictOn_involutive (Value := Value) S).toPerm
    (fun p ↦ g (updateOn S p.1 p.2)) (fun p ↦ g p.1) fun p ↦ rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [Finset.mul_sum]
  exact h

/-- **A sum over all families is bounded by a bound on the sum over the families at every
tuple of `S`.** -/
theorem sum_le_of_sum_updateOn_le [∀ slot, Nonempty (Value slot)] (S : Finset Slot)
    (g : ((slot : Slot) → Value slot) → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ tuple : (s : S) → Value s.1, ∑ other, g (updateOn S other tuple) ≤ c) :
    ∑ other, g other ≤ c := by
  have hne : (Fintype.card ((s : S) → Value s.1) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have htop : (Fintype.card ((s : S) → Value s.1) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (ENNReal.mul_le_mul_iff_left hne htop).1 ?_
  rw [mul_comm, ← sum_sum_updateOn S g, Finset.sum_comm]
  calc ∑ tuple : (s : S) → Value s.1, ∑ other, g (updateOn S other tuple)
      ≤ ∑ _tuple : (s : S) → Value s.1, c := Finset.sum_le_sum fun tuple _ ↦ h tuple
    _ = c * Fintype.card ((s : S) → Value s.1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

variable [∀ slot, DecidableEq (Value slot)]

/-- **Counting along a tuple of undisclosed coordinates.** For `S` disjoint from `disclosed`
and sets `G other` of tuples not depending on the coordinates in `S`, the families agreeing
with `values` on `disclosed` whose tuple of coordinates in `S` lies in `G` are a
`|∏_{s ∈ S} Value s|`-th of the weighted count `∑ |G other|`. -/
theorem card_mul_sum_agreeOn_mem_tuple (disclosed : Finset Slot)
    (values : (slot : Slot) → Value slot) {S : Finset Slot} (hS : ∀ s ∈ S, s ∉ disclosed)
    (G : ((slot : Slot) → Value slot) → Finset ((s : S) → Value s.1))
    (hG : ∀ other tuple, G (updateOn S other tuple) = G other) :
    (Fintype.card ((s : S) → Value s.1) : ℝ≥0∞) *
        ∑ other, (if AgreeOn disclosed values other ∧ restrictOn S other ∈ G other then 1
          else 0) =
      ∑ other, if AgreeOn disclosed values other then ((G other).card : ℝ≥0∞) else 0 := by
  classical
  rw [← sum_sum_updateOn S]
  refine Finset.sum_congr rfl fun other _ ↦ ?_
  simp only [agreeOn_updateOn_iff hS, restrictOn_updateOn, hG]
  by_cases h : AgreeOn disclosed values other
  · simp [h]
  · simp [h]

/-- **The count of a family of tuple sources.** If every family `other` with `P other` has a
tuple source `S ∈ sources` of undisclosed coordinates whose values lie in `G S other` (not
depending on the coordinates in `S`), the families agreeing with `values` on `disclosed` with
`P` are at most `κ` times all those agreeing with `values` on `disclosed`, where `κ` bounds
`∑_S |G S other| / |∏_{s ∈ S} Value s|`. -/
theorem sum_agreeOn_and_le_tuple [∀ slot, Nonempty (Value slot)] (disclosed : Finset Slot)
    (values : (slot : Slot) → Value slot) (P : ((slot : Slot) → Value slot) → Prop)
    [DecidablePred P] (sources : Finset (Finset Slot))
    (G : (S : Finset Slot) → ((slot : Slot) → Value slot) → Finset ((s : S) → Value s.1))
    (hG : ∀ S other tuple, G S (updateOn S other tuple) = G S other)
    (hP : ∀ other, P other →
      ∃ S ∈ sources, (∀ s ∈ S, s ∉ disclosed) ∧ restrictOn S other ∈ G S other)
    (κ : ℝ≥0∞)
    (hκ : ∀ other, ∑ S ∈ sources,
      ((G S other).card : ℝ≥0∞) * (Fintype.card ((s : S) → Value s.1) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ other, (if AgreeOn disclosed values other ∧ P other then (1 : ℝ≥0∞) else 0) ≤
      κ * ∑ other, if AgreeOn disclosed values other then 1 else 0 := by
  classical
  calc ∑ other, (if AgreeOn disclosed values other ∧ P other then (1 : ℝ≥0∞) else 0)
      ≤ ∑ other, ∑ S ∈ sources.filter (fun S ↦ ∀ s ∈ S, s ∉ disclosed),
          (if AgreeOn disclosed values other ∧ restrictOn S other ∈ G S other then 1 else 0) := by
        refine Finset.sum_le_sum fun other _ ↦ ?_
        split_ifs with h
        · obtain ⟨S, hS, hundisclosed, hmem⟩ := hP other h.2
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun S ↦ if AgreeOn disclosed values other ∧ restrictOn S other ∈ G S other
              then (1 : ℝ≥0∞) else 0)
            (fun _ _ ↦ by simp) (Finset.mem_filter.mpr ⟨hS, hundisclosed⟩))
          simp [h.1, hmem]
        · simp
    _ = ∑ S ∈ sources.filter (fun S ↦ ∀ s ∈ S, s ∉ disclosed), ∑ other,
          (if AgreeOn disclosed values other ∧ restrictOn S other ∈ G S other then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ S ∈ sources.filter (fun S ↦ ∀ s ∈ S, s ∉ disclosed),
          (Fintype.card ((s : S) → Value s.1) : ℝ≥0∞)⁻¹ *
            ∑ other, (if AgreeOn disclosed values other then ((G S other).card : ℝ≥0∞)
              else 0) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [← card_mul_sum_agreeOn_mem_tuple disclosed values (Finset.mem_filter.mp hS).2 (G S)
          (hG S), ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _),
          one_mul]
    _ = ∑ other, ∑ S ∈ sources.filter (fun S ↦ ∀ s ∈ S, s ∉ disclosed),
          (Fintype.card ((s : S) → Value s.1) : ℝ≥0∞)⁻¹ *
            (if AgreeOn disclosed values other then ((G S other).card : ℝ≥0∞) else 0) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ other, if AgreeOn disclosed values other then
          ∑ S ∈ sources.filter (fun S ↦ ∀ s ∈ S, s ∉ disclosed),
            ((G S other).card : ℝ≥0∞) * (Fintype.card ((s : S) → Value s.1) : ℝ≥0∞)⁻¹
          else 0 := by
        refine Finset.sum_congr rfl fun other _ ↦ ?_
        by_cases h : AgreeOn disclosed values other
        · simp only [h, ↓reduceIte]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        · simp [h]
    _ ≤ ∑ other, if AgreeOn disclosed values other then κ else 0 := by
        refine Finset.sum_le_sum fun other _ ↦ ?_
        split_ifs
        · exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (hκ other)
        · exact le_rfl
    _ = κ * ∑ other, if AgreeOn disclosed values other then 1 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun other _ ↦ ?_
        split_ifs <;> simp

end tuples

/-! ## The adaptive view lemma from a pointwise count -/

section view

variable {Slot : Type} [Fintype Slot] [DecidableEq Slot] {Value : Slot → Type}
  [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]

open scoped Classical in
/-- **The pointwise count, abstractly.** If, for every basis state `a` labelled `disclosed`, the
families agreeing with `values` on `disclosed` with `a ∈ C other` are at most `κ` times all
those agreeing with `values` on `disclosed`, the masses of the states of `C other` labelled
`disclosed` add up to at most `κ` times that number times the mass of all states labelled
`disclosed`. -/
theorem sum_agreeOn_diagonalMass_le_of_count {α : Type} [Fintype α] (label : α → Finset Slot)
    (disclosed : Finset Slot) (values : (slot : Slot) → Value slot)
    (C : ((slot : Slot) → Value slot) → Set α) (κ : ℝ≥0∞)
    (hcount : ∀ a, label a = disclosed →
      ∑ other, (if AgreeOn disclosed values other ∧ a ∈ C other then (1 : ℝ≥0∞) else 0) ≤
        κ * ∑ other, if AgreeOn disclosed values other then 1 else 0)
    (σ : Matrix α α ℂ) :
    ∑ other, (if AgreeOn disclosed values other then
        diagonalMass (C other ∩ {a | label a = disclosed}) σ else 0) ≤
      κ * (∑ other, if AgreeOn disclosed values other then (1 : ℝ≥0∞) else 0) *
        diagonalMass {a | label a = disclosed} σ := by
  classical
  simp only [diagonalMass]
  rw [Finset.mul_sum]
  calc ∑ other, (if AgreeOn disclosed values other then
          ∑ a, (C other ∩ {a | label a = disclosed}).indicator
            (fun a ↦ ENNReal.ofReal (σ a a).re) a else 0)
      = ∑ a, ∑ other, (if AgreeOn disclosed values other then
          (C other ∩ {a | label a = disclosed}).indicator
            (fun a ↦ ENNReal.ofReal (σ a a).re) a else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun other _ ↦ ?_
        split_ifs <;> simp
    _ ≤ _ := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        by_cases ha : label a = disclosed
        · rw [Set.indicator_of_mem (show a ∈ {a | label a = disclosed} from ha)]
          calc ∑ other, (if AgreeOn disclosed values other then
                  (C other ∩ {a | label a = disclosed}).indicator
                    (fun a ↦ ENNReal.ofReal (σ a a).re) a else 0)
              = ENNReal.ofReal (σ a a).re *
                  ∑ other, (if AgreeOn disclosed values other ∧ a ∈ C other then (1 : ℝ≥0∞)
                    else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun other _ ↦ ?_
                by_cases h₁ : AgreeOn disclosed values other <;> by_cases h₂ : a ∈ C other <;>
                  simp [h₁, h₂, ha]
            _ ≤ ENNReal.ofReal (σ a a).re *
                  (κ * ∑ other, if AgreeOn disclosed values other then (1 : ℝ≥0∞) else 0) := by
                gcongr
                exact hcount a ha
            _ = _ := by ring
        · rw [Set.indicator_of_notMem (show a ∉ {a | label a = disclosed} from ha), mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun other _ ↦ ?_)
          split_ifs
          · exact Set.indicator_of_notMem
              (fun h : a ∈ C other ∩ {a | label a = disclosed} ↦ ha h.2) _
          · rfl

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} {A : QReg}

open scoped Classical in
/-- The view lemma at one label, from a pointwise count.
Under the lazy-sampling property for a class of weights (`LazilySampledFor`) containing
the restrictions of `C values` to every label. -/
theorem sum_queryWeight_label_le_of_count_of_admissible [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ)
    (Admissible : (∀ port, Set (spec.In port × R.D)) → Prop)
    (hlazy : LazilySampledFor R I Admissible disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values disclosed,
      Admissible fun port ↦ C values port ∩ {p | disclosedOf p.2 = disclosed}) (κ : ℝ≥0∞)
    (hcount : ∀ (disclosed : Finset Slot) values port (p : spec.In port × R.D),
      disclosedOf p.2 = disclosed →
      ∑ other, (if AgreeOn disclosed values other ∧ p ∈ C other port then (1 : ℝ≥0∞) else 0) ≤
        κ * ∑ other, if AgreeOn disclosed values other then 1 else 0)
    (disclosed : Finset Slot) :
    ∑ values, R.queryWeight I
        (fun port ↦ diagonalMass (C values port ∩ {p | disclosedOf p.2 = disclosed}))
        (x values) (ρ values) j ≤
      κ * ∑ values, R.queryWeight I
        (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
        (x values) (ρ values) j := by
  classical
  obtain ⟨values₀⟩ : Nonempty ((slot : Slot) → Value slot) := inferInstance
  set N : ℝ≥0∞ := ∑ other, if AgreeOn disclosed values₀ other then 1 else 0 with hN
  have hNvalues : ∀ values,
      ∑ other, (if AgreeOn disclosed values other then (1 : ℝ≥0∞) else 0) = N :=
    fun values ↦ sum_agreeOn_eq disclosed values values₀
  have hN1 : 1 ≤ N := by
    have h := Finset.single_le_sum
      (f := fun other ↦ if AgreeOn disclosed values₀ other then (1 : ℝ≥0∞) else 0)
      (fun _ _ ↦ by simp) (Finset.mem_univ values₀)
    simp only [agreeOn_refl, ↓reduceIte] at h
    exact h
  have hN0 : N ≠ 0 := (zero_lt_one.trans_le hN1).ne'
  have hNtop : N ≠ ⊤ := by
    rw [hN, Finset.sum_boole]
    exact ENNReal.natCast_ne_top _
  have hvalues : ∀ values, ∑ other, (if AgreeOn disclosed values other then
      R.queryWeight I
        (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
        (x other) (ρ other) j else 0) ≤
        κ * N * R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j := by
    intro values
    have hstep : ∀ other, (if AgreeOn disclosed values other then
        R.queryWeight I
          (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
          (x other) (ρ other) j else 0) =
          R.queryWeight I (fun port σ ↦ if AgreeOn disclosed values other then
            diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}) σ else 0)
            (x values) (ρ values) j := by
      intro other
      by_cases h : AgreeOn disclosed values other
      · simp only [h, ↓reduceIte]
        exact (hlazy disclosed values other h
          (fun port ↦ C other port ∩ {p | disclosedOf p.2 = disclosed}) (fun port p hp ↦ hp.2)
          (hC other disclosed)).symm
      · simp only [h, ↓reduceIte]
        exact (queryWeight_zero_weight R I (x values) (ρ values) j).symm
    simp only [hstep]
    rw [← queryWeight_fintype_sum, ← R.queryWeight_const_mul]
    refine R.queryWeight_mono I (fun port σ _ ↦ ?_) (x values) (hρ values) j
    have h := sum_agreeOn_diagonalMass_le_of_count (fun p : spec.In port × R.D ↦ disclosedOf p.2)
      disclosed values (fun other ↦ C other port) κ (fun p hp ↦ hcount disclosed values port p hp) σ
    rwa [hNvalues values] at h
  have h₁ : N * ∑ other, R.queryWeight I
      (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
      (x other) (ρ other) j =
        ∑ values, ∑ other, (if AgreeOn disclosed values other then
          R.queryWeight I
            (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
            (x other) (ρ other) j else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun other _ ↦ ?_
    rw [← hNvalues other, Finset.sum_mul]
    refine Finset.sum_congr rfl fun values _ ↦ ?_
    have hsymm : AgreeOn disclosed other values ↔ AgreeOn disclosed values other :=
      ⟨AgreeOn.symm, AgreeOn.symm⟩
    by_cases h : AgreeOn disclosed values other <;> simp [h, hsymm]
  have h₂ : N * ∑ other, R.queryWeight I
      (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
      (x other) (ρ other) j ≤
        N * (κ * ∑ values, R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j) := by
    rw [h₁, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun values _ ↦ (hvalues values).trans_eq (by ring)
  calc ∑ other, R.queryWeight I
        (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
        (x other) (ρ other) j
      = N⁻¹ * (N * ∑ other, R.queryWeight I
          (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
          (x other) (ρ other) j) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
    _ ≤ N⁻¹ * (N * (κ * ∑ values, R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j)) := by gcongr
    _ = κ * ∑ values, R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul]

open scoped Classical in
/-- The view lemma at one label, from a pointwise count. -/
theorem sum_queryWeight_label_le_of_count [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ) (charged : spec.Port → Prop)
    (hlazy : LazilySampledOn R I charged disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values port, ¬ charged port → C values port = ∅) (κ : ℝ≥0∞)
    (hcount : ∀ (disclosed : Finset Slot) values port (p : spec.In port × R.D),
      disclosedOf p.2 = disclosed →
      ∑ other, (if AgreeOn disclosed values other ∧ p ∈ C other port then (1 : ℝ≥0∞) else 0) ≤
        κ * ∑ other, if AgreeOn disclosed values other then 1 else 0)
    (disclosed : Finset Slot) :
    ∑ values, R.queryWeight I
        (fun port ↦ diagonalMass (C values port ∩ {p | disclosedOf p.2 = disclosed}))
        (x values) (ρ values) j ≤
      κ * ∑ values, R.queryWeight I
        (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
        (x values) (ρ values) j :=
  sum_queryWeight_label_le_of_count_of_admissible R I disclosedOf x ρ hρ j _
    hlazy.lazilySampledFor C (fun values disclosed port hport ↦
      show C values port ∩ _ = ∅ by rw [hC values port hport, Set.empty_inter]) κ hcount disclosed

open scoped Classical in
/-- **The adaptive view lemma from a pointwise count.** Under the lazy-sampling property, if at
every input state of a charged call the families agreeing on the state's label with the state
in the charged set are at most `κ` times all those agreeing, the masses of `C values` at the
`j`-th call add up, over the hidden values, to at most `κ` times the traces.
Under the lazy-sampling property for a class of weights (`LazilySampledFor`) containing
the restrictions of `C values` to every label. -/
theorem sum_queryWeight_adaptive_le_of_count_of_admissible [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ)
    (Admissible : (∀ port, Set (spec.In port × R.D)) → Prop)
    (hlazy : LazilySampledFor R I Admissible disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values disclosed,
      Admissible fun port ↦ C values port ∩ {p | disclosedOf p.2 = disclosed}) (κ : ℝ≥0∞)
    (hcount : ∀ (disclosed : Finset Slot) values port (p : spec.In port × R.D),
      disclosedOf p.2 = disclosed →
      ∑ other, (if AgreeOn disclosed values other ∧ p ∈ C other port then (1 : ℝ≥0∞) else 0) ≤
        κ * ∑ other, if AgreeOn disclosed values other then 1 else 0) :
    ∑ values, R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j ≤
      κ * ∑ values, ENNReal.ofReal (ρ values).trace.re := by
  classical
  have hsplit : ∀ values,
      R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j =
        ∑ disclosed, R.queryWeight I
          (fun port ↦ diagonalMass (C values port ∩ {p | disclosedOf p.2 = disclosed}))
          (x values) (ρ values) j :=
    fun values ↦ by
      rw [← queryWeight_fintype_sum]
      refine congrArg (fun w ↦ R.queryWeight I w (x values) (ρ values) j)
        (funext fun port ↦ funext fun σ ↦ ?_)
      exact diagonalMass_eq_sum_label (fun p ↦ disclosedOf p.2) (C values port) σ
  have hlabel : ∀ disclosed, ∑ values, R.queryWeight I
      (fun port ↦ diagonalMass (C values port ∩ {p | disclosedOf p.2 = disclosed}))
      (x values) (ρ values) j ≤
        κ * ∑ values, R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j :=
    fun disclosed ↦ sum_queryWeight_label_le_of_count_of_admissible R I disclosedOf x ρ hρ j
      Admissible hlazy C hC κ hcount disclosed
  have htrace : ∀ values, ∑ disclosed, R.queryWeight I
      (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
      (x values) (ρ values) j ≤ ENNReal.ofReal (ρ values).trace.re := fun values ↦ by
    rw [← queryWeight_fintype_sum]
    refine R.queryWeight_le_ofReal_trace I (fun port σ hσ ↦ ?_) (x values) (hρ values) j
    have h := diagonalMass_eq_sum_label (fun p : spec.In port × R.D ↦ disclosedOf p.2) Set.univ σ
    simp only [Set.univ_inter] at h
    rw [← h]
    exact diagonalMass_le _ hσ
  calc ∑ values, R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j
      = ∑ disclosed, ∑ values, R.queryWeight I
          (fun port ↦ diagonalMass (C values port ∩ {p | disclosedOf p.2 = disclosed}))
          (x values) (ρ values) j := by
        simp only [hsplit]
        exact Finset.sum_comm
    _ ≤ ∑ disclosed, κ * ∑ values, R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j :=
        Finset.sum_le_sum fun disclosed _ ↦ hlabel disclosed
    _ = κ * ∑ values, ∑ disclosed, R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ κ * ∑ values, ENNReal.ofReal (ρ values).trace.re := by
        gcongr with values
        exact htrace values

open scoped Classical in
/-- **The adaptive view lemma from a pointwise count.** Under the lazy-sampling property, if at
every input state of a charged call the families agreeing on the state's label with the state
in the charged set are at most `κ` times all those agreeing, the masses of `C values` at the
`j`-th call add up, over the hidden values, to at most `κ` times the traces. -/
theorem sum_queryWeight_adaptive_le_of_count [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ) (charged : spec.Port → Prop)
    (hlazy : LazilySampledOn R I charged disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values port, ¬ charged port → C values port = ∅) (κ : ℝ≥0∞)
    (hcount : ∀ (disclosed : Finset Slot) values port (p : spec.In port × R.D),
      disclosedOf p.2 = disclosed →
      ∑ other, (if AgreeOn disclosed values other ∧ p ∈ C other port then (1 : ℝ≥0∞) else 0) ≤
        κ * ∑ other, if AgreeOn disclosed values other then 1 else 0) :
    ∑ values, R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j ≤
      κ * ∑ values, ENNReal.ofReal (ρ values).trace.re :=
  sum_queryWeight_adaptive_le_of_count_of_admissible R I disclosedOf x ρ hρ j _
    hlazy.lazilySampledFor C (fun values disclosed port hport ↦
      show C values port ∩ _ = ∅ by rw [hC values port hport, Set.empty_inter]) κ hcount

open scoped Classical in
/-- **The adaptive view lemma with tuple sources.** Every charged input state names a tuple of
undisclosed source coordinates, `S ∈ sources port p`, whose values lie in a set
`G port p S values` not depending on the coordinates in `S`; `κ` bounds
`∑_S |G port p S values| / |∏_{s ∈ S} Value s|`.
Under the lazy-sampling property for a class of weights (`LazilySampledFor`) containing
the restrictions of `C values` to every label. -/
theorem sum_queryWeight_adaptive_le_tuple_of_admissible [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ)
    (Admissible : (∀ port, Set (spec.In port × R.D)) → Prop)
    (hlazy : LazilySampledFor R I Admissible disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values disclosed,
      Admissible fun port ↦ C values port ∩ {p | disclosedOf p.2 = disclosed})
    (sources : ∀ port, spec.In port × R.D → Finset (Finset Slot))
    (G : ∀ port, spec.In port × R.D → (S : Finset Slot) → ((slot : Slot) → Value slot) →
      Finset ((s : S) → Value s.1))
    (hG : ∀ port p S values tuple, G port p S (updateOn S values tuple) = G port p S values)
    (hsource : ∀ values port p, p ∈ C values port →
      ∃ S ∈ sources port p, (∀ s ∈ S, s ∉ disclosedOf p.2) ∧
        restrictOn S values ∈ G port p S values)
    (κ : ℝ≥0∞)
    (hκ : ∀ port p values, ∑ S ∈ sources port p,
      ((G port p S values).card : ℝ≥0∞) * (Fintype.card ((s : S) → Value s.1) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ values, R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j ≤
      κ * ∑ values, ENNReal.ofReal (ρ values).trace.re := by
  classical
  refine sum_queryWeight_adaptive_le_of_count_of_admissible R I disclosedOf x ρ hρ j Admissible
    hlazy C hC κ fun disclosed values port p hp ↦ ?_
  exact sum_agreeOn_and_le_tuple disclosed values (fun other ↦ p ∈ C other port) (sources port p)
    (G port p) (hG port p)
    (fun other hmem ↦ by
      obtain ⟨S, hS, hundisclosed, hvalue⟩ := hsource other port p hmem
      exact ⟨S, hS, fun s hs ↦ hp ▸ hundisclosed s hs, hvalue⟩) κ (hκ port p)

open scoped Classical in
/-- **The adaptive view lemma with tuple sources.** Every charged input state names a tuple of
undisclosed source coordinates, `S ∈ sources port p`, whose values lie in a set
`G port p S values` not depending on the coordinates in `S`; `κ` bounds
`∑_S |G port p S values| / |∏_{s ∈ S} Value s|`. -/
theorem sum_queryWeight_adaptive_le_tuple [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ) (charged : spec.Port → Prop)
    (hlazy : LazilySampledOn R I charged disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values port, ¬ charged port → C values port = ∅)
    (sources : ∀ port, spec.In port × R.D → Finset (Finset Slot))
    (G : ∀ port, spec.In port × R.D → (S : Finset Slot) → ((slot : Slot) → Value slot) →
      Finset ((s : S) → Value s.1))
    (hG : ∀ port p S values tuple, G port p S (updateOn S values tuple) = G port p S values)
    (hsource : ∀ values port p, p ∈ C values port →
      ∃ S ∈ sources port p, (∀ s ∈ S, s ∉ disclosedOf p.2) ∧
        restrictOn S values ∈ G port p S values)
    (κ : ℝ≥0∞)
    (hκ : ∀ port p values, ∑ S ∈ sources port p,
      ((G port p S values).card : ℝ≥0∞) * (Fintype.card ((s : S) → Value s.1) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ values, R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j ≤
      κ * ∑ values, ENNReal.ofReal (ρ values).trace.re :=
  sum_queryWeight_adaptive_le_tuple_of_admissible R I disclosedOf x ρ hρ j _
    hlazy.lazilySampledFor C (fun values disclosed port hport ↦
      show C values port ∩ _ = ∅ by rw [hC values port hport, Set.empty_inter])
    sources G hG hsource κ hκ

/-! ## The restricted families -/

open scoped Classical in
/-- The view lemma at one label, from a pointwise count, for the values satisfying `Q`: the
predicate is closed under agreement on a label containing `base`, and the charged sets are
empty off it. -/
theorem sum_queryWeight_label_le_of_count_on [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot) (base : Finset Slot)
    (hbase : ∀ s, base ⊆ disclosedOf s) (Q : ((slot : Slot) → Value slot) → Prop)
    (hQ : ∀ (disclosed : Finset Slot), base ⊆ disclosed →
      ∀ values other, AgreeOn disclosed values other → Q values → Q other)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ) (charged : spec.Port → Prop)
    (hlazy : LazilySampledOn R I charged disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values port, ¬ charged port → C values port = ∅)
    (hCQ : ∀ values, ¬ Q values → ∀ port, C values port = ∅) (κ : ℝ≥0∞)
    (hcount : ∀ (disclosed : Finset Slot) values port (p : spec.In port × R.D),
      disclosedOf p.2 = disclosed →
      ∑ other, (if AgreeOn disclosed values other ∧ p ∈ C other port then (1 : ℝ≥0∞) else 0) ≤
        κ * ∑ other, if AgreeOn disclosed values other then 1 else 0)
    (disclosed : Finset Slot) :
    ∑ values, R.queryWeight I
        (fun port ↦ diagonalMass (C values port ∩ {p | disclosedOf p.2 = disclosed}))
        (x values) (ρ values) j ≤
      κ * ∑ values, if Q values then R.queryWeight I
        (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
        (x values) (ρ values) j else 0 := by
  by_cases hb : base ⊆ disclosed
  swap
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun values _ ↦ ?_)) zero_le
    have hempty : ∀ port, C values port ∩ {p : spec.In port × R.D | disclosedOf p.2 = disclosed} =
        ∅ := fun port ↦
      Set.eq_empty_of_forall_notMem fun p hp ↦ by
        have h2 : disclosedOf p.2 = disclosed := ((Set.mem_inter_iff ..).1 hp).2
        exact hb (h2 ▸ hbase p.2)
    rw [← queryWeight_zero_weight R I (x values) (ρ values) j]
    exact congrArg (fun w ↦ R.queryWeight I w (x values) (ρ values) j)
      (funext fun port ↦ funext fun σ ↦ by
        rw [hempty port]
        exact Finset.sum_eq_zero fun _ _ ↦ Set.indicator_of_notMem (Set.notMem_empty _) _)
  obtain ⟨values₀⟩ : Nonempty ((slot : Slot) → Value slot) := inferInstance
  set N : ℝ≥0∞ := ∑ other, if AgreeOn disclosed values₀ other then 1 else 0 with hN
  have hNvalues : ∀ values,
      ∑ other, (if AgreeOn disclosed values other then (1 : ℝ≥0∞) else 0) = N :=
    fun values ↦ sum_agreeOn_eq disclosed values values₀
  have hN1 : 1 ≤ N := by
    have h := Finset.single_le_sum
      (f := fun other ↦ if AgreeOn disclosed values₀ other then (1 : ℝ≥0∞) else 0)
      (fun _ _ ↦ by simp) (Finset.mem_univ values₀)
    simp only [agreeOn_refl, ↓reduceIte] at h
    exact h
  have hN0 : N ≠ 0 := (zero_lt_one.trans_le hN1).ne'
  have hNtop : N ≠ ⊤ := by
    rw [hN, Finset.sum_boole]
    exact ENNReal.natCast_ne_top _
  have hvalues : ∀ values, ∑ other, (if AgreeOn disclosed values other then
      R.queryWeight I
        (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
        (x other) (ρ other) j else 0) ≤
        κ * N * (if Q values then R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j else 0) := by
    intro values
    by_cases hQv : Q values
    swap
    · simp only [hQv, ↓reduceIte, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun other _ ↦ ?_)
      split_ifs with h
      · have hother : ¬ Q other := fun hQo ↦ hQv (hQ disclosed hb other values h.symm hQo)
        rw [← queryWeight_zero_weight R I (x other) (ρ other) j]
        exact congrArg (fun w ↦ R.queryWeight I w (x other) (ρ other) j)
          (funext fun port ↦ funext fun σ ↦ by
            rw [hCQ other hother port, Set.empty_inter]
            exact Finset.sum_eq_zero fun _ _ ↦ Set.indicator_of_notMem (Set.notMem_empty _) _)
      · rfl
    simp only [hQv, ↓reduceIte]
    have hstep : ∀ other, (if AgreeOn disclosed values other then
        R.queryWeight I
          (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
          (x other) (ρ other) j else 0) =
          R.queryWeight I (fun port σ ↦ if AgreeOn disclosed values other then
            diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}) σ else 0)
            (x values) (ρ values) j := by
      intro other
      by_cases h : AgreeOn disclosed values other
      · simp only [h, ↓reduceIte]
        exact (hlazy disclosed values other h
          (fun port ↦ C other port ∩ {p | disclosedOf p.2 = disclosed}) (fun port p hp ↦ hp.2)
          fun port hport ↦ by rw [hC other port hport, Set.empty_inter]).symm
      · simp only [h, ↓reduceIte]
        exact (queryWeight_zero_weight R I (x values) (ρ values) j).symm
    simp only [hstep]
    rw [← queryWeight_fintype_sum, ← R.queryWeight_const_mul]
    refine R.queryWeight_mono I (fun port σ _ ↦ ?_) (x values) (hρ values) j
    have h := sum_agreeOn_diagonalMass_le_of_count (fun p : spec.In port × R.D ↦ disclosedOf p.2)
      disclosed values (fun other ↦ C other port) κ (fun p hp ↦ hcount disclosed values port p hp) σ
    rwa [hNvalues values] at h
  have h₁ : N * ∑ other, R.queryWeight I
      (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
      (x other) (ρ other) j =
        ∑ values, ∑ other, (if AgreeOn disclosed values other then
          R.queryWeight I
            (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
            (x other) (ρ other) j else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun other _ ↦ ?_
    rw [← hNvalues other, Finset.sum_mul]
    refine Finset.sum_congr rfl fun values _ ↦ ?_
    have hsymm : AgreeOn disclosed other values ↔ AgreeOn disclosed values other :=
      ⟨AgreeOn.symm, AgreeOn.symm⟩
    by_cases h : AgreeOn disclosed values other <;> simp [h, hsymm]
  have h₂ : N * ∑ other, R.queryWeight I
      (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
      (x other) (ρ other) j ≤
        N * (κ * ∑ values, if Q values then R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j else 0) := by
    rw [h₁, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun values _ ↦ (hvalues values).trans_eq (by ring)
  calc ∑ other, R.queryWeight I
        (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
        (x other) (ρ other) j
      = N⁻¹ * (N * ∑ other, R.queryWeight I
          (fun port ↦ diagonalMass (C other port ∩ {p | disclosedOf p.2 = disclosed}))
          (x other) (ρ other) j) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
    _ ≤ N⁻¹ * (N * (κ * ∑ values, if Q values then R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j else 0)) := by gcongr
    _ = κ * ∑ values, if Q values then R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j else 0 := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul]

open scoped Classical in
/-- **The adaptive view lemma from a pointwise count, on a restricted family**: the traces on
the right are those of the values satisfying `Q`. -/
theorem sum_queryWeight_adaptive_le_of_count_on [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot) (base : Finset Slot)
    (hbase : ∀ s, base ⊆ disclosedOf s) (Q : ((slot : Slot) → Value slot) → Prop)
    (hQ : ∀ (disclosed : Finset Slot), base ⊆ disclosed →
      ∀ values other, AgreeOn disclosed values other → Q values → Q other)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ) (charged : spec.Port → Prop)
    (hlazy : LazilySampledOn R I charged disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values port, ¬ charged port → C values port = ∅)
    (hCQ : ∀ values, ¬ Q values → ∀ port, C values port = ∅) (κ : ℝ≥0∞)
    (hcount : ∀ (disclosed : Finset Slot) values port (p : spec.In port × R.D),
      disclosedOf p.2 = disclosed →
      ∑ other, (if AgreeOn disclosed values other ∧ p ∈ C other port then (1 : ℝ≥0∞) else 0) ≤
        κ * ∑ other, if AgreeOn disclosed values other then 1 else 0) :
    ∑ values, R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j ≤
      κ * ∑ values, if Q values then ENNReal.ofReal (ρ values).trace.re else 0 := by
  have hsplit : ∀ values,
      R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j =
        ∑ disclosed, R.queryWeight I
          (fun port ↦ diagonalMass (C values port ∩ {p | disclosedOf p.2 = disclosed}))
          (x values) (ρ values) j :=
    fun values ↦ by
      rw [← queryWeight_fintype_sum]
      refine congrArg (fun w ↦ R.queryWeight I w (x values) (ρ values) j)
        (funext fun port ↦ funext fun σ ↦ ?_)
      exact diagonalMass_eq_sum_label (fun p ↦ disclosedOf p.2) (C values port) σ
  have hlabel : ∀ disclosed, ∑ values, R.queryWeight I
      (fun port ↦ diagonalMass (C values port ∩ {p | disclosedOf p.2 = disclosed}))
      (x values) (ρ values) j ≤
        κ * ∑ values, if Q values then R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j else 0 :=
    fun disclosed ↦ sum_queryWeight_label_le_of_count_on R I disclosedOf base hbase Q hQ x ρ hρ j
      charged hlazy C hC hCQ κ hcount disclosed
  have htrace : ∀ values, ∑ disclosed, R.queryWeight I
      (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
      (x values) (ρ values) j ≤ ENNReal.ofReal (ρ values).trace.re := fun values ↦ by
    rw [← queryWeight_fintype_sum]
    refine R.queryWeight_le_ofReal_trace I (fun port σ hσ ↦ ?_) (x values) (hρ values) j
    have h := diagonalMass_eq_sum_label (fun p : spec.In port × R.D ↦ disclosedOf p.2) Set.univ σ
    simp only [Set.univ_inter] at h
    rw [← h]
    exact diagonalMass_le _ hσ
  calc ∑ values, R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j
      = ∑ disclosed, ∑ values, R.queryWeight I
          (fun port ↦ diagonalMass (C values port ∩ {p | disclosedOf p.2 = disclosed}))
          (x values) (ρ values) j := by
        simp only [hsplit]
        exact Finset.sum_comm
    _ ≤ ∑ disclosed, κ * ∑ values, if Q values then R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j else 0 :=
        Finset.sum_le_sum fun disclosed _ ↦ hlabel disclosed
    _ = κ * ∑ values, ∑ disclosed, if Q values then R.queryWeight I
          (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
          (x values) (ρ values) j else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ κ * ∑ values, if Q values then ENNReal.ofReal (ρ values).trace.re else 0 := by
        gcongr with values
        split_ifs
        · exact htrace values
        · simp

open scoped Classical in
/-- **The adaptive view lemma with tuple sources, on a restricted family.** -/
theorem sum_queryWeight_adaptive_le_tuple_on [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot) (base : Finset Slot)
    (hbase : ∀ s, base ⊆ disclosedOf s) (Q : ((slot : Slot) → Value slot) → Prop)
    (hQ : ∀ (disclosed : Finset Slot), base ⊆ disclosed →
      ∀ values other, AgreeOn disclosed values other → Q values → Q other)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ) (charged : spec.Port → Prop)
    (hlazy : LazilySampledOn R I charged disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values port, ¬ charged port → C values port = ∅)
    (hCQ : ∀ values, ¬ Q values → ∀ port, C values port = ∅)
    (sources : ∀ port, spec.In port × R.D → Finset (Finset Slot))
    (G : ∀ port, spec.In port × R.D → (S : Finset Slot) → ((slot : Slot) → Value slot) →
      Finset ((s : S) → Value s.1))
    (hG : ∀ port p S values tuple, G port p S (updateOn S values tuple) = G port p S values)
    (hsource : ∀ values port p, p ∈ C values port →
      ∃ S ∈ sources port p, (∀ s ∈ S, s ∉ disclosedOf p.2) ∧
        restrictOn S values ∈ G port p S values)
    (κ : ℝ≥0∞)
    (hκ : ∀ port p values, ∑ S ∈ sources port p,
      ((G port p S values).card : ℝ≥0∞) * (Fintype.card ((s : S) → Value s.1) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ values, R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j ≤
      κ * ∑ values, if Q values then ENNReal.ofReal (ρ values).trace.re else 0 := by
  refine sum_queryWeight_adaptive_le_of_count_on R I disclosedOf base hbase Q hQ x ρ hρ j charged
    hlazy C hC hCQ κ fun disclosed values port p hp ↦ ?_
  exact sum_agreeOn_and_le_tuple disclosed values (fun other ↦ p ∈ C other port) (sources port p)
    (G port p) (hG port p)
    (fun other hmem ↦ by
      obtain ⟨S, hS, hundisclosed, hvalue⟩ := hsource other port p hmem
      exact ⟨S, hS, fun s hs ↦ hp ▸ hundisclosed s hs, hvalue⟩) κ (hκ port p)

end view

end leanSphincs.Quantum

end
