module

public import Quantum.AdaptiveView

@[expose] public section

/-!
# The adaptive view lemma with sources in pairs

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
The adaptive view lemma (`sum_queryWeight_adaptive_le`, `Quantum/AdaptiveView.lean`) names, for
every charged input state, one undisclosed source coordinate whose value lies in a set not
depending on that coordinate. A digest carried by a head cell may be spread over two coins
(the chain starts read off the rate coins of a seed derivation straddle the rate blocks), and
then one coordinate alone pins at most half of its bits. This file gives the lemma with
sources that are single coordinates or pairs of distinct undisclosed coordinates, the value
pair lying in a set not depending on either (`sum_queryWeight_adaptive_le₂`): the pair counts
as `|G| / (|Value s₁| · |Value s₂|)` (`card_mul_sum_agreeOn_mem₂`, `sum_agreeOn_and_le₂`).

Status: no security theorem is proved here.
-/

open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Counting along two undisclosed coordinates -/

section coordinates

variable {Slot : Type} [Fintype Slot] [DecidableEq Slot] {Value : Slot → Type}
  [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]

omit [∀ slot, DecidableEq (Value slot)] in
/-- Updating two coordinates in every way covers every family `|Value s₁| · |Value s₂|`
times. -/
theorem sum_sum_update₂ (s₁ s₂ : Slot) (g : ((slot : Slot) → Value slot) → ℝ≥0∞) :
    ∑ other, ∑ v₁ : Value s₁, ∑ v₂ : Value s₂,
        g (Function.update (Function.update other s₁ v₁) s₂ v₂) =
      Fintype.card (Value s₁) * (Fintype.card (Value s₂) * ∑ other, g other) := by
  rw [sum_sum_update s₁ (fun other' ↦ ∑ v₂ : Value s₂, g (Function.update other' s₂ v₂)),
    sum_sum_update s₂ g]

/-- **Counting along a pair of undisclosed coordinates.** For distinct `s₁ s₂ ∉ disclosed` and
sets `G other` of value pairs not depending on either coordinate, the families agreeing with
`values` on `disclosed` whose pair of coordinates lies in `G` are a
`(|Value s₁| · |Value s₂|)`-th of the weighted count `∑ |G other|`. -/
theorem card_mul_sum_agreeOn_mem₂ (disclosed : Finset Slot)
    (values : (slot : Slot) → Value slot) {s₁ s₂ : Slot} (h₁ : s₁ ∉ disclosed)
    (h₂ : s₂ ∉ disclosed) (hne : s₁ ≠ s₂)
    (G : ((slot : Slot) → Value slot) → Finset (Value s₁ × Value s₂))
    (hG₁ : ∀ other v, G (Function.update other s₁ v) = G other)
    (hG₂ : ∀ other v, G (Function.update other s₂ v) = G other) :
    (Fintype.card (Value s₁) : ℝ≥0∞) * ((Fintype.card (Value s₂) : ℝ≥0∞) *
        ∑ other, (if AgreeOn disclosed values other ∧ (other s₁, other s₂) ∈ G other then 1
          else 0)) =
      ∑ other, if AgreeOn disclosed values other then ((G other).card : ℝ≥0∞) else 0 := by
  rw [← sum_sum_update₂ s₁ s₂]
  refine Finset.sum_congr rfl fun other _ ↦ ?_
  have hpair : ∀ (v₁ : Value s₁) (v₂ : Value s₂),
      ((Function.update (Function.update other s₁ v₁) s₂ v₂) s₁,
        (Function.update (Function.update other s₁ v₁) s₂ v₂) s₂) = (v₁, v₂) := by
    intro v₁ v₂
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self]
  simp only [agreeOn_update_iff h₂, agreeOn_update_iff h₁, hG₂, hG₁, hpair]
  by_cases h : AgreeOn disclosed values other
  · simp only [h, true_and, ↓reduceIte]
    rw [← Fintype.sum_prod_type' (f := fun v₁ v₂ ↦ if (v₁, v₂) ∈ G other then (1 : ℝ≥0∞)
      else 0)]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · simp [h]

/-- **The count of a family of single and pair sources.** As `sum_agreeOn_and_le`, with the
sources being single undisclosed coordinates, with their value in `F`, or pairs of distinct
undisclosed coordinates, with their value pair in `G`; `κ` bounds the two weighted counts
together. -/
theorem sum_agreeOn_and_le₂ [∀ slot, Nonempty (Value slot)] (disclosed : Finset Slot)
    (values : (slot : Slot) → Value slot) (P : ((slot : Slot) → Value slot) → Prop)
    [DecidablePred P] (sources : Finset Slot)
    (F : (slot : Slot) → ((slot : Slot) → Value slot) → Finset (Value slot))
    (hF : ∀ slot other value, F slot (Function.update other slot value) = F slot other)
    (pairs : Finset (Slot × Slot))
    (G : (pair : Slot × Slot) → ((slot : Slot) → Value slot) →
      Finset (Value pair.1 × Value pair.2))
    (hG₁ : ∀ pair other value, G pair (Function.update other pair.1 value) = G pair other)
    (hG₂ : ∀ pair other value, G pair (Function.update other pair.2 value) = G pair other)
    (hP : ∀ other, P other →
      (∃ slot ∈ sources, slot ∉ disclosed ∧ other slot ∈ F slot other) ∨
      ∃ pair ∈ pairs, pair.1 ≠ pair.2 ∧ pair.1 ∉ disclosed ∧ pair.2 ∉ disclosed ∧
        (other pair.1, other pair.2) ∈ G pair other)
    (κ : ℝ≥0∞)
    (hκ : ∀ other, ∑ slot ∈ sources,
        ((F slot other).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ +
      ∑ pair ∈ pairs, ((G pair other).card : ℝ≥0∞) *
        ((Fintype.card (Value pair.1) : ℝ≥0∞) * (Fintype.card (Value pair.2) : ℝ≥0∞))⁻¹ ≤ κ) :
    ∑ other, (if AgreeOn disclosed values other ∧ P other then (1 : ℝ≥0∞) else 0) ≤
      κ * ∑ other, if AgreeOn disclosed values other then 1 else 0 := by
  classical
  set singles := sources.filter (· ∉ disclosed) with hsingles
  set goodPairs := pairs.filter fun pair ↦ pair.1 ≠ pair.2 ∧ pair.1 ∉ disclosed ∧
    pair.2 ∉ disclosed with hgoodPairs
  calc ∑ other, (if AgreeOn disclosed values other ∧ P other then (1 : ℝ≥0∞) else 0)
      ≤ ∑ other, (∑ slot ∈ singles,
            (if AgreeOn disclosed values other ∧ other slot ∈ F slot other then 1 else 0) +
          ∑ pair ∈ goodPairs, (if AgreeOn disclosed values other ∧
            (other pair.1, other pair.2) ∈ G pair other then 1 else 0)) := by
        refine Finset.sum_le_sum fun other _ ↦ ?_
        split_ifs with h
        · rcases hP other h.2 with ⟨slot, hslot, hundisclosed, hmem⟩ |
            ⟨pair, hpair, hne, hu₁, hu₂, hmem⟩
          · refine le_add_right (le_trans ?_ (Finset.single_le_sum
              (f := fun slot ↦ if AgreeOn disclosed values other ∧ other slot ∈ F slot other
                then (1 : ℝ≥0∞) else 0)
              (fun _ _ ↦ by simp) (Finset.mem_filter.mpr ⟨hslot, hundisclosed⟩)))
            simp [h.1, hmem]
          · refine le_add_left (le_trans ?_ (Finset.single_le_sum
              (f := fun pair ↦ if AgreeOn disclosed values other ∧
                (other pair.1, other pair.2) ∈ G pair other then (1 : ℝ≥0∞) else 0)
              (fun _ _ ↦ by simp) (Finset.mem_filter.mpr ⟨hpair, hne, hu₁, hu₂⟩)))
            simp [h.1, hmem]
        · simp
    _ = ∑ slot ∈ singles, ∑ other,
            (if AgreeOn disclosed values other ∧ other slot ∈ F slot other then 1 else 0) +
          ∑ pair ∈ goodPairs, ∑ other, (if AgreeOn disclosed values other ∧
            (other pair.1, other pair.2) ∈ G pair other then 1 else 0) := by
        rw [Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
    _ = ∑ slot ∈ singles, (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ *
            ∑ other, (if AgreeOn disclosed values other then ((F slot other).card : ℝ≥0∞)
              else 0) +
          ∑ pair ∈ goodPairs,
            ((Fintype.card (Value pair.1) : ℝ≥0∞) * (Fintype.card (Value pair.2) : ℝ≥0∞))⁻¹ *
              ∑ other, (if AgreeOn disclosed values other then ((G pair other).card : ℝ≥0∞)
                else 0) := by
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun slot hslot ↦ ?_)
          (Finset.sum_congr rfl fun pair hpair ↦ ?_)
        · rw [← card_mul_sum_agreeOn_mem disclosed values (Finset.mem_filter.mp hslot).2 (F slot)
            (hF slot), ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _),
            one_mul]
        · obtain ⟨-, hne, hu₁, hu₂⟩ := Finset.mem_filter.mp hpair
          rw [← card_mul_sum_agreeOn_mem₂ disclosed values hu₁ hu₂ hne (G pair) (hG₁ pair)
            (hG₂ pair), ← mul_assoc (Fintype.card (Value pair.1) : ℝ≥0∞), ← mul_assoc,
            ENNReal.inv_mul_cancel (mul_ne_zero (by simp) (by simp))
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)), one_mul]
    _ = ∑ other, if AgreeOn disclosed values other then
          (∑ slot ∈ singles,
            ((F slot other).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ +
          ∑ pair ∈ goodPairs, ((G pair other).card : ℝ≥0∞) *
            ((Fintype.card (Value pair.1) : ℝ≥0∞) * (Fintype.card (Value pair.2) : ℝ≥0∞))⁻¹)
          else 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_comm (s := goodPairs), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun other _ ↦ ?_
        by_cases h : AgreeOn disclosed values other
        · simp only [h, ↓reduceIte]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
            (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
        · simp [h]
    _ ≤ ∑ other, if AgreeOn disclosed values other then κ else 0 := by
        refine Finset.sum_le_sum fun other _ ↦ ?_
        split_ifs
        · refine le_trans (add_le_add
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))) (hκ other)
        · exact le_rfl
    _ = κ * ∑ other, if AgreeOn disclosed values other then 1 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun other _ ↦ ?_
        split_ifs <;> simp

end coordinates

/-! ## The adaptive view lemma with pair sources -/

section view

/-- **The pointwise count with pair sources**, as `sum_agreeOn_diagonalMass_le`. -/
theorem sum_agreeOn_diagonalMass_le₂ {Slot : Type} [Fintype Slot] [DecidableEq Slot]
    {Value : Slot → Type} [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]
    [∀ slot, Nonempty (Value slot)] {α : Type} [Fintype α] (label : α → Finset Slot)
    (disclosed : Finset Slot) (values : (slot : Slot) → Value slot)
    (C : ((slot : Slot) → Value slot) → Set α) (sources : α → Finset Slot)
    (F : α → (slot : Slot) → ((slot : Slot) → Value slot) → Finset (Value slot))
    (hF : ∀ a slot other value, F a slot (Function.update other slot value) = F a slot other)
    (pairs : α → Finset (Slot × Slot))
    (G : α → (pair : Slot × Slot) → ((slot : Slot) → Value slot) →
      Finset (Value pair.1 × Value pair.2))
    (hG₁ : ∀ a pair other value, G a pair (Function.update other pair.1 value) = G a pair other)
    (hG₂ : ∀ a pair other value, G a pair (Function.update other pair.2 value) = G a pair other)
    (hsource : ∀ other a, a ∈ C other →
      (∃ slot ∈ sources a, slot ∉ label a ∧ other slot ∈ F a slot other) ∨
      ∃ pair ∈ pairs a, pair.1 ≠ pair.2 ∧ pair.1 ∉ label a ∧ pair.2 ∉ label a ∧
        (other pair.1, other pair.2) ∈ G a pair other)
    (κ : ℝ≥0∞)
    (hκ : ∀ a other, ∑ slot ∈ sources a,
        ((F a slot other).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ +
      ∑ pair ∈ pairs a, ((G a pair other).card : ℝ≥0∞) *
        ((Fintype.card (Value pair.1) : ℝ≥0∞) * (Fintype.card (Value pair.2) : ℝ≥0∞))⁻¹ ≤ κ)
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
                refine sum_agreeOn_and_le₂ disclosed values (fun other ↦ a ∈ C other)
                  (sources a) (F a) (hF a) (pairs a) (G a) (hG₁ a) (hG₂ a)
                  (fun other hmem ↦ ?_) κ (hκ a)
                rcases hsource other a hmem with ⟨slot, hslot, hu, hv⟩ |
                  ⟨pair, hpair, hne, hu₁, hu₂, hv⟩
                · exact Or.inl ⟨slot, hslot, ha ▸ hu, hv⟩
                · exact Or.inr ⟨pair, hpair, hne, ha ▸ hu₁, ha ▸ hu₂, hv⟩
            _ = _ := by ring
        · rw [Set.indicator_of_notMem (show a ∉ {a | label a = disclosed} from ha), mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun other _ ↦ ?_)
          split_ifs
          · exact Set.indicator_of_notMem
              (fun h : a ∈ C other ∩ {a | label a = disclosed} ↦ ha h.2) _
          · rfl

variable {Slot : Type} [Fintype Slot] [DecidableEq Slot] {Value : Slot → Type}
  [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]
  {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- The label count with pair sources, as `sum_queryWeight_label_le`. -/
theorem sum_queryWeight_label_le₂ [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ) (charged : spec.Port → Prop)
    (hlazy : LazilySampledOn R I charged disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values port, ¬ charged port → C values port = ∅)
    (sources : ∀ port, spec.In port × R.D → Finset Slot)
    (F : ∀ port, spec.In port × R.D → (slot : Slot) → ((slot : Slot) → Value slot) →
      Finset (Value slot))
    (hF : ∀ port p slot values value,
      F port p slot (Function.update values slot value) = F port p slot values)
    (pairs : ∀ port, spec.In port × R.D → Finset (Slot × Slot))
    (G : ∀ port, spec.In port × R.D → (pair : Slot × Slot) → ((slot : Slot) → Value slot) →
      Finset (Value pair.1 × Value pair.2))
    (hG₁ : ∀ port p pair values value,
      G port p pair (Function.update values pair.1 value) = G port p pair values)
    (hG₂ : ∀ port p pair values value,
      G port p pair (Function.update values pair.2 value) = G port p pair values)
    (hsource : ∀ values port p, p ∈ C values port →
      (∃ slot ∈ sources port p, slot ∉ disclosedOf p.2 ∧ values slot ∈ F port p slot values) ∨
      ∃ pair ∈ pairs port p, pair.1 ≠ pair.2 ∧ pair.1 ∉ disclosedOf p.2 ∧
        pair.2 ∉ disclosedOf p.2 ∧ (values pair.1, values pair.2) ∈ G port p pair values)
    (κ : ℝ≥0∞)
    (hκ : ∀ port p values, ∑ slot ∈ sources port p,
        ((F port p slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ +
      ∑ pair ∈ pairs port p, ((G port p pair values).card : ℝ≥0∞) *
        ((Fintype.card (Value pair.1) : ℝ≥0∞) * (Fintype.card (Value pair.2) : ℝ≥0∞))⁻¹ ≤ κ)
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
          fun port hport ↦ by rw [hC other port hport, Set.empty_inter]).symm
      · simp only [h, ↓reduceIte]
        exact (queryWeight_zero_weight R I (x values) (ρ values) j).symm
    simp only [hstep]
    rw [← queryWeight_fintype_sum, ← R.queryWeight_const_mul]
    refine R.queryWeight_mono I (fun port σ _ ↦ ?_) (x values) (hρ values) j
    have h := sum_agreeOn_diagonalMass_le₂ (fun p : spec.In port × R.D ↦ disclosedOf p.2)
      disclosed values (fun other ↦ C other port) (sources port) (F port) (hF port)
      (pairs port) (G port) (hG₁ port) (hG₂ port)
      (fun other p hp ↦ hsource other port p hp) κ (fun p other ↦ hκ port p other) σ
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

/-- **The adaptive view lemma with pair sources.** As `sum_queryWeight_adaptive_le`, every
charged input state naming an undisclosed source coordinate, or a pair of distinct undisclosed
source coordinates, whose values lie in a set not depending on them. -/
theorem sum_queryWeight_adaptive_le₂ [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ) (charged : spec.Port → Prop)
    (hlazy : LazilySampledOn R I charged disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values port, ¬ charged port → C values port = ∅)
    (sources : ∀ port, spec.In port × R.D → Finset Slot)
    (F : ∀ port, spec.In port × R.D → (slot : Slot) → ((slot : Slot) → Value slot) →
      Finset (Value slot))
    (hF : ∀ port p slot values value,
      F port p slot (Function.update values slot value) = F port p slot values)
    (pairs : ∀ port, spec.In port × R.D → Finset (Slot × Slot))
    (G : ∀ port, spec.In port × R.D → (pair : Slot × Slot) → ((slot : Slot) → Value slot) →
      Finset (Value pair.1 × Value pair.2))
    (hG₁ : ∀ port p pair values value,
      G port p pair (Function.update values pair.1 value) = G port p pair values)
    (hG₂ : ∀ port p pair values value,
      G port p pair (Function.update values pair.2 value) = G port p pair values)
    (hsource : ∀ values port p, p ∈ C values port →
      (∃ slot ∈ sources port p, slot ∉ disclosedOf p.2 ∧ values slot ∈ F port p slot values) ∨
      ∃ pair ∈ pairs port p, pair.1 ≠ pair.2 ∧ pair.1 ∉ disclosedOf p.2 ∧
        pair.2 ∉ disclosedOf p.2 ∧ (values pair.1, values pair.2) ∈ G port p pair values)
    (κ : ℝ≥0∞)
    (hκ : ∀ port p values, ∑ slot ∈ sources port p,
        ((F port p slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ +
      ∑ pair ∈ pairs port p, ((G port p pair values).card : ℝ≥0∞) *
        ((Fintype.card (Value pair.1) : ℝ≥0∞) * (Fintype.card (Value pair.2) : ℝ≥0∞))⁻¹ ≤ κ) :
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
    fun disclosed ↦ sum_queryWeight_label_le₂ R I disclosedOf x ρ hρ j charged hlazy C hC
      sources F hF pairs G hG₁ hG₂ hsource κ hκ disclosed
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

end view

end leanSphincs.Quantum
