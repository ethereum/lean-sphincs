module

public import Quantum.HiddenView

@[expose] public section

/-!
# The adaptive view lemma: hidden values disclosed during the run

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), the adaptive part of the view lemma. The
view lemma of `Quantum/HiddenView.lean` bounds the hidden mass of a call when the whole run is a
function of the public part of the table. The honest values a signature discloses (the chain
values, the tree and FORS nodes, the encodings at the published counters) are hidden only until
disclosed, and which values are disclosed depends on the run. This file bounds the masses at
cells naming a value not yet disclosed, generically.

* **Hidden values and disclosures.** The hidden values are a family
  `values : (slot : Slot) → Value slot` of independent uniform coordinates; the register carries
  a classical label `disclosedOf : R.D → Finset Slot`, the coordinates disclosed so far.
  `AgreeOn disclosed values values'`: two families agree on the disclosed coordinates.
* **Counting along an undisclosed coordinate** (`card_mul_sum_agreeOn_mem`,
  `sum_agreeOn_and_le`): among the families agreeing with `values` on `disclosed`, those whose
  undisclosed coordinate `slot` lies in a set `F` not depending on that coordinate are an
  `|F| / |Value slot|` fraction.
* **The lazy-sampling property** (`LazilySampled`, `LazilySampledOn` for the weights vanishing
  outside a set of charged ports): the input of the `j`-th call of the run of `x values` from
  `ρ values`, restricted to the register states labelled `disclosed`, depends on the hidden
  values only through their disclosed coordinates (the diagonal masses of sets of such states
  agree for families agreeing on `disclosed`). `LazilySampledFor Admissible` asks it for a class
  of families of sets, for instance families whose sets at the leaving ports look at the runtime
  state alone.
* **The adaptive view lemma** (`sum_queryWeight_label_le` at one label,
  `sum_queryWeight_adaptive_le` summed over the labels): under the lazy-sampling property, if
  every input state `p` of the charged set `C values port` names a source `slot ∈ sources port p`
  that is undisclosed in `p` and whose hidden value lies in a set `F port p slot values` not
  depending on that coordinate, then the masses of `C values` at the `j`-th call add up over the
  hidden values to at most `κ` times the traces, where `κ` bounds
  `∑_slot |F port p slot values| / |Value slot|`. The forms `…_of_admissible` take the property
  for a class of families containing the restrictions of `C values` to every label.
  `avg_le_of_sum_le` turns such sums into
  averages over a table reparametrized into public data and hidden values.
* **The hardwired runtime** (`hiddenSet`, `hiddenMass_eq_diagonalMass`,
  `sum_queryWeight_hiddenMass_adaptive_le`): the hidden masses of `Quantum/HiddenHybrid.lean`
  are the diagonal masses of the sets `hiddenSet`, the program ports carrying none, so the
  adaptive view lemma applies to the hidden masses of the programmed runtime with the lazy-sampling
  property asked of the sponge and read ports only.

**Status.** Generic bounds on average hidden masses under adaptive disclosures; the
lazy-sampling property of leanSphincs's hardwired game is a later part, and no security theorem
is proved here.
-/

open Matrix Finset
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Hidden values agreeing on the disclosed coordinates -/

section coordinates

variable {Slot : Type} [Fintype Slot] [DecidableEq Slot] {Value : Slot → Type}
  [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]

/-- Two families of hidden values agree on the coordinates `disclosed`. -/
def AgreeOn (disclosed : Finset Slot) (values values' : (slot : Slot) → Value slot) : Prop :=
  ∀ slot ∈ disclosed, values slot = values' slot

instance (disclosed : Finset Slot) (values values' : (slot : Slot) → Value slot) :
    Decidable (AgreeOn disclosed values values') := by
  unfold AgreeOn
  infer_instance

omit [Fintype Slot] [DecidableEq Slot] [∀ slot, Fintype (Value slot)]
  [∀ slot, DecidableEq (Value slot)] in
theorem AgreeOn.symm {disclosed : Finset Slot} {values values' : (slot : Slot) → Value slot}
    (h : AgreeOn disclosed values values') : AgreeOn disclosed values' values :=
  fun slot hslot ↦ (h slot hslot).symm

omit [Fintype Slot] [DecidableEq Slot] [∀ slot, Fintype (Value slot)]
  [∀ slot, DecidableEq (Value slot)] in
theorem agreeOn_refl (disclosed : Finset Slot) (values : (slot : Slot) → Value slot) :
    AgreeOn disclosed values values :=
  fun _ _ ↦ rfl

omit [Fintype Slot] [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)] in
/-- Updating an undisclosed coordinate does not change agreement on the disclosed ones. -/
theorem agreeOn_update_iff {disclosed : Finset Slot} {slot : Slot} (hslot : slot ∉ disclosed)
    (values other : (slot : Slot) → Value slot) (value : Value slot) :
    AgreeOn disclosed values (Function.update other slot value) ↔
      AgreeOn disclosed values other := by
  unfold AgreeOn
  refine forall₂_congr fun slot' hslot' ↦ ?_
  have hne : slot' ≠ slot := by
    rintro rfl
    exact hslot hslot'
  rw [Function.update_of_ne hne]

omit [∀ slot, DecidableEq (Value slot)] in
/-- Updating one coordinate in every way covers every family `|Value slot|` times. -/
theorem sum_sum_update (slot : Slot) (g : ((slot : Slot) → Value slot) → ℝ≥0∞) :
    ∑ other, ∑ value : Value slot, g (Function.update other slot value) =
      Fintype.card (Value slot) * ∑ other, g other := by
  have hupdate : ∀ (value₀ : Value slot) (rest : ∀ slot' : {slot' // slot' ≠ slot}, Value slot')
      (value : Value slot),
      Function.update ((Equiv.piSplitAt slot Value).symm (value₀, rest)) slot value =
        (Equiv.piSplitAt slot Value).symm (value, rest) := by
    intro value₀ rest value
    funext slot'
    by_cases hslot' : slot' = slot
    · subst hslot'
      simp [Equiv.piSplitAt_symm_apply]
    · simp [Equiv.piSplitAt_symm_apply, hslot']
  conv_lhs => rw [← (Equiv.piSplitAt slot Value).symm.sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [← (Equiv.piSplitAt slot Value).symm.sum_comp, Fintype.sum_prod_type]
  simp only [hupdate, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_comm]

/-- **Counting along one undisclosed coordinate.** For `slot ∉ disclosed` and sets `F other`
not depending on the coordinate `slot`, the families agreeing with `values` on `disclosed` whose
coordinate `slot` lies in `F` are a `|Value slot|`-th of the weighted count `∑ |F other|`. -/
theorem card_mul_sum_agreeOn_mem (disclosed : Finset Slot)
    (values : (slot : Slot) → Value slot) {slot : Slot} (hslot : slot ∉ disclosed)
    (F : ((slot : Slot) → Value slot) → Finset (Value slot))
    (hF : ∀ other value, F (Function.update other slot value) = F other) :
    (Fintype.card (Value slot) : ℝ≥0∞) *
        ∑ other, (if AgreeOn disclosed values other ∧ other slot ∈ F other then 1 else 0) =
      ∑ other, if AgreeOn disclosed values other then ((F other).card : ℝ≥0∞) else 0 := by
  rw [← sum_sum_update slot]
  refine Finset.sum_congr rfl fun other _ ↦ ?_
  simp only [agreeOn_update_iff hslot, Function.update_self, hF]
  by_cases h : AgreeOn disclosed values other
  · simp [h]
  · simp [h]

/-- The number of families agreeing with `values` on `disclosed` does not depend on `values`. -/
theorem sum_agreeOn_eq (disclosed : Finset Slot) (values values₀ : (slot : Slot) → Value slot) :
    ∑ other, (if AgreeOn disclosed values other then (1 : ℝ≥0∞) else 0) =
      ∑ other, if AgreeOn disclosed values₀ other then 1 else 0 := by
  let swap : ((slot : Slot) → Value slot) ≃ ((slot : Slot) → Value slot) :=
    Equiv.piCongrRight fun slot ↦
      if slot ∈ disclosed then Equiv.swap (values slot) (values₀ slot) else Equiv.refl _
  refine Fintype.sum_equiv swap _ _ fun other ↦ ?_
  have h : AgreeOn disclosed values other ↔ AgreeOn disclosed values₀ (swap other) := by
    unfold AgreeOn
    refine forall₂_congr fun slot hslot ↦ ?_
    have hswap : swap other slot = Equiv.swap (values slot) (values₀ slot) (other slot) := by
      simp [swap, hslot]
    rw [hswap, eq_comm (a := values₀ slot), Equiv.swap_apply_eq_iff, Equiv.swap_apply_right,
      eq_comm]
  simp only [h]

/-- **The count of a family of sources.** If every family `other` with `P other` has an
undisclosed source `slot ∈ sources` whose value lies in `F slot other` (not depending on the
coordinate `slot`), the families agreeing with `values` on `disclosed` with `P` are at most `κ`
times all those agreeing with `values` on `disclosed`, where `κ` bounds
`∑_slot |F slot other| / |Value slot|`. -/
theorem sum_agreeOn_and_le [∀ slot, Nonempty (Value slot)] (disclosed : Finset Slot)
    (values : (slot : Slot) → Value slot) (P : ((slot : Slot) → Value slot) → Prop)
    [DecidablePred P] (sources : Finset Slot)
    (F : (slot : Slot) → ((slot : Slot) → Value slot) → Finset (Value slot))
    (hF : ∀ slot other value, F slot (Function.update other slot value) = F slot other)
    (hP : ∀ other, P other → ∃ slot ∈ sources, slot ∉ disclosed ∧ other slot ∈ F slot other)
    (κ : ℝ≥0∞)
    (hκ : ∀ other, ∑ slot ∈ sources,
      ((F slot other).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ other, (if AgreeOn disclosed values other ∧ P other then (1 : ℝ≥0∞) else 0) ≤
      κ * ∑ other, if AgreeOn disclosed values other then 1 else 0 := by
  calc ∑ other, (if AgreeOn disclosed values other ∧ P other then (1 : ℝ≥0∞) else 0)
      ≤ ∑ other, ∑ slot ∈ sources.filter (· ∉ disclosed),
          (if AgreeOn disclosed values other ∧ other slot ∈ F slot other then 1 else 0) := by
        refine Finset.sum_le_sum fun other _ ↦ ?_
        split_ifs with h
        · obtain ⟨slot, hslot, hundisclosed, hmem⟩ := hP other h.2
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun slot ↦ if AgreeOn disclosed values other ∧ other slot ∈ F slot other
              then (1 : ℝ≥0∞) else 0)
            (fun _ _ ↦ by simp) (Finset.mem_filter.mpr ⟨hslot, hundisclosed⟩))
          simp [h.1, hmem]
        · simp
    _ = ∑ slot ∈ sources.filter (· ∉ disclosed), ∑ other,
          (if AgreeOn disclosed values other ∧ other slot ∈ F slot other then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ slot ∈ sources.filter (· ∉ disclosed), (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ *
          ∑ other, (if AgreeOn disclosed values other then ((F slot other).card : ℝ≥0∞)
            else 0) := by
        refine Finset.sum_congr rfl fun slot hslot ↦ ?_
        rw [← card_mul_sum_agreeOn_mem disclosed values (Finset.mem_filter.mp hslot).2 (F slot)
          (hF slot), ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _),
          one_mul]
    _ = ∑ other, ∑ slot ∈ sources.filter (· ∉ disclosed),
          (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ *
            (if AgreeOn disclosed values other then ((F slot other).card : ℝ≥0∞) else 0) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ other, if AgreeOn disclosed values other then ∑ slot ∈ sources.filter (· ∉ disclosed),
          ((F slot other).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ else 0 := by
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

end coordinates

/-! ## The adaptive view lemma -/

section view

/-- A diagonal mass splits along a labelling of the basis states. -/
theorem diagonalMass_eq_sum_label {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (label : α → β) (C : Set α) (σ : Matrix α α ℂ) :
    diagonalMass C σ = ∑ b, diagonalMass (C ∩ {a | label a = b}) σ := by
  simp only [diagonalMass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (label a) (fun b _ hb ↦ Set.indicator_of_notMem
    (fun h : a ∈ C ∩ {a' | label a' = b} ↦ hb h.2.symm) _) (by simp)]
  by_cases ha : a ∈ C
  · rw [Set.indicator_of_mem ha,
      Set.indicator_of_mem (show a ∈ C ∩ {a' | label a' = label a} from ⟨ha, rfl⟩)]
  · rw [Set.indicator_of_notMem ha,
      Set.indicator_of_notMem fun h : a ∈ C ∩ {a' | label a' = label a} ↦ ha h.1]

/-- **The pointwise count.** On a finite set of labelled basis states, if every state
`a ∈ C other` names an undisclosed source with its value in `F a slot other`, the masses of the
states of `C other` labelled `disclosed`, over the families `other` agreeing with `values` on
`disclosed`, add up to at most `κ` times their number times the mass of all states labelled
`disclosed`. -/
theorem sum_agreeOn_diagonalMass_le {Slot : Type} [Fintype Slot] [DecidableEq Slot]
    {Value : Slot → Type} [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]
    [∀ slot, Nonempty (Value slot)] {α : Type} [Fintype α] (label : α → Finset Slot)
    (disclosed : Finset Slot) (values : (slot : Slot) → Value slot)
    (C : ((slot : Slot) → Value slot) → Set α) (sources : α → Finset Slot)
    (F : α → (slot : Slot) → ((slot : Slot) → Value slot) → Finset (Value slot))
    (hF : ∀ a slot other value, F a slot (Function.update other slot value) = F a slot other)
    (hsource : ∀ other a, a ∈ C other →
      ∃ slot ∈ sources a, slot ∉ label a ∧ other slot ∈ F a slot other) (κ : ℝ≥0∞)
    (hκ : ∀ a other, ∑ slot ∈ sources a,
      ((F a slot other).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ)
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
                exact sum_agreeOn_and_le disclosed values (fun other ↦ a ∈ C other) (sources a)
                  (F a) (hF a)
                  (fun other hmem ↦ by
                    obtain ⟨slot, hslot, hundisclosed, hvalue⟩ := hsource other a hmem
                    exact ⟨slot, hslot, ha ▸ hundisclosed, hvalue⟩) κ (hκ a)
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

/-- Weights of a finite sum of weights. -/
theorem queryWeight_fintype_sum {ι : Type*} [Fintype ι]
    (w : ι → ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (x : QuantumComp L spec W A) (ρ : Matrix (A × R.D) (A × R.D) ℂ) (j : ℕ) :
    R.queryWeight I (fun port σ ↦ ∑ c, w c port σ) x ρ j = ∑ c, R.queryWeight I (w c) x ρ j := by
  have h := R.tsum_queryWeight I w x ρ j
  simp only [tsum_fintype] at h
  exact h.symm

/-- The zero weight. -/
theorem queryWeight_zero_weight (x : QuantumComp L spec W A) (ρ : Matrix (A × R.D) (A × R.D) ℂ)
    (j : ℕ) : R.queryWeight I (fun _ _ ↦ 0) x ρ j = 0 := by
  have h := R.queryWeight_const_mul I 0 (w := fun _ _ ↦ 0) x ρ j
  simpa using h

/-- **The lazy-sampling property.** The input of the `j`-th call of the run of `x values` from
`ρ values`, restricted to the register states labelled `disclosed`, depends on the hidden values
only through their coordinates in `disclosed`: the diagonal masses of sets of states labelled
`disclosed` agree for families agreeing on `disclosed`. -/
def LazilySampled (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ) (j : ℕ) : Prop :=
  ∀ (disclosed : Finset Slot) (values values' : (slot : Slot) → Value slot),
    AgreeOn disclosed values values' →
      ∀ C : ∀ port, Set (spec.In port × R.D), (∀ port p, p ∈ C port → disclosedOf p.2 = disclosed) →
        R.queryWeight I (fun port ↦ diagonalMass (C port)) (x values) (ρ values) j =
          R.queryWeight I (fun port ↦ diagonalMass (C port)) (x values') (ρ values') j

/-- **The lazy-sampling property on the charged ports**: `LazilySampled` for the weights that
vanish on the ports outside `charged`. -/
def LazilySampledOn (charged : spec.Port → Prop) (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ) (j : ℕ) : Prop :=
  ∀ (disclosed : Finset Slot) (values values' : (slot : Slot) → Value slot),
    AgreeOn disclosed values values' →
      ∀ C : ∀ port, Set (spec.In port × R.D), (∀ port p, p ∈ C port → disclosedOf p.2 = disclosed) →
        (∀ port, ¬ charged port → C port = ∅) →
          R.queryWeight I (fun port ↦ diagonalMass (C port)) (x values) (ρ values) j =
            R.queryWeight I (fun port ↦ diagonalMass (C port)) (x values') (ρ values') j

omit [Fintype Slot] [DecidableEq Slot] [∀ slot, Fintype (Value slot)]
  [∀ slot, DecidableEq (Value slot)] in
variable {R I} in
/-- The lazy-sampling property gives it on every set of charged ports. -/
theorem LazilySampled.lazilySampledOn {disclosedOf : R.D → Finset Slot}
    {x : ((slot : Slot) → Value slot) → QuantumComp L spec W A}
    {ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ} {j : ℕ}
    (h : LazilySampled R I disclosedOf x ρ j) (charged : spec.Port → Prop) :
    LazilySampledOn R I charged disclosedOf x ρ j :=
  fun disclosed values values' hagree C hC _ ↦ h disclosed values values' hagree C hC

/-- **The lazy-sampling property for a class of weights**: `LazilySampled` for the families of
sets `C` in the class `Admissible`. `LazilySampledOn charged` is the class of families empty on
the ports outside `charged` (`LazilySampledOn.lazilySampledFor`); a class of families whose sets
at the leaving ports look at the runtime state alone allows weights at the calls that disclose
the hidden values. -/
def LazilySampledFor (Admissible : (∀ port, Set (spec.In port × R.D)) → Prop)
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ) (j : ℕ) : Prop :=
  ∀ (disclosed : Finset Slot) (values values' : (slot : Slot) → Value slot),
    AgreeOn disclosed values values' →
      ∀ C : ∀ port, Set (spec.In port × R.D), (∀ port p, p ∈ C port → disclosedOf p.2 = disclosed) →
        Admissible C →
          R.queryWeight I (fun port ↦ diagonalMass (C port)) (x values) (ρ values) j =
            R.queryWeight I (fun port ↦ diagonalMass (C port)) (x values') (ρ values') j

omit [Fintype Slot] [DecidableEq Slot] [∀ slot, Fintype (Value slot)]
  [∀ slot, DecidableEq (Value slot)] in
variable {R I} in
/-- The lazy-sampling property on the charged ports is the property for the families empty on
the other ports. -/
theorem LazilySampledOn.lazilySampledFor {charged : spec.Port → Prop}
    {disclosedOf : R.D → Finset Slot}
    {x : ((slot : Slot) → Value slot) → QuantumComp L spec W A}
    {ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ} {j : ℕ}
    (h : LazilySampledOn R I charged disclosedOf x ρ j) :
    LazilySampledFor R I (fun C ↦ ∀ port, ¬ charged port → C port = ∅) disclosedOf x ρ j :=
  h

/-- **The view lemma at one label, for a class of weights.** Under the lazy-sampling property for
a class of weights containing the restrictions of `C values` to every label, the masses at the
states labelled `disclosed` of the sets `C values`, summed over the hidden values, are at most `κ`
times the masses of all states labelled `disclosed`. -/
theorem sum_queryWeight_label_le_of_admissible [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ)
    (Admissible : (∀ port, Set (spec.In port × R.D)) → Prop)
    (hlazy : LazilySampledFor R I Admissible disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values disclosed,
      Admissible fun port ↦ C values port ∩ {p | disclosedOf p.2 = disclosed})
    (sources : ∀ port, spec.In port × R.D → Finset Slot)
    (F : ∀ port, spec.In port × R.D → (slot : Slot) → ((slot : Slot) → Value slot) →
      Finset (Value slot))
    (hF : ∀ port p slot values value,
      F port p slot (Function.update values slot value) = F port p slot values)
    (hsource : ∀ values port p, p ∈ C values port →
      ∃ slot ∈ sources port p, slot ∉ disclosedOf p.2 ∧ values slot ∈ F port p slot values)
    (κ : ℝ≥0∞)
    (hκ : ∀ port p values, ∑ slot ∈ sources port p,
      ((F port p slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ)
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
    have h := sum_agreeOn_diagonalMass_le (fun p : spec.In port × R.D ↦ disclosedOf p.2)
      disclosed values (fun other ↦ C other port) (sources port) (F port) (hF port)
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

/-- **The adaptive view lemma, for a class of weights.** Under the lazy-sampling property for a
class of weights containing the restrictions of `C values` to every label, let every input state
`p ∈ C values port` of a call name a source `slot ∈ sources port p` not disclosed in `p`,
whose hidden value lies in `F port p slot values`, a set not depending on the coordinate `slot`.
Then the masses of `C values` at the `j`-th call add up, over the hidden values, to at most `κ`
times the traces, where `κ` bounds `∑_slot |F port p slot values| / |Value slot|`. -/
theorem sum_queryWeight_adaptive_le_of_admissible [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ)
    (Admissible : (∀ port, Set (spec.In port × R.D)) → Prop)
    (hlazy : LazilySampledFor R I Admissible disclosedOf x ρ j)
    (C : ((slot : Slot) → Value slot) → ∀ port, Set (spec.In port × R.D))
    (hC : ∀ values disclosed,
      Admissible fun port ↦ C values port ∩ {p | disclosedOf p.2 = disclosed})
    (sources : ∀ port, spec.In port × R.D → Finset Slot)
    (F : ∀ port, spec.In port × R.D → (slot : Slot) → ((slot : Slot) → Value slot) →
      Finset (Value slot))
    (hF : ∀ port p slot values value,
      F port p slot (Function.update values slot value) = F port p slot values)
    (hsource : ∀ values port p, p ∈ C values port →
      ∃ slot ∈ sources port p, slot ∉ disclosedOf p.2 ∧ values slot ∈ F port p slot values)
    (κ : ℝ≥0∞)
    (hκ : ∀ port p values, ∑ slot ∈ sources port p,
      ((F port p slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ) :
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
    fun disclosed ↦ sum_queryWeight_label_le_of_admissible R I disclosedOf x ρ hρ j Admissible hlazy
      C hC sources
      F hF hsource κ hκ disclosed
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

/-- **The view lemma at one label.** The masses at the states labelled `disclosed` of the sets
`C values`, summed over the hidden values, are at most `κ` times the masses of all states
labelled `disclosed`. -/
theorem sum_queryWeight_label_le [∀ slot, Nonempty (Value slot)]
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
    (hsource : ∀ values port p, p ∈ C values port →
      ∃ slot ∈ sources port p, slot ∉ disclosedOf p.2 ∧ values slot ∈ F port p slot values)
    (κ : ℝ≥0∞)
    (hκ : ∀ port p values, ∑ slot ∈ sources port p,
      ((F port p slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ)
    (disclosed : Finset Slot) :
    ∑ values, R.queryWeight I
        (fun port ↦ diagonalMass (C values port ∩ {p | disclosedOf p.2 = disclosed}))
        (x values) (ρ values) j ≤
      κ * ∑ values, R.queryWeight I
        (fun port ↦ diagonalMass {p : spec.In port × R.D | disclosedOf p.2 = disclosed})
        (x values) (ρ values) j :=
  sum_queryWeight_label_le_of_admissible R I disclosedOf x ρ hρ j _ hlazy.lazilySampledFor C
    (fun values _ port hport ↦ show C values port ∩ _ = ∅ by
      rw [hC values port hport, Set.empty_inter]) sources F hF hsource
    κ hκ disclosed

/-- **The adaptive view lemma.** Under the lazy-sampling property, let every input state
`p ∈ C values port` of a charged call name a source `slot ∈ sources port p` not disclosed in `p`,
whose hidden value lies in `F port p slot values`, a set not depending on the coordinate `slot`.
Then the masses of `C values` at the `j`-th call add up, over the hidden values, to at most `κ`
times the traces, where `κ` bounds `∑_slot |F port p slot values| / |Value slot|`. -/
theorem sum_queryWeight_adaptive_le [∀ slot, Nonempty (Value slot)]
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
    (hsource : ∀ values port p, p ∈ C values port →
      ∃ slot ∈ sources port p, slot ∉ disclosedOf p.2 ∧ values slot ∈ F port p slot values)
    (κ : ℝ≥0∞)
    (hκ : ∀ port p values, ∑ slot ∈ sources port p,
      ((F port p slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ values, R.queryWeight I (fun port ↦ diagonalMass (C values port)) (x values) (ρ values) j ≤
      κ * ∑ values, ENNReal.ofReal (ρ values).trace.re :=
  sum_queryWeight_adaptive_le_of_admissible R I disclosedOf x ρ hρ j _ hlazy.lazilySampledFor C
    (fun values _ port hport ↦ show C values port ∩ _ = ∅ by
      rw [hC values port hport, Set.empty_inter]) sources F hF hsource
    κ hκ

end view

/-- **From sums over the hidden values to the average over the tables.** If the uniformly drawn
table is `e : Θ ≃ P × V` (public data and hidden values) and, for every public part, the sum
over the hidden values is at most `κ |V|`, the average over the tables is at most `κ`. -/
theorem avg_le_of_sum_le {Θ P V : Type*} [Fintype Θ] [Fintype P] [Fintype V] (e : Θ ≃ P × V)
    (f : Θ → ℝ≥0∞) (κ : ℝ≥0∞) (h : ∀ p, ∑ v, f (e.symm (p, v)) ≤ κ * Fintype.card V) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ ≤ κ := by
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod,
    Nat.cast_mul]
  by_cases h0 : ((Fintype.card P : ℝ≥0∞) * Fintype.card V) = 0
  · rcases mul_eq_zero.mp h0 with hP | hV
    · have : IsEmpty P := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hP)
      simp
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hV)
      simp
  · calc ((Fintype.card P : ℝ≥0∞) * Fintype.card V)⁻¹ * ∑ p, ∑ v, f (e.symm (p, v))
        ≤ ((Fintype.card P : ℝ≥0∞) * Fintype.card V)⁻¹ * ∑ _p : P, κ * Fintype.card V := by
          gcongr with p
          exact h p
      _ = κ * (((Fintype.card P : ℝ≥0∞) * Fintype.card V)⁻¹ *
            ((Fintype.card P : ℝ≥0∞) * Fintype.card V)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = κ := by
          rw [ENNReal.inv_mul_cancel h0 (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (ENNReal.natCast_ne_top _)), mul_one]

/-! ## The hidden masses of the hardwired runtime -/

section hardwired

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The sets of input states whose diagonal masses are the hidden masses (`hiddenMass`): the
program ports carry none. -/
def hiddenSet (hidden : HiddenCells Rate Capacity) :
    ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      Set ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
  | .inl (.inl .capacityKeyIn) =>
    {p : (Rate × Capacity) × HardwiredRegister Rate Capacity Memory |
      p.1.1 ∈ hidden.capacityKeyIn ∧ p.2.2.1.1 p.1.1 = none}
  | .inl (.inl .capacityKeyOut) =>
    {p : (Rate × Capacity) × HardwiredRegister Rate Capacity Memory |
      p.1.1 ∈ hidden.capacityKeyOut ∧ p.2.2.1.2.1 p.1.1 = none}
  | .inl (.inl .rateKey) =>
    {p : (Capacity × Rate) × HardwiredRegister Rate Capacity Memory |
      p.1.1 ∈ hidden.rateKey ∧ p.2.2.1.2.2 p.1.1 = none}
  | .inl (.inr (.readCapacityKeyIn block _)) =>
    {p : Unit × HardwiredRegister Rate Capacity Memory |
      block ∈ hidden.capacityKeyIn ∧ p.2.2.1.1 block = none}
  | .inl (.inr (.readCapacityKeyOut rateMid _)) =>
    {p : Unit × HardwiredRegister Rate Capacity Memory |
      rateMid ∈ hidden.capacityKeyOut ∧ p.2.2.1.2.1 rateMid = none}
  | .inl (.inr (.readRateKey capacity _)) =>
    {p : Unit × HardwiredRegister Rate Capacity Memory |
      capacity ∈ hidden.rateKey ∧ p.2.2.1.2.2 capacity = none}
  | .inr _ => ∅

/-- The hidden masses are the diagonal masses of the hidden sets. -/
theorem hiddenMass_eq_diagonalMass (hidden : HiddenCells Rate Capacity) :
    hiddenMass (Memory := Memory) hidden = fun port ↦ diagonalMass (hiddenSet hidden port) := by
  funext port σ
  rcases port with ((_ | _ | _) | (⟨block, update⟩ | ⟨rateMid, update⟩ | ⟨capacity, update⟩)) |
    program
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (Finset.sum_eq_zero fun a _ ↦ Set.indicator_of_notMem (Set.notMem_empty a) _).symm

/-- The hidden set of a program port is empty. -/
theorem hiddenSet_program (hidden : HiddenCells Rate Capacity)
    (program : ProgramPort Rate Capacity) :
    hiddenSet (Memory := Memory) hidden (.inr program) = ∅ :=
  rfl

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]
  {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- **The adaptive view lemma for the hidden masses of the programmed runtime.** With the
lazy-sampling property asked of the sponge and read ports only, if every input state of a sponge
or read call at a hidden cell of `hidden values` that is not hardwired names an undisclosed source
whose hidden value lies in a set not depending on that coordinate, the hidden masses of the `j`-th
call add up over the hidden values to at most `κ` times the traces. -/
theorem sum_queryWeight_hiddenMass_adaptive_le {Slot : Type} [Fintype Slot] [DecidableEq Slot]
    {Value : Slot → Type} [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]
    [∀ slot, Nonempty (Value slot)] (memory₀ : Memory)
    (disclosedOf : HardwiredRegister Rate Capacity Memory → Finset Slot)
    (x : ((slot : Slot) → Value slot) →
      QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (ρ : ((slot : Slot) → Value slot) →
      Matrix (A × QReg.of (HardwiredRegister Rate Capacity Memory))
        (A × QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (j : ℕ)
    (hlazy : LazilySampledOn (programmedRuntime Rate Capacity memory₀) I
      (fun port ↦ port.isLeft = true) disclosedOf x ρ j)
    (hidden : ((slot : Slot) → Value slot) → HiddenCells Rate Capacity)
    (sources : ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      (hardwiredSpec Rate Capacity Memory).In port × HardwiredRegister Rate Capacity Memory →
        Finset Slot)
    (F : ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      (hardwiredSpec Rate Capacity Memory).In port × HardwiredRegister Rate Capacity Memory →
        (slot : Slot) → ((slot : Slot) → Value slot) → Finset (Value slot))
    (hF : ∀ port p slot values value,
      F port p slot (Function.update values slot value) = F port p slot values)
    (hsource : ∀ values port p, p ∈ hiddenSet (hidden values) port →
      ∃ slot ∈ sources port p, slot ∉ disclosedOf p.2 ∧ values slot ∈ F port p slot values)
    (κ : ℝ≥0∞)
    (hκ : ∀ port p values, ∑ slot ∈ sources port p,
      ((F port p slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ values, (programmedRuntime Rate Capacity memory₀).queryWeight I
        (hiddenMass (hidden values)) (x values) (ρ values) j ≤
      κ * ∑ values, ENNReal.ofReal (ρ values).trace.re := by
  simp only [hiddenMass_eq_diagonalMass]
  refine sum_queryWeight_adaptive_le (programmedRuntime Rate Capacity memory₀) I disclosedOf x ρ
    hρ j (fun port ↦ port.isLeft = true) hlazy (fun values ↦ hiddenSet (hidden values))
    (fun values port hport ↦ ?_) sources F hF hsource κ hκ
  rcases port with sponge | program
  · exact absurd rfl hport
  · rfl

end hardwired

end leanSphincs.Quantum

end
