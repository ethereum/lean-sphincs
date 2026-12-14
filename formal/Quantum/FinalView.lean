module

public import Quantum.AdaptiveView

@[expose] public section

/-!
# The final view lemma: hidden values named by the final outcome

Slice S4 of `quantum-security/qrpm-design.md` (§7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2), the analogue for the game's final outcome of the
adaptive view lemma of `Quantum/AdaptiveView.lean`. The win in the idealized game is stated at
`f` = the coin table at every honest input and the attacker's final databases elsewhere, with the
event `H` split off: verifying the forgery evaluates a hash whose input contains a value the
attacker was never shown. `H` is a set of final states (leaf, register, runtime register), and
its mass is bounded here, generically, at the coin value of the hidden target.

* **One labelled state** (`sum_diagonalMass_label_le`, `sum_diagonalMass_adaptive_le`): a family
  of positive semidefinite matrices `state values` on labelled basis states, whose diagonal
  masses on the states labelled `disclosed` depend on the hidden values only through their
  coordinates in `disclosed`. If every state of `C values` names an undisclosed source whose
  value lies in a set `F` not depending on that coordinate, the masses of `C values` add up over
  the hidden values to at most `κ` times the traces.
* **Over the leaves** (`sum_tsum_diagonalMass_adaptive_le`): the same, leaf by leaf, for a
  countable family of final states.
* **The final outcome of a run** (`FinalLazilySampled`, `sum_finalMass_adaptive_le`): the final
  states of the run of `x values` from `ρ values`, the joint states of the final register and the
  runtime register at each leaf, labelled by `disclosedOf` on the runtime register. Under the
  lazy-sampling property of the final states, the masses of the event sets add up over the hidden
  values to at most `κ` times the traces of the starting states.

**Status.** Generic bounds; the lazy-sampling property of the final states of leanSphincs's
idealized game, the event `H` and its sources are later parts, and no security theorem is proved
here.
-/

open Matrix Finset
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

section state

variable {Slot : Type} [Fintype Slot] [DecidableEq Slot] {Value : Slot → Type}
  [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]

/-- **The final view lemma at one label, for one family of states.** If the diagonal masses of
`state values` on the states labelled `disclosed` depend on the hidden values only through their
coordinates in `disclosed`, the masses of the states of `C values` labelled `disclosed`, summed
over the hidden values, are at most `κ` times the masses of all states labelled `disclosed`. -/
theorem sum_diagonalMass_label_le [∀ slot, Nonempty (Value slot)] {α : Type} [Fintype α]
    (label : α → Finset Slot) (state : ((slot : Slot) → Value slot) → Matrix α α ℂ)
    (disclosed : Finset Slot)
    (hlazy : ∀ values values', AgreeOn disclosed values values' →
      ∀ S : Set α, (∀ a ∈ S, label a = disclosed) →
        diagonalMass S (state values) = diagonalMass S (state values'))
    (C : ((slot : Slot) → Value slot) → Set α) (sources : α → Finset Slot)
    (F : α → (slot : Slot) → ((slot : Slot) → Value slot) → Finset (Value slot))
    (hF : ∀ a slot values value, F a slot (Function.update values slot value) = F a slot values)
    (hsource : ∀ values a, a ∈ C values →
      ∃ slot ∈ sources a, slot ∉ label a ∧ values slot ∈ F a slot values) (κ : ℝ≥0∞)
    (hκ : ∀ a values, ∑ slot ∈ sources a,
      ((F a slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ values, diagonalMass (C values ∩ {a | label a = disclosed}) (state values) ≤
      κ * ∑ values, diagonalMass {a | label a = disclosed} (state values) := by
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
      diagonalMass (C other ∩ {a | label a = disclosed}) (state other) else 0) ≤
        κ * N * diagonalMass {a | label a = disclosed} (state values) := by
    intro values
    have hstep : ∀ other, (if AgreeOn disclosed values other then
        diagonalMass (C other ∩ {a | label a = disclosed}) (state other) else 0) =
          (if AgreeOn disclosed values other then
            diagonalMass (C other ∩ {a | label a = disclosed}) (state values) else 0) := by
      intro other
      by_cases h : AgreeOn disclosed values other
      · simp only [h, ↓reduceIte]
        exact (hlazy values other h _
          fun a (ha : a ∈ C other ∩ {a | label a = disclosed}) ↦ ha.2).symm
      · simp only [h, ↓reduceIte]
    simp only [hstep]
    have h := sum_agreeOn_diagonalMass_le label disclosed values C sources F hF hsource κ hκ
      (state values)
    rwa [hNvalues values] at h
  have h₁ : N * ∑ other, diagonalMass (C other ∩ {a | label a = disclosed}) (state other) =
      ∑ values, ∑ other, (if AgreeOn disclosed values other then
        diagonalMass (C other ∩ {a | label a = disclosed}) (state other) else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun other _ ↦ ?_
    rw [← hNvalues other, Finset.sum_mul]
    refine Finset.sum_congr rfl fun values _ ↦ ?_
    have hsymm : AgreeOn disclosed other values ↔ AgreeOn disclosed values other :=
      ⟨AgreeOn.symm, AgreeOn.symm⟩
    by_cases h : AgreeOn disclosed values other <;> simp [h, hsymm]
  have h₂ : N * ∑ other, diagonalMass (C other ∩ {a | label a = disclosed}) (state other) ≤
      N * (κ * ∑ values, diagonalMass {a | label a = disclosed} (state values)) := by
    rw [h₁, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun values _ ↦ (hvalues values).trans_eq (by ring)
  calc ∑ other, diagonalMass (C other ∩ {a | label a = disclosed}) (state other)
      = N⁻¹ * (N * ∑ other,
          diagonalMass (C other ∩ {a | label a = disclosed}) (state other)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
    _ ≤ N⁻¹ * (N * (κ * ∑ values, diagonalMass {a | label a = disclosed} (state values))) := by
        gcongr
    _ = κ * ∑ values, diagonalMass {a | label a = disclosed} (state values) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul]

/-- **The final view lemma for one family of states.** If the diagonal masses of `state values`
on the states labelled `disclosed` depend on the hidden values only through their coordinates in
`disclosed`, for every `disclosed`, and every state of `C values` names an undisclosed source
whose value lies in `F`, the masses of `C values` add up over the hidden values to at most `κ`
times the traces. -/
theorem sum_diagonalMass_adaptive_le [∀ slot, Nonempty (Value slot)] {α : Type} [Fintype α]
    (label : α → Finset Slot) (state : ((slot : Slot) → Value slot) → Matrix α α ℂ)
    (hstate : ∀ values, (state values).PosSemidef)
    (hlazy : ∀ disclosed values values', AgreeOn disclosed values values' →
      ∀ S : Set α, (∀ a ∈ S, label a = disclosed) →
        diagonalMass S (state values) = diagonalMass S (state values'))
    (C : ((slot : Slot) → Value slot) → Set α) (sources : α → Finset Slot)
    (F : α → (slot : Slot) → ((slot : Slot) → Value slot) → Finset (Value slot))
    (hF : ∀ a slot values value, F a slot (Function.update values slot value) = F a slot values)
    (hsource : ∀ values a, a ∈ C values →
      ∃ slot ∈ sources a, slot ∉ label a ∧ values slot ∈ F a slot values) (κ : ℝ≥0∞)
    (hκ : ∀ a values, ∑ slot ∈ sources a,
      ((F a slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ values, diagonalMass (C values) (state values) ≤
      κ * ∑ values, ENNReal.ofReal (state values).trace.re := by
  classical
  calc ∑ values, diagonalMass (C values) (state values)
      = ∑ disclosed, ∑ values,
          diagonalMass (C values ∩ {a | label a = disclosed}) (state values) := by
        simp only [fun values ↦ diagonalMass_eq_sum_label label (C values) (state values)]
        exact Finset.sum_comm
    _ ≤ ∑ disclosed, κ * ∑ values, diagonalMass {a | label a = disclosed} (state values) :=
        Finset.sum_le_sum fun disclosed _ ↦ sum_diagonalMass_label_le label state disclosed
          (hlazy disclosed) C sources F hF hsource κ hκ
    _ = κ * ∑ values, diagonalMass Set.univ (state values) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun values _ ↦ ?_
        have h := diagonalMass_eq_sum_label label Set.univ (state values)
        simp only [Set.univ_inter] at h
        exact h.symm
    _ ≤ κ * ∑ values, ENNReal.ofReal (state values).trace.re := by
        gcongr with values
        exact diagonalMass_le _ (hstate values)

/-- **The final view lemma over the leaves.** `sum_diagonalMass_adaptive_le` leaf by leaf, for a
countable family of final states `state values p` on labelled basis states. -/
theorem sum_tsum_diagonalMass_adaptive_le [∀ slot, Nonempty (Value slot)] {P : Type*}
    {α : P → Type} [∀ p, Fintype (α p)] (label : ∀ p, α p → Finset Slot)
    (state : ((slot : Slot) → Value slot) → ∀ p, Matrix (α p) (α p) ℂ)
    (hstate : ∀ values p, (state values p).PosSemidef)
    (hlazy : ∀ disclosed values values', AgreeOn disclosed values values' →
      ∀ p (S : Set (α p)), (∀ a ∈ S, label p a = disclosed) →
        diagonalMass S (state values p) = diagonalMass S (state values' p))
    (C : ((slot : Slot) → Value slot) → ∀ p, Set (α p)) (sources : ∀ p, α p → Finset Slot)
    (F : ∀ p, α p → (slot : Slot) → ((slot : Slot) → Value slot) → Finset (Value slot))
    (hF : ∀ p a slot values value,
      F p a slot (Function.update values slot value) = F p a slot values)
    (hsource : ∀ values p a, a ∈ C values p →
      ∃ slot ∈ sources p a, slot ∉ label p a ∧ values slot ∈ F p a slot values) (κ : ℝ≥0∞)
    (hκ : ∀ p a values, ∑ slot ∈ sources p a,
      ((F p a slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ values, ∑' p, diagonalMass (C values p) (state values p) ≤
      κ * ∑ values, ∑' p, ENNReal.ofReal (state values p).trace.re := by
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable,
    ← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun p ↦ sum_diagonalMass_adaptive_le (label p)
    (fun values ↦ state values p) (fun values ↦ hstate values p)
    (fun disclosed values values' h ↦ hlazy disclosed values values' h p) (fun values ↦ C values p)
    (sources p) (F p) (hF p) (fun values ↦ hsource values p) κ (hκ p)

end state

/-! ## The final outcome of a run -/

section run

variable {Slot : Type} [Fintype Slot] [DecidableEq Slot] {Value : Slot → Type}
  [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]
  {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- **The lazy-sampling property of the final states.** At every leaf, the final state of the
run of `x values` from `ρ values`, restricted to the states whose runtime register is labelled
`disclosed`, depends on the hidden values only through their coordinates in `disclosed`: the
diagonal masses of sets of such states agree for families agreeing on `disclosed`. -/
def FinalLazilySampled (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ) : Prop :=
  ∀ (disclosed : Finset Slot) (values values' : (slot : Slot) → Value slot),
    AgreeOn disclosed values values' →
      ∀ (p : Σ u, W u) (S : Set (p.1 × R.D)), (∀ a ∈ S, disclosedOf a.2 = disclosed) →
        diagonalMass S ((R.run I (x values)).branch p (ρ values)) =
          diagonalMass S ((R.run I (x values')).branch p (ρ values'))

/-- **The final view lemma.** Under the lazy-sampling property of the final states, let every
final state `a ∈ C values p` at the leaf `p` name a source `slot ∈ sources p a` not disclosed in
`a`, whose hidden value lies in `F p a slot values`, a set not depending on the coordinate
`slot`. Then the masses of `C values` in the final outcome add up, over the hidden values, to at
most `κ` times the traces of the starting states, where `κ` bounds
`∑_slot |F p a slot values| / |Value slot|`. -/
theorem sum_finalMass_adaptive_le [∀ slot, Nonempty (Value slot)]
    (disclosedOf : R.D → Finset Slot)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (ρ : ((slot : Slot) → Value slot) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ : ∀ values, (ρ values).PosSemidef) (hlazy : FinalLazilySampled R I disclosedOf x ρ)
    (C : ((slot : Slot) → Value slot) → ∀ p : Σ u, W u, Set (p.1 × R.D))
    (sources : ∀ p : Σ u, W u, p.1 × R.D → Finset Slot)
    (F : ∀ p : Σ u, W u, p.1 × R.D → (slot : Slot) → ((slot : Slot) → Value slot) →
      Finset (Value slot))
    (hF : ∀ p a slot values value,
      F p a slot (Function.update values slot value) = F p a slot values)
    (hsource : ∀ values p a, a ∈ C values p →
      ∃ slot ∈ sources p a, slot ∉ disclosedOf a.2 ∧ values slot ∈ F p a slot values)
    (κ : ℝ≥0∞)
    (hκ : ∀ p a values, ∑ slot ∈ sources p a,
      ((F p a slot values).card : ℝ≥0∞) * (Fintype.card (Value slot) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ values, ∑' p, diagonalMass (C values p) ((R.run I (x values)).branch p (ρ values)) ≤
      κ * ∑ values, ENNReal.ofReal (ρ values).trace.re := by
  refine (sum_tsum_diagonalMass_adaptive_le (fun (_ : Σ u, W u) a ↦ disclosedOf a.2)
    (fun values p ↦ (R.run I (x values)).branch p (ρ values))
    (fun values p ↦ (R.run I (x values)).posSemidef_branch_apply p (hρ values))
    (fun disclosed values values' h p S hS ↦ hlazy disclosed values values' h p S hS) C sources
    F hF hsource κ hκ).trans ?_
  gcongr with values
  exact (R.run I (x values)).isCPTNIFamily.tsum_ofReal_trace_re_le (hρ values)

end run

end leanSphincs.Quantum
