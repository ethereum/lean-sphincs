module

public import Proof.Quantum.Hybrid.Graded

@[expose] public section

/-!
# The view lemma with a source weight depending on the hidden values

`sum_queryWeight_view_le_on` asks one bound `κ` on `∑ₛ |F i p s v| / |D s|` for every family of
hidden values `v`. Here the bound `κ v` may depend on `v` (for instance through the public keys
of the world, when the load of a cell is two on a few worlds and one on all others). The masses
then add up to at most `∑ᵥ κ v` times the traces of `v`, not `max κ` times their sum:

* `sum_agree_and_le_weighted`, `sum_agree_diagMass_le_weighted`: the pointwise counts with
  `∑ᵤ [Agree T v u] κ u` in place of `κ · #{u | Agree T v u}`.
* `sum_queryWeight_cut_le_on_weighted`: at a label `T`, the families agreeing on `T` see the same
  input on the states labelled `T` (`ViewByOn`), so `κ u` can be moved to the family `u` itself.
* `sum_queryWeight_view_le_on_weighted` (**the weighted view lemma**) and
  `sum_totalWeight_le_of_forall_weighted` (summed over the calls).

The constant case is `κ = fun _ ↦ κ₀`; then `∑ᵥ κ₀ · tᵥ = κ₀ ∑ᵥ tᵥ` is the old bound.
-/

open Matrix
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace Quantum.Xmss.Hybrid

open Quantum QuantumRuntime

section coords

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)]

/-- **The count of a family of sources, weighted**: as `sum_agree_and_le`, with a bound `κ u`
depending on the family. -/
theorem sum_agree_and_le_weighted [∀ s, Nonempty (D s)] (T : Finset S) (v : (s : S) → D s)
    (P : ((s : S) → D s) → Prop) [DecidablePred P] (srcs : Finset S)
    (F : (s : S) → ((s : S) → D s) → Finset (D s))
    (hF : ∀ s u d, F s (Function.update u s d) = F s u)
    (hP : ∀ u, P u → ∃ s ∈ srcs, s ∉ T ∧ u s ∈ F s u) (κ : ((s : S) → D s) → ℝ≥0∞)
    (hκ : ∀ u, ∑ s ∈ srcs, ((F s u).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ u) :
    ∑ u, (if Agree T v u ∧ P u then (1 : ℝ≥0∞) else 0) ≤
      ∑ u, if Agree T v u then κ u else 0 := by
  calc ∑ u, (if Agree T v u ∧ P u then (1 : ℝ≥0∞) else 0)
      ≤ ∑ u, ∑ s ∈ srcs.filter (· ∉ T), (if Agree T v u ∧ u s ∈ F s u then 1 else 0) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        split_ifs with h
        · obtain ⟨s, hs, hsT, hsF⟩ := hP u h.2
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun s ↦ if Agree T v u ∧ u s ∈ F s u then (1 : ℝ≥0∞) else 0)
            (fun _ _ ↦ by simp) (Finset.mem_filter.mpr ⟨hs, hsT⟩))
          simp [h.1, hsF]
        · simp
    _ = ∑ s ∈ srcs.filter (· ∉ T), ∑ u, (if Agree T v u ∧ u s ∈ F s u then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ s ∈ srcs.filter (· ∉ T), (Fintype.card (D s) : ℝ≥0∞)⁻¹ *
          ∑ u, (if Agree T v u then ((F s u).card : ℝ≥0∞) else 0) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [← card_mul_sum_agree_mem T v (Finset.mem_filter.mp hs).2 (F s) (hF s), ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]
    _ = ∑ u, ∑ s ∈ srcs.filter (· ∉ T), (Fintype.card (D s) : ℝ≥0∞)⁻¹ *
          (if Agree T v u then ((F s u).card : ℝ≥0∞) else 0) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ u, if Agree T v u then ∑ s ∈ srcs.filter (· ∉ T),
          ((F s u).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases h : Agree T v u
        · simp only [h, ↓reduceIte]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        · simp [h]
    _ ≤ ∑ u, if Agree T v u then κ u else 0 := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        split_ifs
        · exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (hκ u)
        · exact le_rfl

end coords

section view

/-- **The pointwise count, weighted**: as `sum_agree_diagMass_le`, with `∑ᵤ [Agree T v u] κ u` in
place of `κ · #{u | Agree T v u}`. -/
theorem sum_agree_diagMass_le_weighted {S : Type} [Fintype S] [DecidableEq S] {D : S → Type}
    [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)] [∀ s, Nonempty (D s)] {α : Type} [Fintype α]
    (lab : α → Finset S) (T : Finset S) (v : (s : S) → D s) (C : ((s : S) → D s) → Set α)
    (srcs : α → Finset S) (F : α → (s : S) → ((s : S) → D s) → Finset (D s))
    (hF : ∀ a s u d, F a s (Function.update u s d) = F a s u)
    (hsrc : ∀ u a, a ∈ C u → ∃ s ∈ srcs a, s ∉ lab a ∧ u s ∈ F a s u)
    (κ : ((s : S) → D s) → ℝ≥0∞)
    (hκ : ∀ a u, ∑ s ∈ srcs a,
      ((F a s u).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ u) (σ : Matrix α α ℂ) :
    ∑ u, (if Agree T v u then diagMass (C u ∩ {a | lab a = T}) σ else 0) ≤
      (∑ u, if Agree T v u then κ u else 0) * diagMass {a | lab a = T} σ := by
  classical
  simp only [diagMass]
  rw [Finset.mul_sum]
  calc ∑ u, (if Agree T v u then
          ∑ a, (C u ∩ {a | lab a = T}).indicator (fun a ↦ ENNReal.ofReal (σ a a).re) a else 0)
      = ∑ a, ∑ u, (if Agree T v u then
          (C u ∩ {a | lab a = T}).indicator (fun a ↦ ENNReal.ofReal (σ a a).re) a else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs <;> simp
    _ ≤ _ := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        by_cases ha : lab a = T
        · rw [Set.indicator_of_mem (show a ∈ {a | lab a = T} from ha)]
          calc ∑ u, (if Agree T v u then
                  (C u ∩ {a | lab a = T}).indicator (fun a ↦ ENNReal.ofReal (σ a a).re) a else 0)
              = ENNReal.ofReal (σ a a).re *
                  ∑ u, (if Agree T v u ∧ a ∈ C u then (1 : ℝ≥0∞) else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                by_cases h1 : Agree T v u <;> by_cases h2 : a ∈ C u <;>
                  simp [h1, h2, ha]
            _ ≤ ENNReal.ofReal (σ a a).re * ∑ u, (if Agree T v u then κ u else 0) := by
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                exact sum_agree_and_le_weighted T v (fun u ↦ a ∈ C u) (srcs a) (F a) (hF a)
                  (fun u hu ↦ by
                    obtain ⟨s, hs, hsl, hsF⟩ := hsrc u a hu
                    exact ⟨s, hs, ha ▸ hsl, hsF⟩) κ (hκ a)
            _ = _ := by ring
        · rw [Set.indicator_of_notMem (show a ∉ {a | lab a = T} from ha), mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun u _ ↦ ?_)
          split_ifs
          · exact Set.indicator_of_notMem (fun h ↦ ha (by exact h.2)) _
          · rfl

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)]
  {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- **`sum_queryWeight_cut_le_on`, weighted**: at the states labelled `T`, the masses add up to at
most `∑ᵥ κ v` times the masses of the states labelled `T` at the calls of the ports `Q` of `v`.
The families agreeing with `v` on `T` see the input of `v` on these states, so the weight `κ u` of
each of them is moved back to `u`. -/
theorem sum_queryWeight_cut_le_on_weighted [∀ s, Nonempty (D s)] (lab : R.D → Finset S)
    (x : ((s : S) → D s) → QuantumComp L spec Ω A)
    (ρ : ((s : S) → D s) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef) (j : ℕ)
    (P : spec.Port → Prop) (hview : ViewByOn R I P lab x ρ j) (Q : spec.Port → Prop)
    [DecidablePred Q] (C : ((s : S) → D s) → ∀ i, Set (spec.In i × R.D))
    (hCP : ∀ v i, ¬ P i → C v i = ∅) (hCQ : ∀ v i, ¬ Q i → C v i = ∅)
    (srcs : ∀ i, spec.In i × R.D → Finset S)
    (F : ∀ i, spec.In i × R.D → (s : S) → ((s : S) → D s) → Finset (D s))
    (hF : ∀ i p s v d, F i p s (Function.update v s d) = F i p s v)
    (hsrc : ∀ v i p, p ∈ C v i → ∃ s ∈ srcs i p, s ∉ lab p.2 ∧ v s ∈ F i p s v)
    (κ : ((s : S) → D s) → ℝ≥0∞)
    (hκ : ∀ i p v, ∑ s ∈ srcs i p,
      ((F i p s v).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ v) (T : Finset S) :
    ∑ v, R.queryWeight I (fun i ↦ diagMass (C v i ∩ {p | lab p.2 = T})) (x v) (ρ v) j ≤
      ∑ v, κ v * R.queryWeight I (fun i σ ↦ if Q i then
        diagMass {p : spec.In i × R.D | lab p.2 = T} σ else 0) (x v) (ρ v) j := by
  classical
  obtain ⟨v₀⟩ : Nonempty ((s : S) → D s) := inferInstance
  set N : ℝ≥0∞ := ∑ u, if Agree T v₀ u then 1 else 0 with hN
  have hNv : ∀ v, ∑ u, (if Agree T v u then (1 : ℝ≥0∞) else 0) = N :=
    fun v ↦ sum_agree_eq T v v₀
  have hN1 : 1 ≤ N := by
    have h := Finset.single_le_sum (f := fun u ↦ if Agree T v₀ u then (1 : ℝ≥0∞) else 0)
      (fun _ _ ↦ by simp) (Finset.mem_univ v₀)
    simp only [show Agree T v₀ v₀ from fun _ _ ↦ rfl, ↓reduceIte] at h
    exact h
  have hN0 : N ≠ 0 := (zero_lt_one.trans_le hN1).ne'
  have hNtop : N ≠ ⊤ := by
    rw [hN]
    exact ENNReal.sum_ne_top.mpr fun u _ ↦ by split_ifs <;> simp
  -- The states labelled `T` at the calls of the ports `P` and `Q`: a set seen through `ViewByOn`.
  let C' : ∀ i, Set (spec.In i × R.D) := fun i ↦
    if Q i ∧ P i then {p | lab p.2 = T} else ∅
  let W : ((s : S) → D s) → ℝ≥0∞ := fun v ↦ R.queryWeight I (fun i ↦ diagMass (C' i)) (x v) (ρ v) j
  have hW : ∀ v u, Agree T v u → W v = W u := fun v u h ↦
    hview T v u h C' (fun i p hp ↦ by
        by_cases hi : Q i ∧ P i
        · simp only [C', hi, and_self, ↓reduceIte, Set.mem_ofPred_eq] at hp
          exact hp
        · simp only [C', hi, ↓reduceIte, Set.mem_empty_iff_false] at hp)
      fun i hi ↦ by simp only [C', hi, and_false, ↓reduceIte]
  have hv : ∀ v, ∑ u, (if Agree T v u then
      R.queryWeight I (fun i ↦ diagMass (C u i ∩ {p | lab p.2 = T})) (x u) (ρ u) j else 0) ≤
        (∑ u, if Agree T v u then κ u else 0) * W v := by
    intro v
    have hstep : ∀ u, (if Agree T v u then
        R.queryWeight I (fun i ↦ diagMass (C u i ∩ {p | lab p.2 = T})) (x u) (ρ u) j else 0) =
          R.queryWeight I (fun i σ ↦ if Agree T v u then
            diagMass (C u i ∩ {p | lab p.2 = T}) σ else 0) (x v) (ρ v) j := by
      intro u
      by_cases h : Agree T v u
      · simp only [h, ↓reduceIte]
        exact (hview T v u h (fun i ↦ C u i ∩ {p | lab p.2 = T}) (fun i p hp ↦ hp.2)
          fun i hi ↦ by rw [hCP u i hi, Set.empty_inter]).symm
      · simp only [h, ↓reduceIte]
        exact (queryWeight_zero_weight R I (x v) (ρ v) j).symm
    simp only [hstep]
    rw [← queryWeight_fintype_sum, ← R.queryWeight_const_mul]
    refine R.queryWeight_mono I (fun i σ _ ↦ ?_) (x v) (hρ v) j
    by_cases hi : Q i ∧ P i
    · simp only [C', hi, and_self, ↓reduceIte]
      exact sum_agree_diagMass_le_weighted (fun p : spec.In i × R.D ↦ lab p.2) T v
        (fun u ↦ C u i) (srcs i) (F i) (hF i) (fun u p hp ↦ hsrc u i p hp) κ
        (fun p u ↦ hκ i p u) σ
    · have h0 : ∀ u, C u i = ∅ := fun u ↦ by
        by_cases hQ : Q i
        · exact hCP u i fun hP ↦ hi ⟨hQ, hP⟩
        · exact hCQ u i hQ
      simp [h0, diagMass]
  have h1 : N * ∑ u, R.queryWeight I (fun i ↦ diagMass (C u i ∩ {p | lab p.2 = T})) (x u)
      (ρ u) j = ∑ v, ∑ u, (if Agree T v u then
        R.queryWeight I (fun i ↦ diagMass (C u i ∩ {p | lab p.2 = T})) (x u) (ρ u) j
          else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hNv u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hs : Agree T u v ↔ Agree T v u := ⟨Agree.symm, Agree.symm⟩
    by_cases h : Agree T v u <;> simp [h, hs]
  have h2 : ∑ v, (∑ u, if Agree T v u then κ u else 0) * W v = N * ∑ u, κ u * W u := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hNv u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : Agree T v u
    · simp only [h, ↓reduceIte, h.symm, one_mul, hW v u h]
    · have h' : ¬Agree T u v := fun h' ↦ h h'.symm
      simp [h, h']
  have h3 : N * ∑ u, R.queryWeight I (fun i ↦ diagMass (C u i ∩ {p | lab p.2 = T})) (x u)
      (ρ u) j ≤ N * ∑ u, κ u * W u := by
    rw [h1, ← h2]
    exact Finset.sum_le_sum fun v _ ↦ hv v
  refine ((ENNReal.mul_le_mul_iff_right hN0 hNtop).mp h3).trans ?_
  refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le
  refine R.queryWeight_mono I (fun i σ _ ↦ ?_) (x v) (hρ v) j
  by_cases hi : Q i ∧ P i
  · simp only [C', hi, and_self, ↓reduceIte]
    exact le_rfl
  · simp only [C', hi, ↓reduceIte]
    simp [diagMass]

/-- **The weighted view lemma relative to the calls of the ports `Q`**: the masses of `C v` at the
`j`-th call add up, over the hidden values, to at most `∑ᵥ κ v` times the traces of the inputs of
the `j`-th call of `v` when it is a call of a port of `Q`. -/
theorem sum_queryWeight_view_le_on_weighted [∀ s, Nonempty (D s)] (lab : R.D → Finset S)
    (x : ((s : S) → D s) → QuantumComp L spec Ω A)
    (ρ : ((s : S) → D s) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef) (j : ℕ)
    (P : spec.Port → Prop) (hview : ViewByOn R I P lab x ρ j) (Q : spec.Port → Prop)
    [DecidablePred Q] (C : ((s : S) → D s) → ∀ i, Set (spec.In i × R.D))
    (hCP : ∀ v i, ¬ P i → C v i = ∅) (hCQ : ∀ v i, ¬ Q i → C v i = ∅)
    (srcs : ∀ i, spec.In i × R.D → Finset S)
    (F : ∀ i, spec.In i × R.D → (s : S) → ((s : S) → D s) → Finset (D s))
    (hF : ∀ i p s v d, F i p s (Function.update v s d) = F i p s v)
    (hsrc : ∀ v i p, p ∈ C v i → ∃ s ∈ srcs i p, s ∉ lab p.2 ∧ v s ∈ F i p s v)
    (κ : ((s : S) → D s) → ℝ≥0∞)
    (hκ : ∀ i p v, ∑ s ∈ srcs i p,
      ((F i p s v).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ v) :
    ∑ v, R.queryWeight I (fun i ↦ diagMass (C v i)) (x v) (ρ v) j ≤
      ∑ v, κ v * R.queryWeight I (fun i σ ↦ if Q i then ENNReal.ofReal σ.trace.re else 0)
        (x v) (ρ v) j := by
  classical
  have hpart : ∀ v, R.queryWeight I (fun i ↦ diagMass (C v i)) (x v) (ρ v) j =
      ∑ T, R.queryWeight I (fun i ↦ diagMass (C v i ∩ {p | lab p.2 = T})) (x v) (ρ v) j :=
    fun v ↦ by
      rw [← queryWeight_fintype_sum]
      refine congrArg (fun w ↦ R.queryWeight I w (x v) (ρ v) j) (funext fun i ↦ funext fun σ ↦ ?_)
      exact diagMass_eq_sum_label (fun p ↦ lab p.2) (C v i) σ
  have hT := fun T ↦ sum_queryWeight_cut_le_on_weighted R I lab x ρ hρ j P hview Q C hCP hCQ
    srcs F hF hsrc κ hκ T
  have htr : ∀ v, ∑ T, R.queryWeight I (fun i σ ↦ if Q i then
      diagMass {p : spec.In i × R.D | lab p.2 = T} σ else 0) (x v) (ρ v) j ≤
        R.queryWeight I (fun i σ ↦ if Q i then ENNReal.ofReal σ.trace.re else 0)
          (x v) (ρ v) j := fun v ↦ by
    rw [← queryWeight_fintype_sum]
    refine R.queryWeight_mono I (fun i σ hσ ↦ ?_) (x v) (hρ v) j
    by_cases hQ : Q i
    · simp only [hQ, ↓reduceIte]
      have h := diagMass_eq_sum_label (fun p : spec.In i × R.D ↦ lab p.2) Set.univ σ
      simp only [Set.univ_inter] at h
      rw [← h]
      exact diagMass_le _ hσ
    · simp [hQ]
  calc ∑ v, R.queryWeight I (fun i ↦ diagMass (C v i)) (x v) (ρ v) j
      = ∑ T, ∑ v, R.queryWeight I (fun i ↦ diagMass (C v i ∩ {p | lab p.2 = T})) (x v)
          (ρ v) j := by
        simp only [hpart]
        exact Finset.sum_comm
    _ ≤ ∑ T, ∑ v, κ v * R.queryWeight I (fun i σ ↦ if Q i then
          diagMass {p : spec.In i × R.D | lab p.2 = T} σ else 0) (x v) (ρ v) j :=
        Finset.sum_le_sum fun T _ ↦ hT T
    _ = ∑ v, κ v * ∑ T, R.queryWeight I (fun i σ ↦ if Q i then
          diagMass {p : spec.In i × R.D | lab p.2 = T} σ else 0) (x v) (ρ v) j := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ _ := by
        gcongr with v
        exact htr v

/-- **Weighted per-call bounds summed over the calls.** -/
theorem sum_totalWeight_le_of_forall_weighted {V : Type*} [Fintype V]
    (w : V → ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)
    (c : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)
    (x : V → QuantumComp L spec Ω A) (ρ : V → Matrix (A × R.D) (A × R.D) ℂ) (κ : V → ℝ≥0∞)
    (h : ∀ j, ∑ v, R.queryWeight I (w v) (x v) (ρ v) j ≤
      ∑ v, κ v * R.queryWeight I c (x v) (ρ v) j) :
    ∑ v, R.totalWeight I (w v) (x v) (ρ v) ≤ ∑ v, κ v * R.totalWeight I c (x v) (ρ v) := by
  simp only [totalWeight]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  simp only [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  exact tsum_le_tsum h

end view

end Quantum.Xmss.Hybrid

end
