module

public import Quantum.ResetInvariant
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import VCVio.Quantum.Comp.Hybrid

@[expose] public section

/-!
# A hop at a point of a program, by the hybrid on its prefix

Step 4 of the custom argument for the digest hop (h1) (`quantum-security/OPEN-DECISIONS.md` §2):
the split of a program at the point of the hop. Two programs share a prefix `x` and continue
with `k₁` and `k₂`; the comparison is made through a second runtime on the prefix only (in the
argument, the purified runtime with a table hardwiring the cell of the hop, against which the
states at the end of the prefix do not depend on the cell's key). If the two continuations,
run against the first runtime, give an event the same weight from every leaf state of the prefix
run against the second runtime, the square roots of the event's laws differ by at most twice the
hybrid distance of the runtimes along the prefix (`rpow_inv_two_evalDistMap_bind_le`).

The proof writes the law of `x.bind k` as the sum over the prefix's leaves of the weight the
continuation gives the event (`leafWeight_bind`), writes that weight as the trace pairing with
a contraction `O` (`exists_leafObservable`: the Hermitian part of the matrix of the trace
functional of the leaves in the event, a positive semidefinite effect below the identity, and
its square root), and applies VCVio's square-root hybrid to the prefix with these observables, in
both directions.

Status: no security theorem is proved here.
-/

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## The effect of a linear functional -/

section effect

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The matrix of a linear functional on matrices: `tr (effectOf φ * ρ) = φ ρ`. -/
noncomputable def effectOf (φ : Matrix A A ℂ →ₗ[ℂ] ℂ) : Matrix A A ℂ :=
  Matrix.of fun a b ↦ φ (Matrix.single b a 1)

theorem trace_effectOf_mul (φ : Matrix A A ℂ →ₗ[ℂ] ℂ) (ρ : Matrix A A ℂ) :
    (effectOf φ * ρ).trace = φ ρ := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, effectOf, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have : Matrix.single b a (ρ b a) = ρ b a • Matrix.single b a (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- The Hermitian part of the matrix of a linear functional. -/
noncomputable def hermEffect (φ : Matrix A A ℂ →ₗ[ℂ] ℂ) : Matrix A A ℂ :=
  (2⁻¹ : ℂ) • (effectOf φ + (effectOf φ)ᴴ)

theorem isHermitian_hermEffect (φ : Matrix A A ℂ →ₗ[ℂ] ℂ) : (hermEffect φ).IsHermitian := by
  unfold hermEffect IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  congr 1
  simp

/-- On Hermitian matrices, the Hermitian part of the matrix of `φ` pairs to the real part of `φ`. -/
theorem re_trace_hermEffect_mul (φ : Matrix A A ℂ →ₗ[ℂ] ℂ) {ρ : Matrix A A ℂ}
    (hρ : ρ.IsHermitian) : (hermEffect φ * ρ).trace.re = (φ ρ).re := by
  have h : ((effectOf φ)ᴴ * ρ).trace = star (effectOf φ * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hρ.eq, Matrix.trace_mul_comm]
  rw [hermEffect, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, h,
    trace_effectOf_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.add_im,
    Complex.conj_im]
  norm_num
  ring

open scoped MatrixOrder in
/-- **A positive semidefinite effect below the identity has a Hermitian square root that is a
contraction.** -/
theorem exists_sqrt_contraction {E : Matrix A A ℂ} (hE : E.PosSemidef)
    (hE1 : (1 - E).PosSemidef) :
    ∃ O : Matrix A A ℂ, Oᴴ * O = E ∧ (1 - Oᴴ * O).PosSemidef := by
  have h0 : 0 ≤ E := Matrix.nonneg_iff_posSemidef.2 hE
  refine ⟨CFC.sqrt E, ?_, ?_⟩
  · have hsa : (CFC.sqrt E)ᴴ = CFC.sqrt E := (CFC.sqrt_nonneg E).isSelfAdjoint
    rw [hsa, CFC.sqrt_mul_sqrt_self E h0]
  · have hsa : (CFC.sqrt E)ᴴ = CFC.sqrt E := (CFC.sqrt_nonneg E).isSelfAdjoint
    rw [hsa, CFC.sqrt_mul_sqrt_self E h0]
    exact hE1

end effect

/-! ## The weight of a set of leaves -/

section leaves

variable {A : Type*} [Fintype A] [DecidableEq A] {ι : Type*} {B : ι → Type*} [∀ i, Fintype (B i)]

/-- The weight of the leaves in `S` of a dependent subinstrument on the operator `Z`. -/
noncomputable def leafWeight (p : DSubInstrument A ι B) (S : Set ι) (Z : Matrix A A ℂ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (p.branch i Z).trace.re * S.indicator 1 i

/-- **The weight of the leaves of a composite** sums, over the leaves of the first part, the
weights of the continuation. -/
theorem leafWeight_bind {κ : Type*} {C : κ → Type*} [∀ c, Fintype (C c)]
    (p : DSubInstrument A ι B) (k : (i : ι) → DSubInstrument (B i) κ C) (S : Set κ)
    {Z : Matrix A A ℂ} (hZ : Z.PosSemidef) :
    leafWeight (p.bind k) S Z = ∑' i, leafWeight (k i) S (p.branch i Z) := by
  unfold leafWeight
  have h : ∀ c, ENNReal.ofReal ((p.bind k).branch c Z).trace.re =
      ∑' i, ENNReal.ofReal ((k i).branch c (p.branch i Z)).trace.re := by
    intro c
    rw [DSubInstrument.branch_bind,
      MatrixMap.trace_re_familyBind_apply p.isCPTNIFamily (fun i ↦ (k i).isCPTNIFamily)]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ ((k i).isCPTNIFamily.posSemidef_apply c
        (p.isCPTNIFamily.posSemidef_apply i hZ)).trace_re_nonneg)
      ((p.isCPTNIFamily.comp_eval (fun i ↦ (k i).isCPTNIFamily) c).summable_trace_re_apply hZ)
  simp_rw [h, ← ENNReal.tsum_mul_right]
  exact tsum_comm

variable (S : Set ι) [DecidablePred (· ∈ S)]

/-- The trace of the leaves in `S`, as a linear functional. -/
noncomputable def leafMass (p : DSubInstrument A ι B) : Matrix A A ℂ →ₗ[ℂ] ℂ :=
  MatrixMap.familyTrace fun i ↦ if i ∈ S then p.branch i else 0

theorem leafMass_apply (p : DSubInstrument A ι B) (Z : Matrix A A ℂ) :
    leafMass S p Z = ∑' i, S.indicator (fun i ↦ (p.branch i Z).trace) i := by
  have hf : ∀ ρ, (fun i ↦ ((if i ∈ S then p.branch i else 0) ρ).trace) =
      S.indicator (fun i ↦ (p.branch i ρ).trace) := fun ρ ↦ funext fun i ↦ by
    by_cases hi : i ∈ S <;> simp [hi]
  rw [leafMass, MatrixMap.familyTrace_apply fun ρ ↦ by
    rw [hf]; exact (p.isCPTNIFamily.summable_trace_apply ρ).indicator S, hf]

theorem ofReal_re_leafMass (p : DSubInstrument A ι B) {Z : Matrix A A ℂ} (hZ : Z.PosSemidef) :
    ENNReal.ofReal (leafMass S p Z).re = leafWeight p S Z := by
  have hs := (p.isCPTNIFamily.summable_trace_apply Z).indicator S
  rw [leafMass_apply, Complex.re_tsum hs, ENNReal.ofReal_tsum_of_nonneg]
  · refine tsum_congr fun i ↦ ?_
    by_cases hi : i ∈ S <;> simp [hi]
  · intro i
    by_cases hi : i ∈ S
    · simpa [hi] using (p.isCPTNIFamily.posSemidef_apply i hZ).trace_re_nonneg
    · simp [hi]
  · exact Complex.reCLM.summable hs

theorem re_leafMass_nonneg (p : DSubInstrument A ι B) {Z : Matrix A A ℂ} (hZ : Z.PosSemidef) :
    0 ≤ (leafMass S p Z).re := by
  have hs := (p.isCPTNIFamily.summable_trace_apply Z).indicator S
  rw [leafMass_apply, Complex.re_tsum hs]
  refine tsum_nonneg fun i ↦ ?_
  by_cases hi : i ∈ S
  · simpa [hi] using (p.isCPTNIFamily.posSemidef_apply i hZ).trace_re_nonneg
  · simp [hi]

theorem re_leafMass_le (p : DSubInstrument A ι B) {Z : Matrix A A ℂ} (hZ : Z.PosSemidef) :
    (leafMass S p Z).re ≤ Z.trace.re := by
  have hs := (p.isCPTNIFamily.summable_trace_apply Z).indicator S
  rw [leafMass_apply, Complex.re_tsum hs]
  refine le_trans ?_ (p.isCPTNIFamily.tsum_trace_re_apply_le hZ)
  refine Summable.tsum_le_tsum (fun i ↦ ?_) (Complex.reCLM.summable hs)
    (p.isCPTNIFamily.summable_trace_re_apply hZ)
  by_cases hi : i ∈ S
  · simp [hi]
  · simpa [hi] using (p.isCPTNIFamily.posSemidef_apply i hZ).trace_re_nonneg

/-- **The weight of a set of leaves is the trace pairing with a contraction**: there is a
contraction `O` with `tr (O Z Oᴴ)` the weight of the leaves in `S` on every positive
semidefinite `Z`. -/
theorem exists_leafObservable (p : DSubInstrument A ι B) :
    ∃ O : Matrix A A ℂ, (1 - Oᴴ * O).PosSemidef ∧
      ∀ Z : Matrix A A ℂ, Z.PosSemidef →
        ENNReal.ofReal (MatrixMap.conj O Z).trace.re = leafWeight p S Z := by
  set E := hermEffect (leafMass S p)
  have hE : E.PosSemidef := (isHermitian_hermEffect _).posSemidef_of_trace_mul_re_nonneg
    fun ρ hρ ↦ by
      rw [re_trace_hermEffect_mul _ hρ.isHermitian]
      exact re_leafMass_nonneg S p hρ
  have hE1 : (1 - E).PosSemidef :=
    (isHermitian_one.sub (isHermitian_hermEffect _)).posSemidef_of_trace_mul_re_nonneg
      fun ρ hρ ↦ by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
          re_trace_hermEffect_mul _ hρ.isHermitian, sub_nonneg]
        exact re_leafMass_le S p hρ
  obtain ⟨O, hOE, hO⟩ := exists_sqrt_contraction hE hE1
  refine ⟨O, hO, fun Z hZ ↦ ?_⟩
  rw [MatrixMap.conj_apply, Matrix.trace_mul_cycle, hOE,
    re_trace_hermEffect_mul _ hZ.isHermitian, ofReal_re_leafMass S p hZ]

end leaves

/-! ## The hop -/

section hop

universe u v w u₁ v₁

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (I : L.Interp)
  {X Y : QReg → Type w} {A : QReg}

/-- The law of an event is the weight of the leaves observed in it. -/
theorem evalDistMap_eq_leafWeight (R : QuantumRuntime spec) {γ : Type*} [MeasurableSpace γ]
    (x : QuantumComp L spec X A) (ρ : SubState A) (f : (Σ u, X u) → γ) {s : Set γ}
    (hs : MeasurableSet s) :
    R.evalDistMap I x ρ f s = leafWeight (R.run I x) (f ⁻¹' s) (ρ.matrix ⊗ₖ R.init.matrix) := by
  rw [QuantumRuntime.evalDistMap_apply _ _ _ _ _ hs, leafWeight]
  refine tsum_congr fun p ↦ ?_
  rw [QuantumRuntime.matrix_jointPost]
  by_cases hp : f p ∈ s
  · simp [hp]
  · simp [hp]

variable {D : QReg} {s₀ s₁ : ∀ i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
  {U W : ∀ i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
  (σ : SubState D)
  (hU : ∀ i r, (s₀ i).branch r = MatrixMap.conj (U i r))
  (hW : ∀ i r, (s₁ i).branch r = MatrixMap.conj (W i r))

include hU hW

/-- **A hop at a point of a program.** Two programs share a prefix `x` and continue with `k₁`
and `k₂`. If at every leaf of the prefix run against a second runtime the two continuations,
run against the first runtime, give the same weight to an event, then the square roots of the
laws of the event against the first runtime differ by at most twice the hybrid distance of the
two runtimes along the prefix: the sum over the prefix's calls of the square roots of the Kraus
weights of `U - W` on their inputs in the run against the first runtime. -/
theorem rpow_inv_two_evalDistMap_bind_le {γ : Type*} [MeasurableSpace γ]
    (x : QuantumComp L spec X A) (k₁ k₂ : ∀ u, X u → QuantumComp L spec Y u) (ρ : SubState A)
    (f : (Σ u, Y u) → γ) {s : Set γ} (hs : MeasurableSet s)
    (hfix : ∀ p : Σ u, X u,
      leafWeight ((QuantumRuntime.mk D σ s₀).run I (k₁ p.1 p.2)) (f ⁻¹' s)
          (((QuantumRuntime.mk D σ s₁).run I x).branch p (ρ.matrix ⊗ₖ σ.matrix)) =
        leafWeight ((QuantumRuntime.mk D σ s₀).run I (k₂ p.1 p.2)) (f ⁻¹' s)
          (((QuantumRuntime.mk D σ s₁).run I x).branch p (ρ.matrix ⊗ₖ σ.matrix))) :
    (QuantumRuntime.mk D σ s₀).evalDistMap I (x.bind k₁) ρ f s ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.mk D σ s₀).evalDistMap I (x.bind k₂) ρ f s ^ (2⁻¹ : ℝ) +
        2 * ∑' j, (QuantumRuntime.mk D σ s₀).queryWeight I
          (QuantumRuntime.krausWeight fun i r ↦ U i r - W i r) x (ρ.matrix ⊗ₖ σ.matrix) j ^
            (2⁻¹ : ℝ) := by
  classical
  have hZ : (ρ.matrix ⊗ₖ σ.matrix).PosSemidef := (ρ.prod σ).posSemidef
  have hlaw : ∀ k : ∀ u, X u → QuantumComp L spec Y u,
      (QuantumRuntime.mk D σ s₀).evalDistMap I (x.bind k) ρ f s =
        ∑' p, leafWeight ((QuantumRuntime.mk D σ s₀).run I (k p.1 p.2)) (f ⁻¹' s)
          (((QuantumRuntime.mk D σ s₀).run I x).branch p (ρ.matrix ⊗ₖ σ.matrix)) := by
    intro k
    rw [evalDistMap_eq_leafWeight I _ _ ρ f hs, QuantumRuntime.run_bind, leafWeight_bind _ _ _ hZ]
  choose O₁ hO₁ hw₁ using fun p : Σ u, X u ↦
    exists_leafObservable (f ⁻¹' s) ((QuantumRuntime.mk D σ s₀).run I (k₁ p.1 p.2))
  choose O₂ hO₂ hw₂ using fun p : Σ u, X u ↦
    exists_leafObservable (f ⁻¹' s) ((QuantumRuntime.mk D σ s₀).run I (k₂ p.1 p.2))
  have h1 := QuantumRuntime.rpow_inv_two_tsum_trace_conj_run_le I σ σ hU hW x O₁ hO₁ hZ
  have h2 := QuantumRuntime.rpow_inv_two_tsum_trace_conj_run_le' I σ σ hU hW x O₂ hO₂ hZ
  have hpos₀ : ∀ p, (((QuantumRuntime.mk D σ s₀).run I x).branch p
      (ρ.matrix ⊗ₖ σ.matrix)).PosSemidef := fun p ↦
    ((QuantumRuntime.mk D σ s₀).run I x).posSemidef_branch_apply p hZ
  have hpos₁ : ∀ p, (((QuantumRuntime.mk D σ s₁).run I x).branch p
      (ρ.matrix ⊗ₖ σ.matrix)).PosSemidef := fun p ↦
    ((QuantumRuntime.mk D σ s₁).run I x).posSemidef_branch_apply p hZ
  simp only [fun p ↦ hw₁ p _ (hpos₀ p), fun p ↦ hw₁ p _ (hpos₁ p)] at h1
  simp only [fun p ↦ hw₂ p _ (hpos₀ p), fun p ↦ hw₂ p _ (hpos₁ p)] at h2
  rw [hlaw k₁, hlaw k₂]
  simp only [hfix] at h1
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add h2 le_rfl
    _ = _ := by rw [add_assoc, two_mul]

end hop

end leanSphincs.Quantum

end
