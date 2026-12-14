module

public import Model.Quantum.Oracles

@[expose] public section

/-!
# Splitting a measured direct query by its input

A classical direct query (`measureAndAnswer f`), called from an arbitrary program register `A`
through the relabellings of `QuantumRuntime.queryStep` and framed by the program's remainder `E`
and the runtime register `U`, measures the input register in the computational basis and then
translates the response register by `f x`. Its unique branch is therefore a finite sum over the
measured input `x` of completely positive branches `splitBranch ℓ x (f x)`, each depending on `f`
only through the single value `f x`. The trace of `splitBranch ℓ x y ρ` is `tr (inProj ℓ x * ρ)`,
which depends neither on `y` nor on `f`, and these traces sum to `tr ρ`.

The RPM specializations cover both the forward port (`f = π`) and the inverse port
(`f = π.symm`) of `classicalRpmOracle`, alone and inside `runtimeOf`.
-/

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace leanSphincs.QuantumGame.Reverse

open _root_.Quantum Spec

section Generic

variable {D Y A E : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

/-- A measured query called through `ℓ`, framed by the remainder `E` and the runtime register:
literally the body of `QuantumRuntime.queryStep` for the step `(measureAndAnswer f).frame Unit`. -/
noncomputable def splitStep (f : D → Y) (ℓ : A ≃ (D × Y) × E) :
    SubInstrument (A × Unit) (((D × Y) × E) × Unit) Unit :=
  (SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ Unit)).bind fun _ ↦
    (((measureAndAnswer f).frame Unit).frame E).bind fun r ↦
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut (D × Y) Unit E)).bind fun _ ↦
        SubInstrument.pure r

/-- The basis matrix that brings the query register forward. -/
noncomputable def inMatrix (ℓ : A ≃ (D × Y) × E) :
    Matrix (((D × Y) × Unit) × E) (A × Unit) ℂ :=
  basisMatrix (QuantumRuntime.queryEquivIn ℓ Unit)

/-- The basis matrix that puts the remainder back. -/
noncomputable def outMatrix : Matrix (((D × Y) × E) × Unit) (((D × Y) × Unit) × E) ℂ :=
  basisMatrix (QuantumRuntime.queryEquivOut (D × Y) Unit E)

/-- Project the input onto `x`, then add `f` into the response. -/
noncomputable def coreKraus (f : D → Y) (x : D) : Matrix (D × Y) (D × Y) ℂ :=
  basisMatrix (oracleEquiv f) * (Matrix.single x x (1 : ℂ) ⊗ₖ (1 : Matrix Y Y ℂ))

/-- The Kraus operator of input `x` with response shift `y`. -/
noncomputable def splitKraus (ℓ : A ≃ (D × Y) × E) (x : D) (y : Y) :
    Matrix (((D × Y) × E) × Unit) (A × Unit) ℂ :=
  outMatrix * ((coreKraus (fun _ ↦ y) x ⊗ₖ (1 : Matrix Unit Unit ℂ)) ⊗ₖ (1 : Matrix E E ℂ)) *
    inMatrix ℓ

/-- The branch of input `x` with response shift `y`. -/
noncomputable def splitBranch (ℓ : A ≃ (D × Y) × E) (x : D) (y : Y) :
    MatrixMap (A × Unit) (((D × Y) × E) × Unit) :=
  MatrixMap.conj (splitKraus ℓ x y)

/-- The projection onto query input `x`, pulled back to the program register. -/
noncomputable def inProj (ℓ : A ≃ (D × Y) × E) (x : D) : Matrix (A × Unit) (A × Unit) ℂ :=
  (inMatrix ℓ)ᴴ * (((Matrix.single x x (1 : ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ
    (1 : Matrix Unit Unit ℂ)) ⊗ₖ (1 : Matrix E E ℂ)) * inMatrix ℓ

theorem coreKraus_apply_self (f : D → Y) (x : D) :
    coreKraus f x = coreKraus (fun _ ↦ f x) x := by
  ext p q
  simp only [coreKraus, basisMatrix_equiv_mul_apply, oracleEquiv_symm_apply]
  by_cases h : p.1 = x
  · simp [h]
  · simp [Ne.symm h]

theorem branch_measureAndAnswer (f : D → Y) :
    (measureAndAnswer f).branch () = ∑ x, MatrixMap.conj (coreKraus f x) := by
  rw [measureAndAnswer, DSubInstrument.branch_bind_unit, SubInstrument.branch_relabel,
    DSubInstrument.branch_frame_apply, DSubInstrument.classical,
    DSubInstrument.branch_map_apply_univ]
  refine LinearMap.ext fun ρ ↦ ?_
  simp only [dite_true, cast_eq, DSubInstrument.branch_ofKraus_apply, MatrixMap.amplify_sum,
    MatrixMap.amplify_conj, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, coreKraus,
    MatrixMap.conj_mul, id]

/-- **The split.** The branch of a measured query is the sum over inputs `x` of the branches
`splitBranch ℓ x (f x)`. -/
theorem branch_splitStep (f : D → Y) (ℓ : A ≃ (D × Y) × E) :
    (splitStep f ℓ).branch () = ∑ x, splitBranch ℓ x (f x) := by
  rw [splitStep, DSubInstrument.branch_bind_unit, DSubInstrument.branch_bind_unit,
    DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, SubInstrument.branch_relabel,
    SubInstrument.branch_relabel, DSubInstrument.branch_frame_apply,
    DSubInstrument.branch_frame_apply, branch_measureAndAnswer, MatrixMap.amplify_sum,
    MatrixMap.amplify_sum]
  refine LinearMap.ext fun ρ ↦ ?_
  simp only [MatrixMap.amplify_conj, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [splitBranch, splitKraus, MatrixMap.conj_mul, MatrixMap.conj_mul, ← coreKraus_apply_self]
  rfl

theorem splitBranch_apply_sum (f : D → Y) (ℓ : A ≃ (D × Y) × E) (ρ : Matrix (A × Unit) (A × Unit) ℂ) :
    (splitStep f ℓ).branch () ρ = ∑ x, splitBranch ℓ x (f x) ρ := by
  rw [branch_splitStep, LinearMap.sum_apply]

theorem lossless_splitStep (f : D → Y) (ℓ : A ≃ (D × Y) × E) : (splitStep f ℓ).Lossless :=
  (SubInstrument.lossless_relabel _).bind fun _ ↦
    (((((DSubInstrument.lossless_classical _ _).frame Y).bind fun _ ↦
      SubInstrument.lossless_relabel _).frame Unit).frame E).bind fun _ ↦
      (SubInstrument.lossless_relabel _).bind fun _ ↦ DSubInstrument.lossless_ret _ _

theorem isCP_splitBranch (ℓ : A ≃ (D × Y) × E) (x : D) (y : Y) : (splitBranch ℓ x y).IsCP :=
  MatrixMap.isCP_conj _

theorem posSemidef_splitBranch (ℓ : A ≃ (D × Y) × E) (x : D) (y : Y)
    {ρ : Matrix (A × Unit) (A × Unit) ℂ} (hρ : ρ.PosSemidef) : (splitBranch ℓ x y ρ).PosSemidef :=
  (isCP_splitBranch ℓ x y).posSemidef hρ

theorem conjTranspose_coreKraus_mul (f : D → Y) (x : D) :
    (coreKraus f x)ᴴ * coreKraus f x = Matrix.single x x (1 : ℂ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [coreKraus, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (basisMatrix _)ᴴ,
    conjTranspose_basisMatrix_mul_self (Equiv.injective _), Matrix.one_mul,
    conjTranspose_kronecker, conjTranspose_one, conjTranspose_single, star_one,
    ← mul_kronecker_mul, single_mul_single_same, mul_one, Matrix.one_mul]

theorem conjTranspose_splitKraus_mul (ℓ : A ≃ (D × Y) × E) (x : D) (y : Y) :
    (splitKraus ℓ x y)ᴴ * splitKraus ℓ x y = inProj ℓ x := by
  rw [splitKraus, inProj, conjTranspose_mul, conjTranspose_mul]
  have hout : (outMatrix (D := D) (Y := Y) (E := E))ᴴ * outMatrix (D := D) (Y := Y) (E := E) =
      1 := conjTranspose_basisMatrix_mul_self (Equiv.injective _)
  calc _ = (inMatrix ℓ)ᴴ * ((((coreKraus (fun _ ↦ y) x)ᴴ * coreKraus (fun _ ↦ y) x) ⊗ₖ
        ((1 : Matrix Unit Unit ℂ)ᴴ * 1)) ⊗ₖ ((1 : Matrix E E ℂ)ᴴ * 1)) * inMatrix ℓ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc outMatrixᴴ, hout, Matrix.one_mul, ← Matrix.mul_assoc _ _ (inMatrix ℓ),
          conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
          ← mul_kronecker_mul]
    _ = _ := by rw [conjTranspose_coreKraus_mul, conjTranspose_one, conjTranspose_one,
        Matrix.one_mul, Matrix.one_mul]

/-- **The trace of a split branch** depends only on the input `x`, not on the response shift. -/
theorem trace_splitBranch (ℓ : A ≃ (D × Y) × E) (x : D) (y : Y)
    (ρ : Matrix (A × Unit) (A × Unit) ℂ) :
    (splitBranch ℓ x y ρ).trace = (inProj ℓ x * ρ).trace := by
  rw [splitBranch, MatrixMap.trace_conj_apply, conjTranspose_splitKraus_mul]

theorem trace_re_inProj_mul_nonneg (ℓ : A ≃ (D × Y) × E) (x : D)
    {ρ : Matrix (A × Unit) (A × Unit) ℂ} (hρ : ρ.PosSemidef) : 0 ≤ (inProj ℓ x * ρ).trace.re := by
  rw [← trace_splitBranch ℓ x 0]
  exact (posSemidef_splitBranch ℓ x 0 hρ).trace_re_nonneg

/-- **The input traces sum to the trace.** -/
theorem sum_trace_inProj_mul (ℓ : A ≃ (D × Y) × E) (ρ : Matrix (A × Unit) (A × Unit) ℂ) :
    ∑ x, (inProj ℓ x * ρ).trace = ρ.trace := by
  have h := (lossless_splitStep (fun _ : D ↦ (0 : Y)) ℓ).tsum_trace_eq ρ
  rw [tsum_fintype, Fintype.sum_unique, splitBranch_apply_sum, trace_sum] at h
  simpa only [trace_splitBranch] using h

theorem sum_trace_splitBranch (ℓ : A ≃ (D × Y) × E) (y : D → Y)
    (ρ : Matrix (A × Unit) (A × Unit) ℂ) : ∑ x, (splitBranch ℓ x (y x) ρ).trace = ρ.trace := by
  simp only [trace_splitBranch, sum_trace_inProj_mul]

theorem trace_re_splitBranch_le (ℓ : A ≃ (D × Y) × E) (x : D) (y : Y)
    {ρ : Matrix (A × Unit) (A × Unit) ℂ} (hρ : ρ.PosSemidef) :
    (splitBranch ℓ x y ρ).trace.re ≤ ρ.trace.re := by
  rw [trace_splitBranch, ← sum_trace_inProj_mul ℓ ρ, Complex.re_sum]
  exact Finset.single_le_sum (fun x' _ ↦ trace_re_inProj_mul_nonneg ℓ x' hρ) (Finset.mem_univ x)

/-- The substate left on input `x` with response shift `y`. -/
noncomputable def splitPost (ℓ : A ≃ (D × Y) × E) (x : D) (y : Y) (ρ : SubState (A × Unit)) :
    SubState (((D × Y) × E) × Unit) where
  matrix := splitBranch ℓ x y ρ.matrix
  posSemidef := posSemidef_splitBranch ℓ x y ρ.posSemidef
  trace_re_le_one := (trace_re_splitBranch_le ℓ x y ρ.posSemidef).trans ρ.trace_re_le_one

@[simp]
theorem matrix_splitPost (ℓ : A ≃ (D × Y) × E) (x : D) (y : Y) (ρ : SubState (A × Unit)) :
    (splitPost ℓ x y ρ).matrix = splitBranch ℓ x y ρ.matrix :=
  rfl

/-- The mass of input `x`: no response shift, no oracle. -/
noncomputable def inMass (ℓ : A ≃ (D × Y) × E) (x : D) (ρ : SubState (A × Unit)) : ℝ≥0∞ :=
  ENNReal.ofReal (inProj ℓ x * ρ.matrix).trace.re

theorem ofReal_trace_splitPost (ℓ : A ≃ (D × Y) × E) (x : D) (y : Y) (ρ : SubState (A × Unit)) :
    ENNReal.ofReal (splitPost ℓ x y ρ).matrix.trace.re = inMass ℓ x ρ := by
  rw [matrix_splitPost, trace_splitBranch, inMass]

theorem sum_inMass (ℓ : A ≃ (D × Y) × E) (ρ : SubState (A × Unit)) :
    ∑ x, inMass ℓ x ρ = ENNReal.ofReal ρ.matrix.trace.re := by
  rw [← sum_trace_inProj_mul ℓ ρ.matrix, Complex.re_sum,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ trace_re_inProj_mul_nonneg ℓ x ρ.posSemidef]
  rfl

theorem sum_inMass_le (ℓ : A ≃ (D × Y) × E) (ρ : SubState (A × Unit)) :
    ∑ x, inMass ℓ x ρ ≤ ENNReal.ofReal ρ.matrix.trace.re :=
  (sum_inMass ℓ ρ).le

end Generic

/-- Outcome measures are additive in the input substate. -/
theorem outcomeMeasure_eq_sum_of_matrix {M ι κ : Type*} [Fintype M] [Fintype ι]
    {C : κ → Type*} [∀ c, Fintype (C c)] [MeasurableSpace κ] (p : DSubInstrument M κ C)
    (ρ : SubState M) (σ : ι → SubState M) (h : ρ.matrix = ∑ i, (σ i).matrix) :
    p.outcomeMeasure ρ = ∑ i, p.outcomeMeasure (σ i) := by
  ext t ht
  rw [FunLike.coe_sum, Finset.sum_apply, DSubInstrument.outcomeMeasure_apply _ _ ht]
  simp_rw [DSubInstrument.outcomeMeasure_apply _ _ ht]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine tsum_congr fun c ↦ ?_
  rw [h, map_sum, trace_sum, Complex.re_sum,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ p.trace_re_branch_apply_nonneg c (σ i).posSemidef,
    Finset.sum_mul]

section Generic

variable {D Y A E : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

theorem post_splitStep_matrix (f : D → Y) (ℓ : A ≃ (D × Y) × E) (ρ : SubState (A × Unit)) :
    ((splitStep f ℓ).post ρ ()).matrix = ∑ x, (splitPost ℓ x (f x) ρ).matrix := by
  rw [DSubInstrument.matrix_post, splitBranch_apply_sum]
  rfl

/-- **The split, observed.** Any continuation after a measured query sees the sum over inputs of
the split substates. -/
theorem outcomeMeasure_bind_splitStep {κ : Type*} [MeasurableSpace κ] {C : κ → Type*}
    [∀ c, Fintype (C c)] (f : D → Y) (ℓ : A ≃ (D × Y) × E)
    (k : Unit → DSubInstrument (((D × Y) × E) × Unit) κ C) (ρ : SubState (A × Unit)) :
    (DSubInstrument.bind (splitStep f ℓ) k).outcomeMeasure ρ =
      ∑ x, (k ()).outcomeMeasure (splitPost ℓ x (f x) ρ) := by
  rw [DSubInstrument.outcomeMeasure_bind_unit]
  exact outcomeMeasure_eq_sum_of_matrix _ _ _ (post_splitStep_matrix f ℓ ρ)

end Generic

/-! ## The RPM ports -/

section Rpm

variable {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]

theorem queryStep_classicalRpmOracle_false (π : Equiv.Perm S) {A : QReg} (E : QReg)
    (ℓ : A ≃ (directSpec (rpmReg S)).In false × E) :
    (classicalRpmOracle π).queryStep false E ℓ = splitStep (⇑π) ℓ :=
  rfl

theorem queryStep_classicalRpmOracle_true (π : Equiv.Perm S) {A : QReg} (E : QReg)
    (ℓ : A ≃ (directSpec (rpmReg S)).In true × E) :
    (classicalRpmOracle π).queryStep true E ℓ = splitStep (⇑π.symm) ℓ :=
  rfl

theorem queryStep_runtimeOf_false (π : Equiv.Perm S) (sign : Req → Resp) {A : QReg}
    (E : QReg) (ℓ : A ≃ (spec (rpmReg S)).In (.direct false) × E) :
    (runtimeOf (classicalRpmOracle π) sign).queryStep (.direct false) E ℓ = splitStep (⇑π) ℓ :=
  rfl

theorem queryStep_runtimeOf_true (π : Equiv.Perm S) (sign : Req → Resp) {A : QReg}
    (E : QReg) (ℓ : A ≃ (spec (rpmReg S)).In (.direct true) × E) :
    (runtimeOf (classicalRpmOracle π) sign).queryStep (.direct true) E ℓ =
      splitStep (⇑π.symm) ℓ :=
  rfl

/-- The forward port, inside the game runtime, followed by any continuation. -/
theorem outcomeMeasure_bind_queryStep_false {κ : Type*} [MeasurableSpace κ] {C : κ → Type*}
    [∀ c, Fintype (C c)] (π : Equiv.Perm S) (sign : Req → Resp) {A : QReg} (E : QReg)
    (ℓ : A ≃ (spec (rpmReg S)).In (.direct false) × E)
    (k : (spec (rpmReg S)).Result (.direct false) →
      DSubInstrument (((spec (rpmReg S)).Out (.direct false) × E) ×
        (runtimeOf (classicalRpmOracle π) sign).D) κ C)
    (ρ : SubState (A × (runtimeOf (classicalRpmOracle π) sign).D)) :
    (DSubInstrument.bind ((runtimeOf (classicalRpmOracle π) sign).queryStep (.direct false) E ℓ)
      k).outcomeMeasure ρ = ∑ x, (k ()).outcomeMeasure (splitPost ℓ x (π x) ρ) :=
  outcomeMeasure_bind_splitStep (⇑π) ℓ k ρ

/-- The inverse port, inside the game runtime, followed by any continuation. -/
theorem outcomeMeasure_bind_queryStep_true {κ : Type*} [MeasurableSpace κ] {C : κ → Type*}
    [∀ c, Fintype (C c)] (π : Equiv.Perm S) (sign : Req → Resp) {A : QReg} (E : QReg)
    (ℓ : A ≃ (spec (rpmReg S)).In (.direct true) × E)
    (k : (spec (rpmReg S)).Result (.direct true) →
      DSubInstrument (((spec (rpmReg S)).Out (.direct true) × E) ×
        (runtimeOf (classicalRpmOracle π) sign).D) κ C)
    (ρ : SubState (A × (runtimeOf (classicalRpmOracle π) sign).D)) :
    (DSubInstrument.bind ((runtimeOf (classicalRpmOracle π) sign).queryStep (.direct true) E ℓ)
      k).outcomeMeasure ρ = ∑ x, (k ()).outcomeMeasure (splitPost ℓ x (π.symm x) ρ) :=
  outcomeMeasure_bind_splitStep (⇑π.symm) ℓ k ρ

end Rpm

end leanSphincs.QuantumGame.Reverse
