module

public import Quantum.RowsWeight
public import Quantum.LazyAgreement

@[expose] public section

/-!
# Decompositions into rows for programs calling allowed ports only

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6). The decompositions of a
runtime into rows (`evalDistMap_eq_sum_of_rows`, `queryWeight_eq_sum_of_rows`) ask the rows to
intertwine every step. The free-key route decomposes the purified hardwired runtime along the
key of one cell, whose program port does not intertwine; the game never programs that cell, so
the decompositions are restated for programs calling **allowed ports only** (`CallsOnly`), with
the intertwining asked at the allowed ports (`simulation_of_callsOnly`,
`evalDistMap_eq_sum_of_rows_of_callsOnly`, `queryWeight_eq_sum_of_rows_of_callsOnly`). The
weights are compared on positive semidefinite inputs only.

Status: no security theorem is proved here.
-/

open Matrix MeasureTheory
open scoped Kronecker ENNReal NNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (I : L.Interp)
  {X : QReg → Type w} {A : QReg}

/-- **Simulation on the allowed ports.** If every step of `R₂` at an allowed port after
`id ⊗ V` is `id ⊗ V` after the matching step of `R₁`, the runs of a program calling allowed ports
only intertwine through `id ⊗ V`. -/
theorem intertwines_run_of_callsOnly {R₁ R₂ : QuantumRuntime spec} {V : MatrixMap R₁.D R₂.D}
    (Allowed : spec.Port → Prop) [DecidablePred Allowed]
    (h : ∀ i, Allowed i → ∀ r, (R₂.step i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (R₁.step i).branch r)
    (x : QuantumComp L spec X A) (hx : CallsOnly Allowed x) :
    DSubInstrument.Intertwines (V.amplifyLeft A) (fun p : Σ u, X u ↦ V.amplifyLeft p.1)
      (R₁.run I x) (R₂.run I x) := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    exact DSubInstrument.Intertwines.ret (B := fun p : Σ u, X u ↦ p.1 × R₁.D)
      (B' := fun p : Σ u, X u ↦ p.1 × R₂.D) (fun p ↦ V.amplifyLeft p.1) ⟨_, y⟩
  | primBind _ o k ih =>
    rw [run_primBind, run_primBind]
    exact (DSubInstrument.Intertwines.frame_amplifyLeft (I o) V).bind fun b ↦
      ih b ((callsOnly_primBind_iff Allowed o k).1 hx b)
  | queryBind _ i E ℓ k ih =>
    rw [run_queryBind, run_queryBind]
    obtain ⟨hi, hk⟩ := (callsOnly_queryBind_iff Allowed i E ℓ k).1 hx
    exact (intertwines_queryStep (fun r ↦ h i hi r) E ℓ).bind fun r ↦ ih r (hk r)

theorem simulation_of_callsOnly {R₁ R₂ : QuantumRuntime spec} {V : MatrixMap R₁.D R₂.D}
    (Allowed : spec.Port → Prop) [DecidablePred Allowed]
    (h : ∀ i, Allowed i → ∀ r, (R₂.step i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (R₁.step i).branch r)
    (x : QuantumComp L spec X A) (hx : CallsOnly Allowed x) (p : Σ u, X u) :
    (R₂.run I x).branch p ∘ₗ V.amplifyLeft A = V.amplifyLeft p.1 ∘ₗ (R₁.run I x).branch p :=
  intertwines_run_of_callsOnly I Allowed h x hx p

/-- **The law across a decomposition into rows**, for programs calling allowed ports only. -/
theorem evalDistMap_eq_sum_of_rows_of_callsOnly {Ω : Type*} [Fintype Ω]
    (E : QuantumRuntime spec) (F : Ω → QuantumRuntime spec) (M : ∀ ω, Matrix (F ω).D E.D ℂ)
    (c : Ω → ℝ≥0) (hM : ∑ ω, (M ω)ᴴ * M ω = 1) (Allowed : spec.Port → Prop)
    [DecidablePred Allowed]
    (hstep : ∀ ω i, Allowed i → ∀ r, ((F ω).step i).branch r ∘ₗ
        (MatrixMap.conj (M ω)).amplifyLeft (spec.In i) =
      (MatrixMap.conj (M ω)).amplifyLeft (spec.Out i) ∘ₗ (E.step i).branch r)
    (hinit : ∀ ω, MatrixMap.conj (M ω) E.init.matrix = ((c ω : ℝ) : ℂ) • (F ω).init.matrix)
    (x : QuantumComp L spec X A) (hx : CallsOnly Allowed x) (ρ : SubState A) {γ : Type*}
    [MeasurableSpace γ] (f : (Σ u, X u) → γ) :
    E.evalDistMap I x ρ f = ∑ ω, (c ω : ℝ≥0∞) • (F ω).evalDistMap I x ρ f := by
  have htr (p : Σ u, X u) : (E.jointPost I x ρ p).matrix.trace =
      ∑ ω, ((c ω : ℝ) : ℂ) * ((F ω).jointPost I x ρ p).matrix.trace := by
    rw [← MatrixMap.sum_trace_amplifyLeft_conj M hM]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hsim := simulation_of_callsOnly (R₁ := E) (R₂ := F ω) (V := MatrixMap.conj (M ω)) I
      Allowed (hstep ω) x hx p
    have h' := LinearMap.congr_fun hsim (ρ.matrix ⊗ₖ E.init.matrix)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_kronecker, hinit,
      kronecker_smul, map_smul] at h'
    rw [QuantumRuntime.matrix_jointPost, QuantumRuntime.matrix_jointPost, ← h', Matrix.trace_smul,
      smul_eq_mul]
  refine Measure.ext fun s hs ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply, QuantumRuntime.evalDistMap_apply _ _ _ _ _ hs]
  simp only [smul_apply, smul_eq_mul, QuantumRuntime.evalDistMap_apply _ _ _ _ _ hs,
    htr, Complex.re_sum, Complex.re_ofReal_mul, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine tsum_congr fun p ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [ENNReal.ofReal_mul (c ω).coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_assoc]
  · exact fun ω _ ↦ mul_nonneg (c ω).coe_nonneg (SubState.trace_re_nonneg _)

/-- **Query weights across a decomposition into rows**, for programs calling allowed ports only,
with the weights compared on positive semidefinite inputs. -/
theorem queryWeight_eq_sum_of_rows_of_callsOnly {Ω : Type*} [Fintype Ω]
    (E : QuantumRuntime spec) (F : Ω → QuantumRuntime spec) (M : ∀ ω, Matrix (F ω).D E.D ℂ)
    (c : Ω → ℝ≥0) (Allowed : spec.Port → Prop) [DecidablePred Allowed]
    (hstep : ∀ ω i, Allowed i → ∀ r, ((F ω).step i).branch r ∘ₗ
        (MatrixMap.conj (M ω)).amplifyLeft (spec.In i) =
      (MatrixMap.conj (M ω)).amplifyLeft (spec.Out i) ∘ₗ (E.step i).branch r)
    (hinit : ∀ ω, MatrixMap.conj (M ω) E.init.matrix = ((c ω : ℝ) : ℂ) • (F ω).init.matrix)
    (wE : ∀ i, Matrix (spec.In i × E.D) (spec.In i × E.D) ℂ → ℝ≥0∞)
    (wF : ∀ ω i, Matrix (spec.In i × (F ω).D) (spec.In i × (F ω).D) ℂ → ℝ≥0∞)
    (hw : ∀ i σ, σ.PosSemidef →
      wE i σ = ∑ ω, wF ω i ((MatrixMap.conj (M ω)).amplifyLeft (spec.In i) σ))
    (hwF : ∀ ω i (c : ℝ≥0) σ, wF ω i (((c : ℝ) : ℂ) • σ) = c * wF ω i σ)
    (x : QuantumComp L spec X A) (hx : CallsOnly Allowed x) (ρ : SubState A) (j : ℕ) :
    E.queryWeight I wE x (ρ.matrix ⊗ₖ E.init.matrix) j =
      ∑ ω, (c ω : ℝ≥0∞) * (F ω).queryWeight I (wF ω) x (ρ.matrix ⊗ₖ (F ω).init.matrix) j := by
  have key : ∀ {A : QReg} (x : QuantumComp L spec X A), CallsOnly Allowed x →
      ∀ (σ : Matrix (A × E.D) (A × E.D) ℂ), σ.PosSemidef → ∀ j : ℕ,
        E.queryWeight I wE x σ j =
          ∑ ω, (F ω).queryWeight I (wF ω) x ((MatrixMap.conj (M ω)).amplifyLeft A σ) j := by
    intro A x
    induction x using QuantumComp.inductionOn with
    | pure _ _ =>
      intro _ σ _ j
      simp
    | primBind _ o k ih =>
      intro hx σ hσ j
      simp only [queryWeight_primBind]
      rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
      refine tsum_congr fun b ↦ ?_
      rw [ih b ((callsOnly_primBind_iff Allowed o k).1 hx b) _
        (((I o).frame E.D).posSemidef_branch_apply b hσ)]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have h := LinearMap.congr_fun
        (DSubInstrument.Intertwines.frame_amplifyLeft (I o) (MatrixMap.conj (M ω)) b) σ
      simp only [LinearMap.comp_apply] at h
      rw [h]
    | queryBind _ i E' ℓ k ih =>
      intro hx σ hσ j
      obtain ⟨hi, hk⟩ := (callsOnly_queryBind_iff Allowed i E' ℓ k).1 hx
      cases j with
      | zero =>
        simp only [queryWeight_queryBind_zero]
        rw [hw i _ (posSemidef_callInput ℓ hσ)]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        have h1 := LinearMap.congr_fun
          (intertwines_relabel_queryEquivIn (MatrixMap.conj (M ω)) ℓ ()) σ
        have h2 := LinearMap.congr_fun (MatrixMap.traceRight_comp_amplify
          (Φ := (MatrixMap.conj (M ω)).amplifyLeft (spec.In i)) (R := E'))
          ((SubInstrument.relabel (queryEquivIn ℓ E.D)).branch () σ)
        simp only [callInput, LinearMap.comp_apply] at h1 h2 ⊢
        rw [h1, h2]
      | succ j =>
        simp only [queryWeight_queryBind_succ]
        rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        refine tsum_congr fun r ↦ ?_
        rw [ih r (hk r) _ ((E.queryStep i E' ℓ).posSemidef_branch_apply r hσ)]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        have h := LinearMap.congr_fun
          (intertwines_queryStep (R₁ := E) (R₂ := F ω) (V := MatrixMap.conj (M ω))
            (fun r ↦ hstep ω i hi r) E' ℓ r) σ
        simp only [LinearMap.comp_apply] at h
        rw [h]
  rw [key x hx (ρ.matrix ⊗ₖ E.init.matrix) (ρ.prod E.init).posSemidef]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [MatrixMap.amplifyLeft_kronecker, hinit, Matrix.kronecker_smul,
    queryWeight_smul I (F ω) (hwF ω) x (c ω)]

end leanSphincs.Quantum
