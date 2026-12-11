module

public import Quantum.HiddenHybrid

@[expose] public section

/-!
# Query weights across a decomposition into rows

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6). The law of a program against
a runtime `E` is a weighted sum of its laws against runtimes `F ω` when operators `M ω` from the
register of `E` to the registers of the `F ω` resolve the identity and intertwine the steps
(`evalDistMap_eq_sum_of_rows`, `Quantum/SpongeCompressed.lean`). The free-key route needs the
same decomposition for the **query weights** of the calls (`QuantumRuntime.queryWeight`): the
weight of the `j`-th call against `E` is the weighted sum of the weights against the `F ω`,
for weights on `E` that are the sums of the weights on the `F ω` through the `M ω`
(`queryWeight_eq_sum_of_rows`). The weights scale with the state (`queryWeight_smul`).

Status: no security theorem is proved here.
-/

open Matrix
open scoped Kronecker ENNReal NNReal

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (I : L.Interp)
  {X : QReg → Type w} {A : QReg}

/-- **The weights of the calls scale with the state**, for weights that scale. -/
theorem queryWeight_smul (R : QuantumRuntime spec)
    {w : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    (hw : ∀ i (c : ℝ≥0) σ, w i (((c : ℝ) : ℂ) • σ) = c * w i σ)
    (x : QuantumComp L spec X A) (c : ℝ≥0) (ρ : Matrix (A × R.D) (A × R.D) ℂ) (j : ℕ) :
    R.queryWeight I w x (((c : ℝ) : ℂ) • ρ) j = c * R.queryWeight I w x ρ j := by
  induction x using QuantumComp.inductionOn generalizing j with
  | pure _ _ => simp
  | primBind _ o k ih =>
    simp only [queryWeight_primBind, map_smul]
    rw [tsum_congr fun b ↦ ih b _ j]
    exact ENNReal.tsum_mul_left
  | queryBind _ i E ℓ k ih =>
    cases j with
    | zero =>
      simp only [queryWeight_queryBind_zero, map_smul]
      exact hw i c _
    | succ j =>
      simp only [queryWeight_queryBind_succ, map_smul]
      rw [tsum_congr fun r ↦ ih r _ j]
      exact ENNReal.tsum_mul_left

/-- **Query weights across a decomposition into rows.** If the operators `M ω` from the register
of `E` to the registers of the `F ω` resolve the identity, intertwine every step, and send the
initial state of `E` to `c ω` times that of `F ω`, and the weights on `E` are the sums over `ω`
of the weights on `F ω` through `M ω`, then the weight of the `j`-th call of a program against
`E` is `∑ ω, c ω` times its weight against `F ω`. -/
theorem queryWeight_eq_sum_of_rows {Ω : Type*} [Fintype Ω] (E : QuantumRuntime spec)
    (F : Ω → QuantumRuntime spec) (M : ∀ ω, Matrix (F ω).D E.D ℂ) (c : Ω → ℝ≥0)
    (hstep : ∀ ω i r, ((F ω).step i).branch r ∘ₗ
        (MatrixMap.conj (M ω)).amplifyLeft (spec.In i) =
      (MatrixMap.conj (M ω)).amplifyLeft (spec.Out i) ∘ₗ (E.step i).branch r)
    (hinit : ∀ ω, MatrixMap.conj (M ω) E.init.matrix = ((c ω : ℝ) : ℂ) • (F ω).init.matrix)
    (wE : ∀ i, Matrix (spec.In i × E.D) (spec.In i × E.D) ℂ → ℝ≥0∞)
    (wF : ∀ ω i, Matrix (spec.In i × (F ω).D) (spec.In i × (F ω).D) ℂ → ℝ≥0∞)
    (hw : ∀ i σ, wE i σ = ∑ ω, wF ω i ((MatrixMap.conj (M ω)).amplifyLeft (spec.In i) σ))
    (hwF : ∀ ω i (c : ℝ≥0) σ, wF ω i (((c : ℝ) : ℂ) • σ) = c * wF ω i σ)
    (x : QuantumComp L spec X A) (ρ : SubState A) (j : ℕ) :
    E.queryWeight I wE x (ρ.matrix ⊗ₖ E.init.matrix) j =
      ∑ ω, (c ω : ℝ≥0∞) * (F ω).queryWeight I (wF ω) x (ρ.matrix ⊗ₖ (F ω).init.matrix) j := by
  have key : ∀ {A : QReg} (x : QuantumComp L spec X A) (σ : Matrix (A × E.D) (A × E.D) ℂ)
      (j : ℕ), E.queryWeight I wE x σ j =
        ∑ ω, (F ω).queryWeight I (wF ω) x ((MatrixMap.conj (M ω)).amplifyLeft A σ) j := by
    intro A x
    induction x using QuantumComp.inductionOn with
    | pure _ _ =>
      intro σ j
      simp
    | primBind _ o k ih =>
      intro σ j
      simp only [queryWeight_primBind]
      rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
      refine tsum_congr fun b ↦ ?_
      rw [ih b]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have h := LinearMap.congr_fun
        (DSubInstrument.Intertwines.frame_amplifyLeft (I o) (MatrixMap.conj (M ω)) b) σ
      simp only [LinearMap.comp_apply] at h
      rw [h]
    | queryBind _ i E' ℓ k ih =>
      intro σ j
      cases j with
      | zero =>
        simp only [queryWeight_queryBind_zero]
        rw [hw]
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
        rw [ih r]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        have h := LinearMap.congr_fun
          (intertwines_queryStep (R₁ := E) (R₂ := F ω) (V := MatrixMap.conj (M ω))
            (fun r ↦ hstep ω i r) E' ℓ r) σ
        simp only [LinearMap.comp_apply] at h
        rw [h]
  rw [key]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [MatrixMap.amplifyLeft_kronecker, hinit, Matrix.kronecker_smul,
    queryWeight_smul I (F ω) (hwF ω) x (c ω)]

end leanSphincs.Quantum
