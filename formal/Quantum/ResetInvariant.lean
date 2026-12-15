module

public import Quantum.KeyReset

@[expose] public section

/-!
# States fixed by a channel along a run

Step 3 of the custom argument for the digest hop (h1) (`quantum-security/OPEN-DECISIONS.md` §2):
against the purified runtime with a table hardwiring a cell, the key of the cell is never
consulted, so every state of a run is a fixed point of resetting that key. This file proves the
general form: for a channel `V` on the runtime register given by Kraus operators and idempotent,
if every step sends the states fixed by `V` (beside the port register) to states fixed by `V`,
then so does every run (`amplifyLeft_comp_run_branch_comp`), and when the initial state is fixed,
every joint post-state is fixed (`amplifyLeft_matrix_jointPost`).

The proof runs the program against the runtime whose steps first apply `V` (`preReset`), which
the original runtime simulates through `V` (VCVio's `simulation`).

Status: no security theorem is proved here.
-/

open Matrix
open scoped Kronecker ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

variable {spec : QuantumOracleSpec.{0, 0}} {Ω : Type} [Fintype Ω]

/-- Left amplification of a sum of Kraus maps is the sum of the amplified Kraus maps. -/
theorem amplifyLeft_sum_conj {R : Type} [Fintype R] [DecidableEq R] (K : Ω → Matrix R R ℂ)
    (A : Type) [Fintype A] [DecidableEq A] :
    (∑ ω, MatrixMap.conj (K ω)).amplifyLeft A =
      ∑ ω, MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K ω) := by
  have h : ∀ s : Finset Ω, (∑ ω ∈ s, MatrixMap.conj (K ω)).amplifyLeft A =
      ∑ ω ∈ s, MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K ω) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, MatrixMap.amplifyLeft_add, ih,
        MatrixMap.amplifyLeft_conj]
  exact h Finset.univ

/-- The amplified Kraus operators of a complete family form a complete family. -/
theorem sum_conjTranspose_one_kronecker_mul {R : Type} [Fintype R] [DecidableEq R]
    (K : Ω → Matrix R R ℂ) (hK : ∑ ω, (K ω)ᴴ * K ω = 1) (A : Type) [Fintype A] [DecidableEq A] :
    ∑ ω, ((1 : Matrix A A ℂ) ⊗ₖ K ω)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ K ω) = 1 := by
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  have h : ∑ ω, (1 : Matrix A A ℂ) ⊗ₖ ((K ω)ᴴ * K ω) =
      (1 : Matrix A A ℂ) ⊗ₖ ∑ ω, (K ω)ᴴ * K ω := by
    ext x y
    simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [h, hK, one_kronecker_one]

/-! ## Steps that keep the fixed states -/

section steps

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y] (P : Ω → Matrix D D ℂ)

/-- **A step commuting with the channel's Kraus operators keeps the fixed states.** -/
theorem amplifyLeft_comp_conj_comp_of_commute
    (hidem : (∑ ω, MatrixMap.conj (P ω)) ∘ₗ (∑ ω, MatrixMap.conj (P ω)) =
      ∑ ω, MatrixMap.conj (P ω))
    (K : Matrix (Y × D) (X × D) ℂ)
    (hc : ∀ ω, K * ((1 : Matrix X X ℂ) ⊗ₖ P ω) = ((1 : Matrix Y Y ℂ) ⊗ₖ P ω) * K) :
    (∑ ω, MatrixMap.conj (P ω)).amplifyLeft Y ∘ₗ MatrixMap.conj K ∘ₗ
        (∑ ω, MatrixMap.conj (P ω)).amplifyLeft X =
      MatrixMap.conj K ∘ₗ (∑ ω, MatrixMap.conj (P ω)).amplifyLeft X := by
  have hcomm : MatrixMap.conj K ∘ₗ (∑ ω, MatrixMap.conj (P ω)).amplifyLeft X =
      (∑ ω, MatrixMap.conj (P ω)).amplifyLeft Y ∘ₗ MatrixMap.conj K := by
    rw [amplifyLeft_sum_conj, amplifyLeft_sum_conj]
    refine LinearMap.ext fun ρ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← LinearMap.comp_apply (MatrixMap.conj K), ← MatrixMap.conj_mul,
      ← LinearMap.comp_apply (MatrixMap.conj _) (MatrixMap.conj K), ← MatrixMap.conj_mul, hc]
  rw [hcomm, ← LinearMap.comp_assoc, ← MatrixMap.amplifyLeft_comp, hidem]

/-- **A step whose output the channel fixes keeps the fixed states.** -/
theorem amplifyLeft_comp_conj_comp_of_absorb (K : Matrix (Y × D) (X × D) ℂ)
    (ha : (∑ ω, MatrixMap.conj (P ω)).amplifyLeft Y ∘ₗ MatrixMap.conj K = MatrixMap.conj K) :
    (∑ ω, MatrixMap.conj (P ω)).amplifyLeft Y ∘ₗ MatrixMap.conj K ∘ₗ
        (∑ ω, MatrixMap.conj (P ω)).amplifyLeft X =
      MatrixMap.conj K ∘ₗ (∑ ω, MatrixMap.conj (P ω)).amplifyLeft X := by
  rw [← LinearMap.comp_assoc, ha]

end steps

section preReset

variable (R : QuantumRuntime spec) (K : Ω → Matrix R.D R.D ℂ) (hK : ∑ ω, (K ω)ᴴ * K ω = 1)

/-- The runtime whose steps first apply the channel of the Kraus operators `K` to the runtime
register. -/
noncomputable def preReset : QuantumRuntime spec where
  D := R.D
  init := R.init
  step i := (R.step i).sandwich
    (∑ ω, MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ K ω))
    (MatrixMap.conj 1) (MatrixMap.isCP_sum_conj _)
    (MatrixMap.isTP_sum_conj (sum_conjTranspose_one_kronecker_mul K hK _)).isTNI
    (MatrixMap.isCP_conj _) (MatrixMap.isTNI_conj (by
      rw [conjTranspose_one, Matrix.one_mul, sub_self]; exact PosSemidef.zero))

theorem preReset_step_branch (i : spec.Port) (r : spec.Result i) :
    ((preReset R K hK).step i).branch r =
      (R.step i).branch r ∘ₗ (∑ ω, MatrixMap.conj (K ω)).amplifyLeft (spec.In i) := by
  rw [amplifyLeft_sum_conj]
  change MatrixMap.conj 1 ∘ₗ _ ∘ₗ _ = _
  rw [MatrixMap.conj_one, LinearMap.id_comp]

variable {L : LocalSig.{u, v}} (I : L.Interp) {X : QReg → Type w} {A : QReg}

include hK

/-- **A run keeps the states fixed by an idempotent channel** when every step does: after the
channel beside the program register, the run's branch is fixed by the channel. -/
theorem amplifyLeft_comp_run_branch_comp
    (hidem : (∑ ω, MatrixMap.conj (K ω)) ∘ₗ (∑ ω, MatrixMap.conj (K ω)) =
      ∑ ω, MatrixMap.conj (K ω))
    (h : ∀ i r, (∑ ω, MatrixMap.conj (K ω)).amplifyLeft (spec.Out i) ∘ₗ (R.step i).branch r ∘ₗ
        (∑ ω, MatrixMap.conj (K ω)).amplifyLeft (spec.In i) =
      (R.step i).branch r ∘ₗ (∑ ω, MatrixMap.conj (K ω)).amplifyLeft (spec.In i))
    (x : QuantumComp L spec X A) (p : Σ u, X u) :
    (∑ ω, MatrixMap.conj (K ω)).amplifyLeft p.1 ∘ₗ (R.run I x).branch p ∘ₗ
        (∑ ω, MatrixMap.conj (K ω)).amplifyLeft A =
      (R.run I x).branch p ∘ₗ (∑ ω, MatrixMap.conj (K ω)).amplifyLeft A := by
  have hsim := QuantumRuntime.simulation I (R₁ := preReset R K hK) (R₂ := R)
    (V := ∑ ω, MatrixMap.conj (K ω))
    (fun i r ↦ by rw [preReset_step_branch]; exact (h i r).symm) x p
  refine (congrArg (fun f ↦ (∑ ω, MatrixMap.conj (K ω)).amplifyLeft p.1 ∘ₗ f) hsim).trans
    (Eq.trans ?_ hsim.symm)
  change (∑ ω, MatrixMap.conj (K ω)).amplifyLeft p.1 ∘ₗ
      ((∑ ω, MatrixMap.conj (K ω)).amplifyLeft p.1 ∘ₗ ((preReset R K hK).run I x).branch p) = _
  have hV : (∑ ω, MatrixMap.conj (K ω)).amplifyLeft p.1 ∘ₗ
      (∑ ω, MatrixMap.conj (K ω)).amplifyLeft p.1 =
        (∑ ω, MatrixMap.conj (K ω)).amplifyLeft p.1 := by
    rw [← MatrixMap.amplifyLeft_comp, hidem]
  refine LinearMap.ext fun ρ ↦ ?_
  exact LinearMap.congr_fun hV _

/-- **Every joint post-state of a run is fixed by an idempotent channel** that fixes the initial
state, when every step keeps the fixed states. -/
theorem amplifyLeft_matrix_jointPost
    (hidem : (∑ ω, MatrixMap.conj (K ω)) ∘ₗ (∑ ω, MatrixMap.conj (K ω)) =
      ∑ ω, MatrixMap.conj (K ω))
    (h : ∀ i r, (∑ ω, MatrixMap.conj (K ω)).amplifyLeft (spec.Out i) ∘ₗ (R.step i).branch r ∘ₗ
        (∑ ω, MatrixMap.conj (K ω)).amplifyLeft (spec.In i) =
      (R.step i).branch r ∘ₗ (∑ ω, MatrixMap.conj (K ω)).amplifyLeft (spec.In i))
    (hinit : (∑ ω, MatrixMap.conj (K ω)) R.init.matrix = R.init.matrix)
    (x : QuantumComp L spec X A) (ρ : SubState A) (p : Σ u, X u) :
    (∑ ω, MatrixMap.conj (K ω)).amplifyLeft p.1 (R.jointPost I x ρ p).matrix =
      (R.jointPost I x ρ p).matrix := by
  have hfix := LinearMap.congr_fun (amplifyLeft_comp_run_branch_comp R K hK I hidem h x p)
    (ρ.matrix ⊗ₖ R.init.matrix)
  simp only [LinearMap.comp_apply, MatrixMap.amplifyLeft_kronecker, hinit] at hfix
  rw [QuantumRuntime.matrix_jointPost]
  exact hfix

end preReset

end leanSphincs.Quantum

end
