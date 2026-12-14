module

public import Proof.Quantum.Parallel.Weights
public import Proof.Quantum.Hybrid.Mismatch

@[expose] public section

namespace Quantum.Parallel

open QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly
open scoped ENNReal ComplexOrder

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z]
  [Nonempty X] [Nonempty Z] {P : ℕ}
  (m : Finset S × M) (Hh : Set Z) (Hk Hk' : Set X)

/-- Charge a whole batch by the total diagonal weight of its expansion. Logging, local
measurements and all previously present ports contribute exactly their original weights. -/
theorem transfer (Q : (recHwSpec X Z S M).Port → Prop) [DecidablePred Q]
    {A B : QReg} {α : Type} (x : QComp (roundSpec X Z S M P) A B α)
    {ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ}
    (hρ : ρ.PosSemidef) :
    (roundR X Z P m).totalWeight .instruments
      (sumWeight (s := recHwSpec X Z S M) (t := batchSpec X Z P)
        (D := QReg.of (HwReg X Z (Finset S × M))) (portMass Q Hh Hk Hk')
        fun _ σ ↦ if Q (hQ X Z S M) then ∑ j : Fin P, laneHidden Hh j σ else 0) x ρ =
      (runtimeR m).totalWeight .instruments (portMass Q Hh Hk Hk') (seqBatch x) ρ := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a =>
    erw [QuantumComp₂.pure, IPFunctor.FreeM₂.pure, seqBatch_pure, totalWeight_pure]
  | primBind A B o k ih =>
    erw [QuantumComp₂.primBind, seqBatch_primBind, totalWeight_primBind, totalWeight_primBind]
    exact tsum_congr fun j ↦ ih j (((LocalSig.Interp.instruments o).frame
      (HwReg X Z (Finset S × M))).posSemidef_branch_apply j hρ)
  | queryBind A B i E e k ih =>
    cases i with
    | inl i =>
      erw [QuantumComp₂.queryBind, seqBatch_queryBind_inl, totalWeight_queryBind, totalWeight_queryBind]
      refine congrArg₂ (· + ·) rfl (tsum_congr fun j ↦ ih j ?_)
      exact ((runtimeR (X := X) (Z := Z) m).queryStep i E e).posSemidef_branch_apply j hρ
    | inr i =>
      cases i
      erw [seqBatch_queryBind_inr₂, QuantumComp₂.queryBind, totalWeight_queryBind]
      have hb := totalWeight_diagMass_bind₂ (runtimeR (X := X) (Z := Z) m) .instruments
        (fun i ↦ if Q i then extHidSet Hh Hk Hk' i else ∅) (batchCmd S M E e)
        (fun _ ↦ seqBatch (k ())) hρ
      erw [← portMass_eq_diagMass Q Hh Hk Hk', run₂_batchCmd_runtimeR,
        totalWeight_batchCmd_portMass m Q Hh Hk Hk' E e hρ] at hb
      erw [hb]
      exact congrArg₂ (· + ·) rfl (tsum_congr fun j ↦ ih j
        (((roundR X Z P m).queryStep (.inr ()) E e).posSemidef_branch_apply j hρ))

end Quantum.Parallel
