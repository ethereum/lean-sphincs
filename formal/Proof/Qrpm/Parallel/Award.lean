module

public import Proof.Qrpm.Parallel.Initial
public import Proof.Qrpm.Parallel.Issue
public import Proof.Qrpm.Parallel.Leaf
public import Proof.Qrpm.Parallel.Sector

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open QuantumGame.Qrpm Paths Core GraphLabels Load Spec Private Stopped StaticWave
  GraphSigner QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
  (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (N : ℕ)

/-- A grouped exposure is assessed at each reachable book state. It does not compare
an arbitrary scalar adversary with a parallel one. -/
def CompiledBank : Prop :=
  letI := p.params
  ∀ {A : QReg} (i : Fin N → Bool) (E : QReg) (e : A ≃ Parallel.reg N Rpm i × E)
    (j : Journal) (s : ℕ) (ρ : SubState (A × Store p Unit)) (n : ℕ),
    n + 6*N ≤ ceiling → Trial.Graded π p (material p P T) y f n ρ →
    let σ := Cut.flow id (Pruning.oracle p ()) (Cut.compiledMacro id (simCompiler π) i E e) ρ ()
    Cut.predicted (Short.bad7 π p P T y f t j) j.seen s σ ^ (2⁻¹ : ℝ) ≤
      Cut.predicted (Short.bad7 π p P T y f t j) j.seen s ρ ^ (2⁻¹ : ℝ) +
        increment N * (Cut.forecast Book.price6 j.seen s * Cut.wt ρ) ^ (2⁻¹ : ℝ)

end leanSphincs.QuantumGame.Parallel.Qrpm
