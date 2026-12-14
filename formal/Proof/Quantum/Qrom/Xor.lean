module

public import Model.Quantum.Oracles
public import Proof.Quantum.Qrom.TableLaw

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Quantum.Qrom

open Quantum.Sponge

universe u v w

/-- Both digest and expansion ports can use the same lazy-table theorem. Keep the
answer width symbolic so the proof never computes the cardinality of the XOF table. -/
theorem xor_table_law {n : ℕ} {D Pos M : Type} [Fintype D] [DecidableEq D] [AddCommGroup D]
    [Fintype Pos] [DecidableEq Pos] [Fintype M] [DecidableEq M]
    {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg} {β : Type*} [MeasurableSpace β]
    (T : LazyTable Pos D (Bits n)) (m₀ : M) (I : L.Interp)
    (x : QuantumComp L (qromSpec D (Bits n)) W A) (ρ : SubState A)
    (g : (Pos → Bits n) → (Σ u, W u) → β) :
    qromEvalDistMap I x ρ (fun H ↦ g (T.tab H)) =
      ∑ v : Pos → Bits n, (Fintype.card (Pos → Bits n) : ℝ≥0∞)⁻¹ •
        (spongeHardwiredReadRuntime (Bits n) D (T.hwOf v) m₀).evalDistMap I
          (liftH x).liftOrdinary ρ (g v) :=
  qromEvalDistMap_eq_tableAvg T m₀ I x ρ g

end Quantum.Qrom

end
