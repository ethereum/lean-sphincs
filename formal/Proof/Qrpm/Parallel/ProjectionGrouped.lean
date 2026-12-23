module

public import Proof.Qrpm.Parallel.ProjectionSerial
public import Proof.Qrpm.Parallel.Hidden

@[expose] public section

/-!
# The frozen game of a serialized parallel adversary, with the grouped hybrid

The grouped hybrid (`hybrid`) pays exactly the ledger's `groupedRow`, so the frozen game at
`serial P a` is bounded by the first six rows of the ledger from the Book play alone.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open leanSphincs.QuantumGame.Qrpm
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
open Paths Core GraphCost Spec Private Stopped QuantumBridge _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

/-- The grouped amplitude is the ledger's grouped row. -/
theorem hiddenAmp_eq_groupedRow (p : Profile) (P q : ℕ) :
    hiddenAmp p P q = groupedRow p P q := by
  have e : 4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) * Joint.wtU)) =
      (1 + ((2 : ℝ≥0∞) ^ 70)⁻¹) *
        (4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹))) := by
    unfold Joint.wtU; ring
  rw [hiddenAmp, e, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hiddenAmp_search, groupedRow]

end leanSphincs.QuantumGame.Parallel.Qrpm
