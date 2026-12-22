module

public import Proof.Qrpm.Parallel.Projection
public import Proof.Qrpm.Parallel.SparseLines
public import Proof.Quantum.Parallel.Serial
public import Proof.Qrpm.Parallel.Window
public import Proof.Qrpm.Parallel.Contact

@[expose] public section

/-!
# The frozen game of a serialized parallel adversary

At `b = serial P a`, with `W = P q` scalar calls: the cut estimate `S = scanAmp p P q` on good
worlds (`window_pruned`, `contact_gentle`), the uncut contact `(6 W + Kp) u`, the grouped
comparison at `groupedRow`, sparse lines (`avg_permGood_not_sparseLines`) and the Book
price on every `SplitUsable` sector give

`√frozen ≤ bookRow + unusableRow + contactRow + windowRow + groupedRow + projectionRow`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open leanSphincs.QuantumGame.Qrpm
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
open Paths Core GraphCost Spec Private Stopped QuantumBridge _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

/-- The cut credit of `W = P q` scalar calls is the ledger's `S`. -/
theorem scanCredit_root (p : Profile) (P q : ℕ) :
    scanCredit p (P*q) ^ (2⁻¹ : ℝ) = scanAmp p P q := by
  unfold scanCredit scanAmp
  congr 1
  push_cast
  simp only [div_eq_mul_inv]
  ring

end leanSphincs.QuantumGame.Parallel.Qrpm
