module

public import Proof.Qrom.Multi.Tables.Cells

@[expose] public section

/-!
# The 96 half-success boundaries

`lastWidth` is exact at every row endpoint and depth: `raw ≤ 1/2` at it and `1/2 < raw` one above.
-/

namespace leanSphincs.QuantumGame.Multi

open Spec Stopped Curves
open scoped ENNReal

namespace Tables

theorem row_boundary (p : Profile) (l : Policy) (k : Fin 4) (i : Fin 6) :
    rowRaw p l k (lastWidth p l k i) (Parallel.depth i) ≤ 2⁻¹ ∧
      2⁻¹ < rowRaw p l k (lastWidth p l k i + 1) (Parallel.depth i) := by
  have h := (rowValid p l k).2 i
  rw [boundaryTest, decide_eq_true_eq] at h
  rw [show (2 : ℝ≥0∞)⁻¹ = Parallel.Certificate.dyad 1 1 by simp [Parallel.Certificate.dyad]]
  exact ⟨rowRaw_le (by simpa only [one_mul, pow_one] using h.1),
    lt_rowRaw (by simpa only [one_mul, pow_one] using h.2)⟩

end Tables

theorem width_boundary (p : Profile) (l : Policy) (k : Fin 4) (i : Fin 6) :
    let n := users k
    let B := cap p n l
    let w := lastWidth p l k i
    raw p n B w (Parallel.depth i) ≤ 2⁻¹ ∧ 2⁻¹ < raw p n B (w+1) (Parallel.depth i) := by
  intro n B w
  rw [Tables.raw_row, Tables.raw_row]
  exact Tables.row_boundary p l k i

end leanSphincs.QuantumGame.Multi
