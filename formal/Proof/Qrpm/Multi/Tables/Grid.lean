module

public import Proof.Qrpm.Multi.Tables.Assemble

@[expose] public section

/-!
# The dyadic grid

Every population `0 < n ≤ users k` at its policy cap, width `P ≤ width j` of either mode and depth
`q ≤ Multi.tableDepth i` lies below the dyadic entry `upper p l k mode i j`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

namespace Tables

theorem grid_row (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) (i j : Fin 7) :
    min 1 (rowRaw p l k (Parallel.Qrpm.slots mode (Parallel.width j)) (Multi.tableDepth i)) ≤
      upper p l k mode i j := by
  have h := rowGrid p l k mode i j
  simp only [gridTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hw, h | h⟩ := h
  · unfold upper
    rw [h]
    simp [Parallel.Certificate.dyad]
  · exact min_le_of_right_le (rowRaw_le hw h)

end Tables

/-- **Grid**: every population `0 < n ≤ users k` at its policy cap, width `P ≤ width j` and depth
`q ≤ Multi.tableDepth i` is below the dyadic entry. -/
theorem curve_grid (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) (i j : Fin 7)
    {n P q : ℕ} (hn : 0 < n) (hu : n ≤ users k) (hp : P ≤ Parallel.width j)
    (hq : q ≤ Multi.tableDepth i) :
    curve p n (cap p n l) (Parallel.Qrpm.slots mode P) q ≤ upper p l k mode i j :=
  (Tables.curve_le_row p l k _ _ hn hu).trans ((Tables.row_mono p l k
    (slots_mul_le mode (Nat.mul_le_mul hp hq)) hq).trans (Tables.grid_row p l k mode i j))

end leanSphincs.QuantumGame.Multi.Qrpm
