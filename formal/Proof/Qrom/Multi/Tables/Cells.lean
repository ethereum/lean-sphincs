module

public import Proof.Qrom.Multi.Tables.StandardShared10
public import Proof.Qrom.Multi.Tables.StandardShared20
public import Proof.Qrom.Multi.Tables.StandardShared30
public import Proof.Qrom.Multi.Tables.StandardShared40
public import Proof.Qrom.Multi.Tables.StandardPerUser10
public import Proof.Qrom.Multi.Tables.StandardPerUser20
public import Proof.Qrom.Multi.Tables.StandardPerUser30
public import Proof.Qrom.Multi.Tables.StandardPerUser40
public import Proof.Qrom.Multi.Tables.AutomatedShared10
public import Proof.Qrom.Multi.Tables.AutomatedShared20
public import Proof.Qrom.Multi.Tables.AutomatedShared30
public import Proof.Qrom.Multi.Tables.AutomatedShared40
public import Proof.Qrom.Multi.Tables.AutomatedPerUser10
public import Proof.Qrom.Multi.Tables.AutomatedPerUser20
public import Proof.Qrom.Multi.Tables.AutomatedPerUser30
public import Proof.Qrom.Multi.Tables.AutomatedPerUser40

@[expose] public section

/-!
# The dyadic grid

All 672 cells (`16` rows, `6` depths, `7` widths) by combining the sixteen row leaves.
-/

namespace leanSphincs.QuantumGame.Multi

open Spec Stopped Curves
open scoped ENNReal

namespace Tables

theorem rowValid (p : Profile) (l : Policy) (k : Fin 4) : RowValid p l k := by
  cases p <;> cases l <;> fin_cases k
  exacts [rowValid_standard_shared_0,
    rowValid_standard_shared_1,
    rowValid_standard_shared_2,
    rowValid_standard_shared_3,
    rowValid_standard_perUser_0,
    rowValid_standard_perUser_1,
    rowValid_standard_perUser_2,
    rowValid_standard_perUser_3,
    rowValid_automated_shared_0,
    rowValid_automated_shared_1,
    rowValid_automated_shared_2,
    rowValid_automated_shared_3,
    rowValid_automated_perUser_0,
    rowValid_automated_perUser_1,
    rowValid_automated_perUser_2,
    rowValid_automated_perUser_3]

theorem grid_row (p : Profile) (l : Policy) (k : Fin 4) (i : Fin 6) (j : Fin 7) :
    min 1 (rowRaw p l k (Parallel.width j) (Parallel.depth i)) ≤ upper p l k i j := by
  have h := (rowValid p l k).1 i j
  simp only [gridTest, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  unfold upper
  rcases h with h | h
  · rw [h]
    simp [Parallel.Certificate.dyad]
  · exact min_le_of_right_le (rowRaw_le h)

end Tables

/-- **Grid**: every population `0 < n ≤ users k` at its policy cap, width `P ≤ width j` and depth
`q ≤ depth i` is below the dyadic entry. -/
theorem curve_grid (p : Profile) (l : Policy) (k : Fin 4) (i : Fin 6) (j : Fin 7) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ users k) (hp : P ≤ Parallel.width j) (hq : q ≤ Parallel.depth i) :
    curve p n (cap p n l) P q ≤ upper p l k i j :=
  (min_le_min le_rfl ((Tables.raw_le_row p l k hn hu).trans
    (Tables.rowRaw_mono p l k (Nat.mul_le_mul hp hq) hq))).trans (Tables.grid_row p l k i j)

end leanSphincs.QuantumGame.Multi
