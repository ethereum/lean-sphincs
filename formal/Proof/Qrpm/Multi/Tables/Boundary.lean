module

public import Proof.Qrpm.Multi.Tables.Assemble

@[expose] public section

/-!
# The 224 half-success boundaries

`lastWidth` is exact at every row endpoint, mode and depth: the curve is at most `1/2` at it and
above `1/2` one width further. Both modes are checked independently; the coherent width is the
direct slot count halved and rounded down by definition.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

namespace Tables

theorem half_eq : (2 : ℝ≥0∞)⁻¹ = Parallel.Certificate.dyad 1 1 := by
  simp [Parallel.Certificate.dyad]

theorem mode_boundary (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) (i : Fin 7) :
    min 1 (rowRaw p l k (Parallel.Qrpm.slots mode (lastWidth p l k mode i)) (Multi.tableDepth i))
        ≤ 2⁻¹ ∧
      2⁻¹ < min 1 (rowRaw p l k (Parallel.Qrpm.slots mode (lastWidth p l k mode i + 1))
        (Multi.tableDepth i)) := by
  have h : boundaryTest p l k mode i = true := by
    have := rowBoundary p l k i
    cases mode
    exacts [this.1, this.2]
  simp only [boundaryTest, decide_eq_true_eq] at h
  obtain ⟨hw, hl, hu⟩ := h
  have hw' : Parallel.Qrpm.slots mode (lastWidth p l k mode i) * Multi.tableDepth i ≤ 2^151 :=
    (slots_mul_le mode (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans hw
  rw [half_eq]
  refine ⟨min_le_of_right_le (rowRaw_le hw' (by simpa only [one_mul, pow_one] using hl)),
    lt_min ?_ (lt_rowRaw hw (by simpa only [one_mul, pow_one] using hu))⟩
  rw [← half_eq]
  exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two

theorem row_half (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) (i : Fin 7) :
    min 1 (rowRaw p l k (Parallel.Qrpm.slots mode (lastWidth p l k mode i)) (Multi.tableDepth i))
      ≤ 2⁻¹ :=
  (mode_boundary p l k mode i).1

theorem half_lt_row (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) (i : Fin 7) :
    2⁻¹ < min 1 (rowRaw p l k (Parallel.Qrpm.slots mode (lastWidth p l k mode i + 1))
      (Multi.tableDepth i)) :=
  (mode_boundary p l k mode i).2

end Tables

/-- **Exact boundary**: at the row endpoint, `lastWidth` is the largest width of the mode whose curve
is at most `1/2` at depth `Multi.tableDepth i`. -/
theorem width_boundary (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) (i : Fin 7) :
    let n := users k
    let z := lastWidth p l k mode i
    let f := fun P => curve p n (cap p n l) (Parallel.Qrpm.slots mode P) (Multi.tableDepth i)
    f z ≤ 2⁻¹ ∧ 2⁻¹ < f (z + 1) := by
  intro n z f
  simp only [f, z, n, Tables.curve_row]
  exact ⟨Tables.row_half p l k mode i, Tables.half_lt_row p l k mode i⟩

end leanSphincs.QuantumGame.Multi.Qrpm
