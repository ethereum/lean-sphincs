module

public import Proof.Qrom.Parallel.Tables.Data

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open Spec Stopped StaticWave Curves

private theorem grid_valid (p : Profile) : ∀ (i : Fin 6) (j : Fin 7),
    Certificate.gridTest p i j = true := by
  cases p <;> decide +kernel

private theorem boundary_valid (p : Profile) : ∀ i : Fin 6,
    Certificate.boundaryTest p i = true := by
  cases p <;> decide +kernel

theorem grid (p : Profile) (i : Fin 6) (j : Fin 7) :
    curve p (width j) (depth i) ≤ upper p i j := by
  have h := grid_valid p i j
  simp only [Certificate.gridTest, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  unfold upper curve
  rcases h with h | h
  · rw [h]; simp [Certificate.dyad]
  · exact min_le_of_right_le (Certificate.raw_le h)

theorem boundary (p : Profile) (i : Fin 6) :
    raw p (lastWidth p i) (depth i) ≤ 2⁻¹ ∧
      2⁻¹ < raw p (lastWidth p i + 1) (depth i) := by
  have h := boundary_valid p i
  rw [Certificate.boundaryTest, decide_eq_true_eq] at h
  rw [show (2 : ℝ≥0∞)⁻¹ = Certificate.dyad 1 1 by simp [Certificate.dyad]]
  exact ⟨Certificate.raw_le (by simpa only [one_mul, pow_one] using h.1),
    Certificate.lt_raw (by simpa only [one_mul, pow_one] using h.2)⟩

theorem curve_grid (p : Profile) (i : Fin 6) (j : Fin 7) {P q : ℕ}
    (hw : P ≤ width j) (hq : q ≤ depth i) : curve p P q ≤ upper p i j :=
  (curve_mono p (Nat.mul_le_mul hw hq) hq).trans (grid p i j)

theorem work_half (p : Profile) (i : Fin 6) {P q : ℕ}
    (hq : q ≤ depth i) (hw : P*q ≤ work p i) : curve p P q ≤ 2⁻¹ :=
  min_le_of_right_le ((raw_mono p hw hq).trans (boundary p i).1)

theorem depth40_half (p : Profile) {P q : ℕ}
    (hq : q ≤ 2^40) (hw : P*q ≤ 2^97) : curve p P q ≤ 2⁻¹ :=
  work_half p 2 hq (hw.trans (by cases p <;> decide +kernel))

end leanSphincs.QuantumGame.Parallel
