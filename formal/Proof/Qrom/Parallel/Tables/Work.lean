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

private theorem grid72_valid (p : Profile) : ∀ j : Fin 7, Certificate.gridTest72 p j = true := by
  cases p <;> decide +kernel

private theorem boundary72_valid (p : Profile) : Certificate.boundaryTest72 p = true := by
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
    (hq : q ≤ 2^40) (hw : P*q ≤ if p = .standard then 2^114 else 2^113) :
    curve p P q ≤ 2⁻¹ :=
  work_half p 2 hq (hw.trans (by cases p <;> decide +kernel))

/-! ### The supplemental row at depth `depth72` -/

theorem grid72 (p : Profile) (j : Fin 7) : curve p (width j) depth72 ≤ upper72 p j := by
  have h := grid72_valid p j
  simp only [Certificate.gridTest72, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  unfold upper72 curve
  rcases h with h | h
  · rw [h]; simp [Certificate.dyad]
  · exact min_le_of_right_le (Certificate.raw_le h)

theorem boundary72 (p : Profile) :
    raw p (lastWidth72 p) depth72 ≤ 2⁻¹ ∧ 2⁻¹ < raw p (lastWidth72 p + 1) depth72 := by
  have h := boundary72_valid p
  rw [Certificate.boundaryTest72, decide_eq_true_eq] at h
  rw [show (2 : ℝ≥0∞)⁻¹ = Certificate.dyad 1 1 by simp [Certificate.dyad]]
  exact ⟨Certificate.raw_le (by simpa only [one_mul, pow_one] using h.1),
    Certificate.lt_raw (by simpa only [one_mul, pow_one] using h.2)⟩

theorem curve_grid72 (p : Profile) (j : Fin 7) {P q : ℕ}
    (hw : P ≤ width j) (hq : q ≤ depth72) : curve p P q ≤ upper72 p j :=
  (curve_mono p (Nat.mul_le_mul hw hq) hq).trans (grid72 p j)

theorem work_half72 (p : Profile) {P q : ℕ}
    (hq : q ≤ depth72) (hw : P*q ≤ work72 p) : curve p P q ≤ 2⁻¹ :=
  min_le_of_right_le ((raw_mono p hw hq).trans (boundary72 p).1)

end leanSphincs.QuantumGame.Parallel
