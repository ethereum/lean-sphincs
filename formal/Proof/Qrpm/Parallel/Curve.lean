module

public import Proof.Quantum.Curves.Static

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec Stopped
open scoped ENNReal

inductive Mode where
  | direct
  | coherent
  deriving DecidableEq

def slots : Mode → ℕ → ℕ
  | .direct, P => P
  | .coherent, P => 2 * P

def coeff : Profile → ℕ
  | .standard => 31
  | .automated => 35

def floorExp : Profile → ℕ
  | .standard => 26
  | .automated => 23

noncomputable section

/-- Depth-amplified search, work-dependent contact and window costs, and the fixed floor. -/
def raw (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) * ((P : ℝ≥0∞) * (coeff p : ℝ≥0∞)^2 / 2^144) ^ (2⁻¹ : ℝ) +
    (((P*q*limit p*17^2 : ℕ) : ℝ≥0∞) / 2^144) ^ (2⁻¹ : ℝ) + (2^floorExp p)⁻¹)^2

def curve (p : Profile) (P q : ℕ) : ℝ≥0∞ := min 1 (raw p P q)

theorem search_sq (p : Profile) (P q : ℕ) :
    ((q : ℝ≥0∞) * ((P : ℝ≥0∞) * (coeff p : ℝ≥0∞)^2 / 2^144) ^ (2⁻¹ : ℝ))^2 =
      ((↑(P*q*q*coeff p^2) : ℝ≥0∞) / 2^144) := by
  rw [mul_pow, Grades.sq_rpow_inv_two]
  simp only [Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv]
  ring

theorem raw_mono (p : Profile) {P q P' q' : ℕ} (hw : P*q ≤ P'*q') (hq : q ≤ q') :
    raw p P q ≤ raw p P' q' := by
  have hs : (↑(P*q*q*coeff p^2) : ℝ≥0∞) / 2^144 ≤ ↑(P'*q'*q'*coeff p^2) / 2^144 := by
    gcongr
  rw [← search_sq, ← search_sq] at hs
  have h := ENNReal.rpow_le_rpow hs (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
  rw [Grades.rpow_inv_two_sq, Grades.rpow_inv_two_sq] at h
  unfold raw
  exact pow_le_pow_left' (add_le_add (add_le_add h (by gcongr)) le_rfl) _

theorem curve_mono (p : Profile) {P q P' q' : ℕ} (hw : P*q ≤ P'*q') (hq : q ≤ q') :
    curve p P q ≤ curve p P' q' := min_le_min le_rfl (raw_mono p hw hq)

end
end leanSphincs.QuantumGame.Parallel.Qrpm
