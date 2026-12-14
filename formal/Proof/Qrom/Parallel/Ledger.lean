module

public import Proof.Qrom.Parallel.Curve

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel

open Spec Stopped Curves
open scoped ENNReal

/-- Add an independent probability allowance before paying a root-distance loss.
This keeps the two exceptional masses under one radical. -/
theorem shift_mass (x a f : ℝ≥0∞) :
    ((x ^ (2⁻¹ : ℝ) + a)^2 + f) ^ (2⁻¹ : ℝ) ≤ (x+f) ^ (2⁻¹ : ℝ) + a := by
  apply root_le_of_le_sq
  have h : x ^ (2⁻¹ : ℝ) ≤ (x+f) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow le_self_add (by norm_num)
  rw [add_sq, add_sq, Grades.sq_rpow_inv_two, Grades.sq_rpow_inv_two]
  calc _ = x+f + 2*x^(2⁻¹ : ℝ)*a + a^2 := by ring
    _ ≤ _ := by gcongr

noncomputable def privateBound (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  (((event p P q ^ 2 + commitment p) ^ (2⁻¹ : ℝ) + scan p P q + hidden p P q)^2 + truncation p)

theorem private_le (p : Profile) (P q : ℕ) {priv ranked empty pruned : ℝ≥0∞}
    (ht : priv ≤ ranked + truncation p)
    (hh : ranked ^ (2⁻¹ : ℝ) ≤ empty ^ (2⁻¹ : ℝ) + hidden p P q)
    (hs : empty ^ (2⁻¹ : ℝ) ≤ pruned ^ (2⁻¹ : ℝ) + scan p P q)
    (he : pruned ≤ event p P q ^ 2 + commitment p) : priv ≤ privateBound p P q := by
  apply ht.trans
  refine add_le_add (le_sq_of_root_le (hh.trans (add_le_add (hs.trans ?_) le_rfl))) le_rfl
  exact add_le_add (ENNReal.rpow_le_rpow he (by norm_num)) le_rfl

theorem win_le_curve (p : Profile) (P q : ℕ) {w : ℝ≥0∞} (h₁ : w ≤ 1)
    (h : w ^ (2⁻¹ : ℝ) ≤ privateBound p P q ^ (2⁻¹ : ℝ) + keyLoss P q) :
    w ≤ curve p P q := by
  rw [curve, raw_eq]
  refine le_min h₁ (le_sq_of_root_le (h.trans ?_))
  rw [privateBound, add_assoc _ (scan p P q)]
  refine le_trans (add_le_add (shift_mass ..) le_rfl) ?_
  rw [add_assoc (event p P q ^ 2)]
  refine le_trans (add_le_add (add_le_add (root_sq_add_le ..) le_rfl) le_rfl) ?_
  exact le_of_eq (by ac_rfl)

end leanSphincs.QuantumGame.Parallel
