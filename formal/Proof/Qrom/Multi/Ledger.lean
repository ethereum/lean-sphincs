module

public import Proof.Qrom.Multi.Curve
public import Proof.Qrom.Parallel.Ledger

@[expose] public section

/-!
# Ledger of the multi-user chain

The order of comparison of §3, for winning masses `pub`, `priv`, `ranked`, `empty`, `pruned`:

    √pub    ≤ √priv + Akeys
    priv    ≤ ranked + n (W + D₀)
    √ranked ≤ √empty + Ahidden
    √empty  ≤ √pruned + Ascan
    pruned  ≤ Aevent² + n c.

`Parallel.shift_mass` carries `n (W + D₀)` through the two root losses; `√(a² + b) ≤ a + √b`
then merges it with `n c` into `Astat = √(n (c + W + D₀))`, once, not per user.
-/

namespace leanSphincs.QuantumGame.Multi

open Spec Stopped Curves
open scoped ENNReal

noncomputable def privateBound (p : Profile) (n B P q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  ((eventAmp P q d ^ 2 + n * Parallel.commitment p) ^ (2⁻¹ : ℝ) + scanAmp p P q +
      hiddenAmp p n B P q) ^ 2 + n * Parallel.truncation p

theorem private_le (p : Profile) (n B P q : ℕ) (d : ℝ≥0∞) {priv ranked empty pruned : ℝ≥0∞}
    (ht : priv ≤ ranked + n * Parallel.truncation p)
    (hh : ranked ^ (2⁻¹ : ℝ) ≤ empty ^ (2⁻¹ : ℝ) + hiddenAmp p n B P q)
    (hs : empty ^ (2⁻¹ : ℝ) ≤ pruned ^ (2⁻¹ : ℝ) + scanAmp p P q)
    (he : pruned ≤ eventAmp P q d ^ 2 + n * Parallel.commitment p) :
    priv ≤ privateBound p n B P q d := by
  apply ht.trans
  refine add_le_add (le_sq_of_root_le (hh.trans (add_le_add (hs.trans ?_) le_rfl))) le_rfl
  exact add_le_add (rpow_inv_two_mono he) le_rfl

/-- The public winning mass, already capped by one, lies below `min 1 (rawAt … d)`. -/
theorem win_le_rawAt (p : Profile) (n B P q : ℕ) (d : ℝ≥0∞) {w : ℝ≥0∞} (h₁ : w ≤ 1)
    (h : w ^ (2⁻¹ : ℝ) ≤ privateBound p n B P q d ^ (2⁻¹ : ℝ) + keyAmp n P q) :
    w ≤ min 1 (rawAt p n B P q d) := by
  refine le_min h₁ (le_sq_of_root_le (h.trans ?_))
  rw [privateBound, add_assoc _ (scanAmp p P q)]
  refine le_trans (add_le_add (Parallel.shift_mass ..) le_rfl) ?_
  rw [add_assoc (eventAmp P q d ^ 2), ← mul_add]
  refine le_trans (add_le_add (add_le_add (root_sq_add_le ..) le_rfl) le_rfl) ?_
  exact le_of_eq (by rw [staticAmp]; ac_rfl)

/-- The chain of §3 at a price `d`, and at the certified curve whenever `d ≤ certPrice`. -/
theorem win_le_curve (p : Profile) (n B P q : ℕ) {d : ℝ≥0∞} (hd : d ≤ certPrice p n B)
    {w : ℝ≥0∞} (h₁ : w ≤ 1)
    (h : w ^ (2⁻¹ : ℝ) ≤ privateBound p n B P q d ^ (2⁻¹ : ℝ) + keyAmp n P q) :
    w ≤ curve p n B P q :=
  (win_le_rawAt p n B P q d h₁ h).trans (le_curve_of_price p n B P q hd)

end leanSphincs.QuantumGame.Multi
