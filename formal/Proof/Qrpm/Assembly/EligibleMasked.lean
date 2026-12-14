module

public import Proof.Qrpm.Assembly.EligibleWindow
public import Proof.Qrpm.Assembly.Masked

@[expose] public section

/-!
# The eligible load inside the masked hybrid

`Load.masked` averages the test over uniform `(π, k, k')` and structural outputs `y` on the mask
`(Paths.table M π k k').Inj y`. `masked_le_hwLoad2` inserts the static event `HwLoad2 M P π k k' y`
(the hypothesis of `prior_window_struct`) beside the mask, at the additive price `2^-94`
(`avg_not_hwLoad2_masked_le`) paid once for the whole run, for both profiles. The mask flag is only
dropped in the bad term (the test is at most one), so nothing is conditioned on `π`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Load

open Spec Private QuantumBridge StaticWave Paths

/-- **The masked hybrid on the eligible load**: at most the masked test restricted to `HwLoad2`
plus `2^-94`, for any `H_msg` parameter bytes `P` of length `N`. -/
theorem masked_le_hwLoad2 (p : Profile) (a : Adversary Ports) (w : Word × Table)
    (M : @Mat p.params) {P : Bytes} (hp : P.length = N) :
    masked p a w M ≤
      (avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
        avg fun y : @Round p.params → X ↦
          flag ((@Paths.table p.params M π k k').Inj y) *
            flag (@HwLoad2 p.params M P π k k' y) *
              avg fun h ↦ test p a (w, ((@Paths.table p.params M π k k').fillV y h, k, k'), π)) +
        ((2 : ℝ≥0∞) ^ 94)⁻¹ := by
  let _ := p.params
  have hpt (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Round → X) :
      flag ((Paths.table M π k k').Inj y) *
          avg (fun h ↦ test p a (w, ((Paths.table M π k k').fillV y h, k, k'), π)) ≤
        flag ((Paths.table M π k k').Inj y) * flag (HwLoad2 M P π k k' y) *
            avg (fun h ↦ test p a (w, ((Paths.table M π k k').fillV y h, k, k'), π)) +
          flag (¬HwLoad2 M P π k k' y) := by
    by_cases hG : HwLoad2 M P π k k' y
    · rw [flag_true hG, mul_one]
      exact le_self_add
    · rw [flag_false hG, flag_true hG, mul_zero, zero_mul, zero_add]
      exact (mul_le_mul' (flag_le_one _)
        (avg_le fun h ↦ test_le p a _)).trans_eq (one_mul 1)
  calc masked p a w M
      ≤ avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
          avg fun y : Round → X ↦
            flag ((Paths.table M π k k').Inj y) * flag (HwLoad2 M P π k k' y) *
                avg (fun h ↦ test p a (w, ((Paths.table M π k k').fillV y h, k, k'), π)) +
              flag (¬HwLoad2 M P π k k' y)) :=
        avg_mono fun π ↦ avg_mono fun k ↦ avg_mono fun k' ↦ avg_mono fun y ↦ hpt π k k' y
    _ = (avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
          avg fun y : Round → X ↦
            flag ((Paths.table M π k k').Inj y) * flag (HwLoad2 M P π k k' y) *
              avg fun h ↦ test p a (w, ((Paths.table M π k k').fillV y h, k, k'), π)) +
        avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
          avg fun y : Round → X ↦ flag (¬HwLoad2 M P π k k' y)) := by
        simp only [avg_add]
    _ ≤ _ := add_le_add le_rfl (avg_not_hwLoad2_masked_le p M hp)

end leanSphincs.QuantumGame.Qrpm.Load

end
