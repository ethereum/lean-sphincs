module

public import Proof.Quantum.Games.NoDirect
public import Proof.Quantum.Reverse.Security

@[expose] public section

namespace leanSphincs.QuantumGame.Reverse

open QuantumBridge Spec
open scoped ENNReal

theorem measured_security (p : Profile) :
    Secure (uniform PermWorld) classicalPermutation (permHonest p) p.limit
      fun q ↦ ((q + 920 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 159 := by
  cases p with
  | standard => exact secure_standard
  | automated => exact secure_automated

/-- With no direct queries, arbitrary local quantum computation cannot improve on
an adaptive classical signing strategy. This still charges the final verifier. -/
theorem rpmWin_zero (p : Profile) {a : Adversary (rpmReg (X × Z))}
    (ha : Bounded a 0 p.limit) : rpmWin p a ≤ 920 * (2 : ℝ≥0∞)⁻¹ ^ 159 := by
  simpa only [Nat.zero_add, Nat.cast_ofNat] using (measured_security p).qrpm_zero ha

theorem rpmChoiceWin_zero (p : Profile)
    {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))} (ha : Bounded a 0 p.limit) :
    Choice.rpmChoiceWin p a ≤ 920 * (2 : ℝ≥0∞)⁻¹ ^ 159 := by
  simpa only [Nat.zero_add, Nat.cast_ofNat] using (measured_security p).qrpm_choice_zero ha

end leanSphincs.QuantumGame.Reverse
