module

public import Proof.Qrpm.Assembly.Closed

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm

open Spec QuantumBridge StaticWave Compare
open scoped ENNReal

variable (p : Profile)

theorem secure :
    Secure (uniform PermWorld) quantumPermutation (permHonest p) p.limit (Curves.Qrpm.curve p) :=
  secure_of_frozen p (GraphRuntime.Staged.verified p)

theorem rpmWin_le {q : ℕ} {a : Adversary Ports} (ha : Bounded a q p.limit) :
    rpmWin p a ≤ Curves.Qrpm.curve p q := by
  have h := (secure p).apply_bounded q a ha
  rwa [sampledWin_qrpm, permutationWin_eq] at h

theorem rpmChoiceWin_le {q : ℕ} {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))}
    (ha : Bounded a q p.limit) : Choice.rpmChoiceWin p a ≤ Curves.Qrpm.curve p (2*q) := by
  rw [Choice.rpmChoiceWin_eq]
  exact rpmWin_le p (Choice.bounded_compile _ _ ha)

theorem rpmWin_half {q : ℕ} (hq : q ≤ 2^64) {a : Adversary Ports} (ha : Bounded a q p.limit) :
    rpmWin p a ≤ 2⁻¹ :=
  (rpmWin_le p ha).trans (Curves.Qrpm.curve_le_half p (hq.trans (by decide)))

theorem rpmChoiceWin_half {q : ℕ} (hq : q ≤ 2^64)
    {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))} (ha : Bounded a q p.limit) :
    Choice.rpmChoiceWin p a ≤ 2⁻¹ :=
  (rpmChoiceWin_le p ha).trans (Curves.Qrpm.curve_le_half p (by omega))

theorem secure_standard :
    Secure (uniform PermWorld) quantumPermutation (permHonest .standard) 340_000
      (Curves.Qrpm.curve .standard) := secure .standard

theorem secure_automated :
    Secure (uniform PermWorld) quantumPermutation (permHonest .automated) 32_610_000
      (Curves.Qrpm.curve .automated) := secure .automated

end leanSphincs.QuantumGame.Qrpm
