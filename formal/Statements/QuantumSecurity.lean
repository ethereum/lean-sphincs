module

public import Model.Quantum.Choice
public import Statements.QuantumBounds.Scalar
import Proof.Quantum.Curves.Monotone
import Proof.Quantum.Games.Within
import Proof.Qrom.Security
import Proof.Qrpm.Security
import Proof.Quantum.Reverse.Security

@[expose] public section

/-!
# Single-user strong unforgeability with quantum adversaries

`QuantumGame.Secure` charges direct oracle calls and signing requests separately. The choice
of a direct port is classical. Coherent port choice uses the same bound at `2*q` queries.
The last eight theorems give explicit bounds throughout the interval `0 ≤ q ≤ 2^64`.
-/

namespace leanSphincs

open QuantumGame QuantumBridge Spec
open scoped ENNReal

/-! ## Independent random functions, queried by XOR -/

section
variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
  (hinj : Set.InjOn enc {m | m.length ≤ 688})
include hinj

theorem qromUnforgeabilityStandard :
    Secure (uniform (QuantumGame.HashWorld D)) quantumHashes (hashHonest enc .standard) 340_000
      (Curves.Qrom.curve .standard) :=
  Qrom.secure_standard enc hinj

theorem qromUnforgeabilityAutomated :
    Secure (uniform (QuantumGame.HashWorld D)) quantumHashes (hashHonest enc .automated) 32_610_000
      (Curves.Qrom.curve .automated) :=
  Qrom.secure_automated enc hinj

end

variable (p : Profile) (q : ℕ)

theorem romWin_le (a : Adversary (romReg Address)) :
    romWinWithin p q p.limit a ≤ Curves.Qrom.curve p q :=
  Qrom.secure p address (fun _ hx _ hy ↦ address_inj hx hy) q a

theorem romWin_half (hq : q ≤ 2^64) (a : Adversary (romReg Address)) :
    romWinWithin p q p.limit a ≤ 2⁻¹ := by
  rw [romWinWithin_eq_stop]
  exact Qrom.romWin_half p hq (bounded_stop q p.limit a)

theorem romChoiceWin_le (a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg Address)) : Choice.romChoiceWinWithin p q p.limit a ≤ Curves.Qrom.curve p (2*q) := by
  rw [Choice.romChoiceWinWithin_eq_stop]
  exact Qrom.romChoiceWin_le p (bounded_stop q p.limit a)

theorem romChoiceWin_half (hq : q ≤ 2^64) (a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg Address)) : Choice.romChoiceWinWithin p q p.limit a ≤ 2⁻¹ := by
  rw [Choice.romChoiceWinWithin_eq_stop]
  exact Qrom.romChoiceWin_half p hq (bounded_stop q p.limit a)

/-! ## A uniform permutation with forward and inverse XOR ports -/

theorem qrpmUnforgeabilityStandard :
    Secure (uniform PermWorld) quantumPermutation (permHonest .standard) 340_000
      (Curves.Qrpm.curve .standard) := Qrpm.secure_standard

theorem qrpmUnforgeabilityAutomated :
    Secure (uniform PermWorld) quantumPermutation (permHonest .automated) 32_610_000
      (Curves.Qrpm.curve .automated) := Qrpm.secure_automated

/-- `permutationWinWithin` runs `Spec.scheme` over a permutation of the 25 Keccak lanes. -/
theorem permutationWin_le (a : Adversary (rpmReg (X × Z))) :
    permutationWinWithin keccakStateEquiv p q p.limit a ≤ Curves.Qrpm.curve p q := by
  rw [← sampledWinWithin_qrpm]
  exact Qrpm.secure p q a

theorem permutationWin_half (hq : q ≤ 2^64) (a : Adversary (rpmReg (X × Z))) : permutationWinWithin keccakStateEquiv p q p.limit a ≤ 2⁻¹ :=
  (permutationWin_le p q a).trans (Curves.Qrpm.curve_le_half p (hq.trans (by decide)))

theorem rpmChoiceWin_le (a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))) : Choice.rpmChoiceWinWithin p q p.limit a ≤ Curves.Qrpm.curve p (2*q) := by
  rw [Choice.rpmChoiceWinWithin_eq_stop]
  exact Qrpm.rpmChoiceWin_le p (bounded_stop q p.limit a)

theorem rpmChoiceWin_half (hq : q ≤ 2^64) (a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))) : Choice.rpmChoiceWinWithin p q p.limit a ≤ 2⁻¹ := by
  rw [Choice.rpmChoiceWinWithin_eq_stop]
  exact Qrpm.rpmChoiceWin_half p hq (bounded_stop q p.limit a)

/-! ## The same permutation with measured inputs -/

theorem rpmMeasuredUnforgeabilityStandard :
    Secure (uniform PermWorld) classicalPermutation (permHonest .standard) 340_000
      (fun q ↦ ((q + 829 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 143) := Reverse.secure_standard

theorem rpmMeasuredUnforgeabilityAutomated :
    Secure (uniform PermWorld) classicalPermutation (permHonest .automated) 32_610_000
      (fun q ↦ ((q + 829 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 143) := Reverse.secure_automated

/-! ## Uniform numerical bounds through `2^64` direct or coherent queries -/

theorem romWin_standard_le (hq : q ≤ 2^64) (a : Adversary (romReg Address)) : romWinWithin .standard q 340_000 a ≤ 797 / 2^20 :=
  (romWin_le .standard q a).trans ((qrom_mono .standard hq (by decide)).trans
    Curves.Qrom.standard_direct_64)

theorem romChoiceWin_standard_le (hq : q ≤ 2^64) (a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg Address)) : Choice.romChoiceWinWithin .standard q 340_000 a ≤ 794 / 2^18 :=
  (romChoiceWin_le .standard q a).trans ((qrom_mono .standard (Nat.mul_le_mul_left 2 hq) (by decide)).trans
    Curves.Qrom.standard_coherent_64)

theorem romWin_automated_le (hq : q ≤ 2^64) (a : Adversary (romReg Address)) : romWinWithin .automated q 32_610_000 a ≤ 788 / 2^20 :=
  (romWin_le .automated q a).trans ((qrom_mono .automated hq (by decide)).trans
    Curves.Qrom.automated_direct_64)

theorem romChoiceWin_automated_le (hq : q ≤ 2^64) (a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg Address)) : Choice.romChoiceWinWithin .automated q 32_610_000 a ≤ 787 / 2^18 :=
  (romChoiceWin_le .automated q a).trans ((qrom_mono .automated (Nat.mul_le_mul_left 2 hq) (by decide)).trans
    Curves.Qrom.automated_coherent_64)

theorem permutationWin_standard_le (hq : q ≤ 2^64) (a : Adversary (rpmReg (X × Z))) : permutationWinWithin keccakStateEquiv .standard q 340_000 a ≤ 519 / 2^13 :=
  (permutationWin_le .standard q a).trans ((qrpm_mono .standard hq (by decide)).trans
    Curves.Qrpm.standard_direct_64)

theorem rpmChoiceWin_standard_le (hq : q ≤ 2^64) (a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))) : Choice.rpmChoiceWinWithin .standard q 340_000 a ≤ 517 / 2^11 :=
  (rpmChoiceWin_le .standard q a).trans ((qrpm_mono .standard (Nat.mul_le_mul_left 2 hq) (by decide)).trans
    Curves.Qrpm.standard_coherent_64)

theorem permutationWin_automated_le (hq : q ≤ 2^64) (a : Adversary (rpmReg (X × Z))) : permutationWinWithin keccakStateEquiv .automated q 32_610_000 a ≤ 597 / 2^13 :=
  (permutationWin_le .automated q a).trans ((qrpm_mono .automated hq (by decide)).trans
    Curves.Qrpm.automated_direct_64)

theorem rpmChoiceWin_automated_le (hq : q ≤ 2^64) (a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))) : Choice.rpmChoiceWinWithin .automated q 32_610_000 a ≤ 597 / 2^11 :=
  (rpmChoiceWin_le .automated q a).trans ((qrpm_mono .automated (Nat.mul_le_mul_left 2 hq) (by decide)).trans
    Curves.Qrpm.automated_coherent_64)

end leanSphincs
