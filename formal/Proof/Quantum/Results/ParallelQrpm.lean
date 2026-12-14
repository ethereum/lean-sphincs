module

public import Model.Quantum.Security
public import Proof.Quantum.Parallel.OneDef
public import Proof.Quantum.Bounds.QrpmTables
import Proof.Quantum.Parallel.Within
import Proof.Qrpm.Parallel.Security
import Proof.Qrpm.Parallel.Tables.Work

@[expose] public section

/-!
# Parallel-depth strong unforgeability in the quantum random permutation model

One permutation serves every slot in both directions. A direct layer carries a classical
vector of directions. A coherent layer has independent direction registers and is bounded
at twice the width, with no depth overhead. All work budgets count logical slots.
-/

namespace leanSphincs.QuantumEstimates

open QuantumGame QuantumBridge Spec Model
open scoped ENNReal

/-! ## Width one -/

theorem parallelPermutationWin_one (p : Profile) (q s : ℕ) (a : Parallel.Adversary 1 Parallel.Rpm) :
  Parallel.permutationWinWithin keccakStateEquiv p q s a =
    QuantumGame.permutationWinWithin keccakStateEquiv p q s (Parallel.toScalar a) :=
  Parallel.permutationWinWithin_one p q s a

theorem parallelRpmChoiceWin_one (p : Profile) (q s : ℕ) (a : Parallel.Adversary 1 Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin p q s a = QuantumGame.Choice.rpmChoiceWinWithin p q s (Parallel.toScalar a) :=
  Parallel.rpmChoiceWinWithin_one p q s a

theorem parallelQrpmSecure_one (p : Profile) (b : ℕ → ℝ≥0∞) :
  Parallel.Secure 1 Parallel.Rpm (uniform PermWorld) (Parallel.permutations 1)
    (permHonest p) p.limit b ↔
  QuantumGame.Secure (uniform PermWorld) quantumPermutation (permHonest p) p.limit b :=
  Parallel.rpmSecure_one p b

theorem parallelQrpmChoiceSecure_one (p : Profile) (b : ℕ → ℝ≥0∞) :
  Parallel.Secure 1 Parallel.RpmC (uniform PermWorld) (Parallel.choicePermutations 1)
    (permHonest p) p.limit b ↔
  QuantumGame.Secure (uniform PermWorld)
    (fun w => unitaryOracle (QuantumGame.Choice.choiceAct
      (QuantumGame.Choice.rpmSplit (X × Z)) (rpmAction w.1)))
    (permHonest p) p.limit b :=
  Parallel.rpmChoiceSecure_one p b

/-! ## Uniform permutation security -/

theorem parallelQrpmUnforgeability (p : Profile) (P : ℕ) :
  Parallel.Secure P Parallel.Rpm (uniform PermWorld) (Parallel.permutations P)
    (permHonest p) p.limit (Parallel.Qrpm.curve p P) :=
  Parallel.Qrpm.secure p P

theorem parallelQrpmChoiceUnforgeability (p : Profile) (P : ℕ) :
  Parallel.Secure P Parallel.RpmC (uniform PermWorld) (Parallel.choicePermutations P)
    (permHonest p) p.limit (Parallel.Qrpm.curve p (2 * P)) :=
  Parallel.rpmSecure_widen p (parallelQrpmUnforgeability p (2 * P))

theorem parallelQrpmUnforgeabilityStandard (P : ℕ) :
  Parallel.Secure P Parallel.Rpm (uniform PermWorld) (Parallel.permutations P)
    (permHonest .standard) 130_687 (Parallel.Qrpm.curve .standard P) :=
  parallelQrpmUnforgeability .standard P

theorem parallelQrpmUnforgeabilityAutomated (P : ℕ) :
  Parallel.Secure P Parallel.Rpm (uniform PermWorld) (Parallel.permutations P)
    (permHonest .automated) 33_981_680 (Parallel.Qrpm.curve .automated P) :=
  parallelQrpmUnforgeability .automated P

theorem parallelQrpmChoiceUnforgeabilityStandard (P : ℕ) :
  Parallel.Secure P Parallel.RpmC (uniform PermWorld) (Parallel.choicePermutations P)
    (permHonest .standard) 130_687 (Parallel.Qrpm.curve .standard (2 * P)) :=
  parallelQrpmChoiceUnforgeability .standard P

theorem parallelQrpmChoiceUnforgeabilityAutomated (P : ℕ) :
  Parallel.Secure P Parallel.RpmC (uniform PermWorld) (Parallel.choicePermutations P)
    (permHonest .automated) 33_981_680 (Parallel.Qrpm.curve .automated (2 * P)) :=
  parallelQrpmChoiceUnforgeability .automated P

/-! ## Winning probabilities for the concrete scheme -/

theorem parallelRpmWin_eq (p : Profile) (P q s : ℕ) (a : Parallel.Adversary P Parallel.Rpm) :
  Parallel.rpmWinWithin p q s a = Parallel.permutationWinWithin keccakStateEquiv p q s a :=
  Parallel.rpmWinWithin_eq p q s a

theorem parallelPermutationWin_le (p : Profile) (P q : ℕ) (a : Parallel.Adversary P Parallel.Rpm) :
  Parallel.permutationWinWithin keccakStateEquiv p q p.limit a ≤ Parallel.Qrpm.curve p P q := by
  rw [← parallelRpmWin_eq]
  exact parallelQrpmUnforgeability p P q a

theorem parallelRpmChoiceWin_le (p : Profile) (P q : ℕ) (a : Parallel.Adversary P Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin p q p.limit a ≤ Parallel.Qrpm.curve p (2 * P) q :=
  parallelQrpmChoiceUnforgeability p P q a

/-! ## Closed polynomial bounds -/

theorem parallelPermutationWin_standard_closed (P q : ℕ) (a : Parallel.Adversary P Parallel.Rpm) :
  Parallel.permutationWinWithin keccakStateEquiv .standard q 130_687 a ≤
    (2700 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 1728 * P * q * 2^20) / 2^160 + 3 / 2^56 :=
  (parallelPermutationWin_le .standard P q a).trans (Parallel.Qrpm.standard_closed P q)

theorem parallelPermutationWin_automated_closed (P q : ℕ) (a : Parallel.Adversary P Parallel.Rpm) :
  Parallel.permutationWinWithin keccakStateEquiv .automated q 33_981_680 a ≤
    (3888 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 1728 * P * q) / 2^160 + 3 / 2^56 :=
  (parallelPermutationWin_le .automated P q a).trans (Parallel.Qrpm.automated_closed P q)

theorem parallelRpmChoiceWin_standard_closed (P q : ℕ) (a : Parallel.Adversary P Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin .standard q 130_687 a ≤
    (5400 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3456 * P * q * 2^20) / 2^160 + 3 / 2^56 :=
  (parallelRpmChoiceWin_le .standard P q a).trans (Parallel.Qrpm.standard_choice_closed P q)

theorem parallelRpmChoiceWin_automated_closed (P q : ℕ) (a : Parallel.Adversary P Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin .automated q 33_981_680 a ≤
    (7776 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3456 * P * q) / 2^160 + 3 / 2^56 :=
  (parallelRpmChoiceWin_le .automated P q a).trans (Parallel.Qrpm.automated_choice_closed P q)

/-! ## Depth and width grid -/

theorem parallelPermutationWin_grid (p : Profile) (i : Fin 6) (j : Fin 7) (P q : ℕ)
    (hw : P ≤ Parallel.width j) (hq : q ≤ Parallel.depth i)
    (a : Parallel.Adversary P Parallel.Rpm) :
  Parallel.permutationWinWithin keccakStateEquiv p q p.limit a ≤ Parallel.Qrpm.upper p .direct i j :=
  (parallelPermutationWin_le p P q a).trans
    (Parallel.Qrpm.curve_grid p .direct i j hw hq)

theorem parallelRpmChoiceWin_grid (p : Profile) (i : Fin 6) (j : Fin 7) (P q : ℕ)
    (hw : P ≤ Parallel.width j) (hq : q ≤ Parallel.depth i)
    (a : Parallel.Adversary P Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin p q p.limit a ≤ Parallel.Qrpm.upper p .coherent i j :=
  (parallelRpmChoiceWin_le p P q a).trans
    (Parallel.Qrpm.curve_grid p .coherent i j hw hq)

/-! ## Half-success work thresholds -/

theorem parallelRpmWidth_boundary (p : Profile) (m : Parallel.Qrpm.Mode) (i : Fin 6) :
  Parallel.Qrpm.raw p (Parallel.Qrpm.slots m (Parallel.Qrpm.lastWidth p m i)) (Parallel.depth i) ≤ 2⁻¹ ∧
  2⁻¹ < Parallel.Qrpm.raw p (Parallel.Qrpm.slots m (Parallel.Qrpm.lastWidth p m i + 1)) (Parallel.depth i) :=
  Parallel.Qrpm.width_boundary p m i

theorem parallelPermutationWin_work_half (p : Profile) (i : Fin 6) (P q : ℕ)
    (hq : q ≤ Parallel.depth i) (hw : P * q ≤ Parallel.Qrpm.work p .direct i)
    (a : Parallel.Adversary P Parallel.Rpm) :
  Parallel.permutationWinWithin keccakStateEquiv p q p.limit a ≤ 2⁻¹ :=
  (parallelPermutationWin_le p P q a).trans
    (Parallel.Qrpm.work_half p .direct i hq hw)

theorem parallelRpmChoiceWin_work_half (p : Profile) (i : Fin 6) (P q : ℕ)
    (hq : q ≤ Parallel.depth i) (hw : P * q ≤ Parallel.Qrpm.work p .coherent i)
    (a : Parallel.Adversary P Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin p q p.limit a ≤ 2⁻¹ :=
  (parallelRpmChoiceWin_le p P q a).trans
    (Parallel.Qrpm.work_half p .coherent i hq hw)

theorem parallelPermutationWin_depth40_half (p : Profile) (P q : ℕ)
    (hq : q ≤ 2^40) (hw : P * q ≤ (if p = .standard then 2^109 else 2^108))
    (a : Parallel.Adversary P Parallel.Rpm) :
  Parallel.permutationWinWithin keccakStateEquiv p q p.limit a ≤ 2⁻¹ :=
  (parallelPermutationWin_le p P q a).trans
    (Parallel.Qrpm.depth40_half_direct p hq hw)

theorem parallelRpmChoiceWin_depth40_half (p : Profile) (P q : ℕ)
    (hq : q ≤ 2^40) (hw : P * q ≤ (if p = .standard then 2^108 else 2^107))
    (a : Parallel.Adversary P Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin p q p.limit a ≤ 2⁻¹ :=
  (parallelRpmChoiceWin_le p P q a).trans
    (Parallel.Qrpm.depth40_half_coherent p hq hw)
end leanSphincs.QuantumEstimates
