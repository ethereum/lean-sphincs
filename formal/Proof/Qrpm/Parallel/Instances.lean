module

public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Parallel.One
public import Model.Quantum.Parallel.Instances

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

variable {P : ℕ}

theorem rpmWin_eq (p : Profile) (a : Adversary P Rpm) :
    rpmWin p a = permutationWin keccakStateEquiv p a := by
  rw [rpmWin, sampledWin, sampledWin_uniform, avg_prod]
  rfl

theorem permutationWin_one (p : Profile) (a : Adversary 1 Rpm) :
    permutationWin keccakStateEquiv p a = QuantumGame.permutationWin keccakStateEquiv p (toScalar a) := by
  simp only [permutationWin, QuantumGame.permutationWin, win_toScalar]

theorem rpmChoiceWin_one (p : Profile) (a : Adversary 1 RpmC) :
    rpmChoiceWin p a = QuantumGame.Choice.rpmChoiceWin p (toScalar a) := by
  rw [rpmChoiceWin, sampledWin, sampledWin_uniform, avg_prod]
  simp only [QuantumGame.Choice.rpmChoiceWin, win_toScalar]
  rfl

theorem rpmSecure_one (p : Profile) (b : ℕ → ℝ≥0∞) :
    Secure 1 Rpm (uniform PermWorld) (permutations 1) (permHonest p) p.limit b ↔
      QuantumGame.Secure (uniform PermWorld) quantumPermutation (permHonest p) p.limit b :=
  secure_one_iff (uniform PermWorld) (fun w => rpmAction w.1) (permHonest p) p.limit b

theorem rpmChoiceSecure_one (p : Profile) (b : ℕ → ℝ≥0∞) :
    Secure 1 RpmC (uniform PermWorld) (choicePermutations 1) (permHonest p) p.limit b ↔
      QuantumGame.Secure (uniform PermWorld) (fun w => unitaryOracle
        (QuantumGame.Choice.choiceAct (QuantumGame.Choice.rpmSplit (X × Z)) (rpmAction w.1)))
        (permHonest p) p.limit b :=
  secure_one_iff (uniform PermWorld) (fun w =>
    QuantumGame.Choice.choiceAct (QuantumGame.Choice.rpmSplit (X × Z)) (rpmAction w.1))
    (permHonest p) p.limit b

theorem rpmWin_directToChoice (p : Profile) (a : Adversary P Rpm) :
    rpmChoiceWin p (directToChoice (QuantumGame.Choice.rpmSplit (X × Z)) a) = rpmWin p a :=
  sampledWin_directToChoice _ (uniform PermWorld) (fun w => rpmAction w.1) (permHonest p) a

theorem rpmSecure_widen (p : Profile) {b : ℕ → ℝ≥0∞}
    (h : Secure (2 * P) Rpm (uniform PermWorld) (permutations (2 * P)) (permHonest p) p.limit b) :
    Secure P RpmC (uniform PermWorld) (choicePermutations P) (permHonest p) p.limit b :=
  secure_widen (QuantumGame.Choice.rpmSplit (X × Z)) (QuantumGame.Choice.rpmDummies 0)
    (A := fun w : PermWorld => rpmAction w.1)
    (fun w => QuantumGame.Choice.rpmDummies_fixed 0 (keccakStateEquiv.symm.trans
      (w.1.trans keccakStateEquiv))) h

end leanSphincs.QuantumGame.Parallel
