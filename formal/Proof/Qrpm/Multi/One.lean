module

public import Proof.Qrpm.Multi.Instances
public import Proof.Quantum.Multi.One

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

variable {P : ℕ}

def OneUser.permWorld : QuantumGame.PermWorld ≃ PermWorld 1 where
  toFun w := (w.1, fun _ ↦ w.2)
  invFun w := (w.1, w.2 0)
  left_inv _ := rfl
  right_inv w := Prod.ext rfl (funext fun i ↦ congrArg w.2 (Subsingleton.elim 0 i))

private theorem sample_one {I : Type} {R : I → QReg} (p : Profile)
    (O : Equiv.Perm KeccakState → QuantumRuntime (directSpec (Parallel.reg P R)))
    (a : Adversary 1 P R) :
    sampledWin (uniform (PermWorld 1)) (fun w ↦ O w.1) (permHonest p) a =
      sampledWin (uniform QuantumGame.PermWorld) (fun w ↦ O w.1)
        (fun w _ ↦ QuantumGame.permHonest p w) a := by
  rw [sampledWin_uniform, sampledWin_uniform]
  exact (avg_equiv OneUser.permWorld _).symm

theorem permutationWin_one (p : Profile) (a : Adversary 1 P Parallel.Rpm) :
    permutationWin keccakStateEquiv p a = Parallel.permutationWin keccakStateEquiv p (toParallel a) := by
  rw [← rpmWin_eq, ← Parallel.rpmWin_eq]
  exact (sample_one p (fun σ ↦ Parallel.oracle P (rpmAction σ)) a).trans
    (sampledWin_toParallel _ _ _ a).symm

theorem rpmChoiceWin_one (p : Profile) (a : Adversary 1 P Parallel.RpmC) :
    rpmChoiceWin p a = Parallel.rpmChoiceWin p (toParallel a) :=
  (sample_one p (fun σ ↦ Parallel.oracle P (Choice.choiceAct (Choice.rpmSplit (X × Z))
    (rpmAction σ))) a).trans (sampledWin_toParallel _ _ _ a).symm

private theorem secure_perm_one {I : Type} {R : I → QReg} (p : Profile)
    (O : Equiv.Perm KeccakState → QuantumRuntime (directSpec (Parallel.reg P R)))
    (B : ℕ) (b : ℕ → ℝ≥0∞) :
    Secure 1 P R (uniform (PermWorld 1)) (fun w ↦ O w.1) (permHonest p) B p.limit b ↔
    Parallel.Secure P R (uniform QuantumGame.PermWorld) (fun w ↦ O w.1)
      (QuantumGame.permHonest p) (min B p.limit) b := by
  rw [← multiSecure_one]
  simp only [Secure, sample_one p O]

theorem rpmSecure_one (p : Profile) (P B : ℕ) (b : ℕ → ℝ≥0∞) :
    Secure 1 P Parallel.Rpm (uniform (PermWorld 1)) (permutations P) (permHonest p) B p.limit b ↔
    Parallel.Secure P Parallel.Rpm (uniform QuantumGame.PermWorld) (Parallel.permutations P)
      (QuantumGame.permHonest p) (min B p.limit) b :=
  secure_perm_one p (fun σ ↦ Parallel.oracle P (rpmAction σ)) B b

theorem rpmChoiceSecure_one (p : Profile) (P B : ℕ) (b : ℕ → ℝ≥0∞) :
    Secure 1 P Parallel.RpmC (uniform (PermWorld 1)) (choicePermutations P) (permHonest p) B p.limit b ↔
    Parallel.Secure P Parallel.RpmC (uniform QuantumGame.PermWorld) (Parallel.choicePermutations P)
      (QuantumGame.permHonest p) (min B p.limit) b :=
  secure_perm_one p (fun σ ↦ Parallel.oracle P (Choice.choiceAct (Choice.rpmSplit (X × Z))
    (rpmAction σ))) B b

theorem rpmSecure_one_one (p : Profile) (B : ℕ) (b : ℕ → ℝ≥0∞) :
    Secure 1 1 Parallel.Rpm (uniform (PermWorld 1)) (permutations 1) (permHonest p) B p.limit b ↔
    QuantumGame.Secure (uniform QuantumGame.PermWorld) quantumPermutation
      (QuantumGame.permHonest p) (min B p.limit) b :=
  (rpmSecure_one p 1 B b).trans (Parallel.secure_one_iff (uniform QuantumGame.PermWorld)
    (fun w ↦ rpmAction w.1) (QuantumGame.permHonest p) (min B p.limit) b)

theorem rpmChoiceSecure_one_one (p : Profile) (B : ℕ) (b : ℕ → ℝ≥0∞) :
    Secure 1 1 Parallel.RpmC (uniform (PermWorld 1)) (choicePermutations 1) (permHonest p) B p.limit b ↔
    QuantumGame.Secure (uniform QuantumGame.PermWorld)
      (fun w ↦ unitaryOracle (Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction w.1)))
      (QuantumGame.permHonest p) (min B p.limit) b :=
  (rpmChoiceSecure_one p 1 B b).trans (Parallel.secure_one_iff (uniform QuantumGame.PermWorld)
    (fun w ↦ Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction w.1))
    (QuantumGame.permHonest p) (min B p.limit) b)

end leanSphincs.QuantumGame.Multi
