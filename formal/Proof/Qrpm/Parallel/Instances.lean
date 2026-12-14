module

public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Parallel.One

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

abbrev Rpm := rpmReg (X × Z)
abbrev RpmC : Unit → QReg := fun _ => QuantumGame.Choice.rpmChoiceReg (X × Z)

variable {P : ℕ}

noncomputable def permutations (P : ℕ) (w : PermWorld) := oracle P (rpmAction w.1)

noncomputable def choicePermutations (P : ℕ) (w : PermWorld) :=
  oracle P (QuantumGame.Choice.choiceAct (QuantumGame.Choice.rpmSplit (X × Z)) (rpmAction w.1))

noncomputable def rpmWin (p : Profile) (a : Adversary P Rpm) : ℝ≥0∞ :=
  sampledWin (uniform PermWorld) (permutations P) (permHonest p) a

noncomputable def rpmChoiceWin (p : Profile) (a : Adversary P RpmC) : ℝ≥0∞ :=
  sampledWin (uniform PermWorld) (choicePermutations P) (permHonest p) a

/-- The permutation is sampled once for the scheme, every lane and both directions. -/
noncomputable def permutationWin {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (e : KeccakState ≃ S) (p : Profile) (a : Adversary P (rpmReg S)) : ℝ≥0∞ :=
  avg fun σ : Equiv.Perm KeccakState => avg fun s : Seed =>
    win (act P (rpmAct (e.symm.trans (σ.trans e)))) (schemeAt p s σ) a

theorem rpmWin_eq (p : Profile) (a : Adversary P Rpm) :
    rpmWin p a = permutationWin keccakStateEquiv p a := by
  rw [rpmWin, sampledWin, sampledWin_uniform, avg_prod]
  simp only [permutationWin, schemeAt_eq]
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
