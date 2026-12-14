module

public import Proof.Qrpm.Parallel.Instances
public import Proof.Qrom.Multi.Instances
public import Proof.Quantum.Multi.Widen

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

abbrev PermWorld (n : ℕ) := World n (Equiv.Perm KeccakState)

variable {n P : ℕ}

noncomputable def permutations (P : ℕ) (w : PermWorld n) := Parallel.oracle P (rpmAction w.1)

noncomputable def choicePermutations (P : ℕ) (w : PermWorld n) :=
  Parallel.oracle P (Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction w.1))

def permHonest (p : Profile) (w : PermWorld n) : Honest n :=
  fun i ↦ QuantumGame.permHonest p (w.1, w.2 i)

noncomputable def rpmWin (p : Profile) (a : Adversary n P Parallel.Rpm) : ℝ≥0∞ :=
  sampledWin (uniform (PermWorld n)) (permutations P) (permHonest p) a

noncomputable def rpmChoiceWin (p : Profile) (a : Adversary n P Parallel.RpmC) : ℝ≥0∞ :=
  sampledWin (uniform (PermWorld n)) (choicePermutations P) (permHonest p) a

/-- Each seed is independent. All key derivations, signatures, the verifier and both
query directions in every lane use the same permutation of the Keccak lanes. -/
noncomputable def permutationWin {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (e : KeccakState ≃ S) (p : Profile) (a : Adversary n P (rpmReg S)) : ℝ≥0∞ :=
  avg fun σ : Equiv.Perm KeccakState ↦ avg fun z : Fin n → Seed ↦
    winOf (Parallel.oracle P (rpmAct (e.symm.trans (σ.trans e)))) (fun i ↦ schemeAt p (z i) σ) a

theorem rpmWin_eq (p : Profile) (a : Adversary n P Parallel.Rpm) :
    rpmWin p a = permutationWin keccakStateEquiv p a := by
  rw [rpmWin, sampledWin_uniform, avg_prod]
  simp only [permutationWin, schemeAt_eq]
  rfl

theorem rpmSecure_widen (p : Profile) {B s : ℕ} {b : ℕ → ℝ≥0∞}
    (h : Secure n (2 * P) Parallel.Rpm (uniform (PermWorld n)) (permutations (2 * P))
      (permHonest p) B s b) :
    Secure n P Parallel.RpmC (uniform (PermWorld n)) (choicePermutations P) (permHonest p) B s b :=
  secure_widen (Choice.rpmSplit (X × Z)) (Choice.rpmDummies 0)
    (A := fun w : PermWorld n ↦ rpmAction w.1)
    (fun w ↦ Choice.rpmDummies_fixed 0 (keccakStateEquiv.symm.trans
      (w.1.trans keccakStateEquiv))) h

end leanSphincs.QuantumGame.Multi
