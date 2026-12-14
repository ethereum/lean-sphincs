module

public import Proof.Qrpm.Multi.Instances
public import Proof.Quantum.Multi.One

@[expose] public section

/-!
# One user of the shared-permutation games is the single-key permutation game

The one-user world `(σ, S)` with `S : Fin 1 → Seed` is the scalar world `(σ, S 0)`
(`OneUser.permWorld`), and the uniform laws correspond along that bijection. Within `q` rounds,
`B` signing requests and `s` per user the one-user mass is the single-key mass within `q` rounds
and `min B s` requests, for direct and coherent direction choice, in both directions. At width one
this is the scalar game.
-/

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

variable {P : ℕ}

def OneUser.permWorld : QuantumGame.PermWorld ≃ PermWorld 1 where
  toFun w := (w.1, fun _ ↦ w.2)
  invFun w := (w.1, w.2 0)
  left_inv _ := rfl
  right_inv w := Prod.ext rfl (funext fun i ↦ congrArg w.2 (Subsingleton.elim 0 i))

theorem OneUser.permHonest_permWorld (p : Profile) (w : QuantumGame.PermWorld) :
    permHonest p (OneUser.permWorld w) = fun _ ↦ QuantumGame.permHonest p w :=
  funext fun _ ↦ rfl

section
variable {I : Type} {R : I → QReg} (p : Profile)
  (O : Equiv.Perm KeccakState → QuantumRuntime (directSpec (Parallel.reg P R)))

private theorem sample_one (a : Adversary 1 P R) :
    sampledWin (uniform (PermWorld 1)) (fun w ↦ O w.1) (permHonest p) a =
      Parallel.sampledWin (uniform QuantumGame.PermWorld) (fun w ↦ O w.1)
        (QuantumGame.permHonest p) (toParallel a) := by
  rw [sampledWin_uniform, Parallel.sampledWin, QuantumGame.sampledWin_uniform]
  refine (avg_equiv OneUser.permWorld _).symm.trans (avg_congr fun w ↦ ?_)
  rw [OneUser.permHonest_permWorld]
  exact (winOf_toParallel _ _ a).symm

private theorem sampleWithin_one (q B s : ℕ) (a : Adversary 1 P R) :
    sampledWinWithin (uniform (PermWorld 1)) (fun w ↦ O w.1) (permHonest p) q B s a =
      Parallel.sampledWinWithin (uniform QuantumGame.PermWorld) (fun w ↦ O w.1)
        (QuantumGame.permHonest p) q (min B s) (toParallel a) := by
  rw [sampledWinWithin_uniform, OneUser.sampledWinWithin_uniform]
  refine (avg_equiv OneUser.permWorld _).symm.trans (avg_congr fun w ↦ ?_)
  rw [OneUser.permHonest_permWorld]
  exact (winWithin_toParallel _ _ q B s a).symm

private theorem sampleWithin_ofParallel (q B s : ℕ) (a : Parallel.Adversary P R) :
    sampledWinWithin (uniform (PermWorld 1)) (fun w ↦ O w.1) (permHonest p) q B s
        (ofParallel a) =
      Parallel.sampledWinWithin (uniform QuantumGame.PermWorld) (fun w ↦ O w.1)
        (QuantumGame.permHonest p) q (min B s) a := by
  rw [sampledWinWithin_uniform, OneUser.sampledWinWithin_uniform]
  exact (avg_equiv OneUser.permWorld _).symm.trans
    (avg_congr fun _ ↦ winWithin_ofParallel _ _ q B s a)

private theorem secure_perm_one (B s : ℕ) (b : ℕ → ℝ≥0∞) :
    Secure 1 P R (uniform (PermWorld 1)) (fun w ↦ O w.1) (permHonest p) B s b ↔
      Parallel.Secure P R (uniform QuantumGame.PermWorld) (fun w ↦ O w.1)
        (QuantumGame.permHonest p) (min B s) b :=
  ⟨fun hs q a ↦ (sampleWithin_ofParallel p O q B s a).symm.trans_le (hs q (ofParallel a)),
    fun hs q a ↦ (sampleWithin_one p O q B s a).trans_le (hs q (toParallel a))⟩

end

theorem permutationWin_one (p : Profile) (a : Adversary 1 P Parallel.Rpm) :
    permutationWin keccakStateEquiv p a =
      Parallel.permutationWin keccakStateEquiv p (toParallel a) := by
  rw [← rpmWin_eq, ← Parallel.rpmWin_eq]
  exact sample_one p (fun σ ↦ Parallel.oracle P (rpmAction σ)) a

theorem rpmChoiceWin_one (p : Profile) (a : Adversary 1 P Parallel.RpmC) :
    rpmChoiceWin p a = Parallel.rpmChoiceWin p (toParallel a) :=
  sample_one p (fun σ ↦ Parallel.oracle P (Choice.choiceAct (Choice.rpmSplit (X × Z))
    (rpmAction σ))) a

/-- **One user, counted, direct.** The total cap `B` and the per-user cap `s` become the single
signing cap `min B s`. -/
theorem permutationWinWithin_one (p : Profile) (q B s : ℕ) (a : Adversary 1 P Parallel.Rpm) :
    permutationWinWithin keccakStateEquiv p q B s a =
      Parallel.permutationWinWithin keccakStateEquiv p q (min B s) (toParallel a) := by
  rw [← rpmWinWithin_eq]
  refine (sampleWithin_one p (fun σ ↦ Parallel.oracle P (rpmAction σ)) q B s a).trans ?_
  rw [OneUser.sampledWinWithin_uniform, avg_prod]
  rfl

theorem rpmWinWithin_one (p : Profile) (q B s : ℕ) (a : Adversary 1 P Parallel.Rpm) :
    rpmWinWithin p q B s a = Parallel.rpmWinWithin p q (min B s) (toParallel a) :=
  sampleWithin_one p (fun σ ↦ Parallel.oracle P (rpmAction σ)) q B s a

/-- **One user, counted, coherent directions.** -/
theorem rpmChoiceWinWithin_one (p : Profile) (q B s : ℕ) (a : Adversary 1 P Parallel.RpmC) :
    rpmChoiceWinWithin p q B s a = Parallel.rpmChoiceWinWithin p q (min B s) (toParallel a) :=
  sampleWithin_one p (fun σ ↦ Parallel.oracle P (Choice.choiceAct (Choice.rpmSplit (X × Z))
    (rpmAction σ))) q B s a

theorem permutationWinWithin_one_one (p : Profile) (q B s : ℕ)
    (a : Adversary 1 1 Parallel.Rpm) :
    permutationWinWithin keccakStateEquiv p q B s a =
      QuantumGame.permutationWinWithin keccakStateEquiv p q (min B s)
        (Parallel.toScalar (toParallel a)) := by
  rw [permutationWinWithin_one]
  simp only [Parallel.permutationWinWithin, QuantumGame.permutationWinWithin,
    Parallel.winWithin_toScalar]

theorem rpmChoiceWinWithin_one_one (p : Profile) (q B s : ℕ)
    (a : Adversary 1 1 Parallel.RpmC) :
    rpmChoiceWinWithin p q B s a =
      Choice.rpmChoiceWinWithin p q (min B s) (Parallel.toScalar (toParallel a)) :=
  (rpmChoiceWinWithin_one p q B s a).trans (Parallel.sampledWinWithin_toScalar _
    (fun w : QuantumGame.PermWorld ↦ Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction w.1))
    _ q (min B s) _).symm

theorem rpmSecure_one (p : Profile) (P B s : ℕ) (b : ℕ → ℝ≥0∞) :
    Secure 1 P Parallel.Rpm (uniform (PermWorld 1)) (permutations P) (permHonest p) B s b ↔
    Parallel.Secure P Parallel.Rpm (uniform QuantumGame.PermWorld) (Parallel.permutations P)
      (QuantumGame.permHonest p) (min B s) b :=
  secure_perm_one p (fun σ ↦ Parallel.oracle P (rpmAction σ)) B s b

theorem rpmChoiceSecure_one (p : Profile) (P B s : ℕ) (b : ℕ → ℝ≥0∞) :
    Secure 1 P Parallel.RpmC (uniform (PermWorld 1)) (choicePermutations P) (permHonest p) B s b ↔
    Parallel.Secure P Parallel.RpmC (uniform QuantumGame.PermWorld) (Parallel.choicePermutations P)
      (QuantumGame.permHonest p) (min B s) b :=
  secure_perm_one p (fun σ ↦ Parallel.oracle P (Choice.choiceAct (Choice.rpmSplit (X × Z))
    (rpmAction σ))) B s b

theorem rpmSecure_one_one (p : Profile) (B s : ℕ) (b : ℕ → ℝ≥0∞) :
    Secure 1 1 Parallel.Rpm (uniform (PermWorld 1)) (permutations 1) (permHonest p) B s b ↔
    QuantumGame.Secure (uniform QuantumGame.PermWorld) quantumPermutation
      (QuantumGame.permHonest p) (min B s) b :=
  (rpmSecure_one p 1 B s b).trans (Parallel.secure_one_iff (uniform QuantumGame.PermWorld)
    (fun w ↦ rpmAction w.1) (QuantumGame.permHonest p) (min B s) b)

theorem rpmChoiceSecure_one_one (p : Profile) (B s : ℕ) (b : ℕ → ℝ≥0∞) :
    Secure 1 1 Parallel.RpmC (uniform (PermWorld 1)) (choicePermutations 1) (permHonest p) B s b ↔
    QuantumGame.Secure (uniform QuantumGame.PermWorld)
      (fun w ↦ unitaryOracle (Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction w.1)))
      (QuantumGame.permHonest p) (min B s) b :=
  (rpmChoiceSecure_one p 1 B s b).trans (Parallel.secure_one_iff (uniform QuantumGame.PermWorld)
    (fun w ↦ Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction w.1))
    (QuantumGame.permHonest p) (min B s) b)

end leanSphincs.QuantumGame.Multi
