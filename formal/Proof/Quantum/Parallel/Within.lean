module

public import Proof.Quantum.Games.Within
public import Proof.Quantum.Parallel.One
public import Model.Quantum.Parallel.Instances

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum _root_.Quantum.Qrom Spec QuantumBridge
open scoped ENNReal

section

variable {I : Type} {R : I → QReg}
variable {P : ℕ} {Ω : Type}

theorem sampledWinWithin_eq_stop (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (reg P R))) (h : Ω → Honest) (q s : ℕ)
    (a : Adversary P R) : sampledWinWithin μ O h q s a = sampledWin μ O h (stop q s a) :=
  QuantumGame.sampledWinWithin_eq_stop μ O h q s a

variable {μ : Distribution Ω} {O : Ω → QuantumRuntime (directSpec (reg P R))}
  {h : Ω → Honest} {limit : ℕ} {bound : ℕ → ℝ≥0∞}

theorem secure_iff_bounded :
    Secure P R μ O h limit bound ↔
      ∀ (q : ℕ) (a : Adversary P R), Bounded a q limit →
        QuantumGame.sampledWin μ O h a ≤ bound q :=
  QuantumGame.secure_iff_bounded

theorem Secure.of_bounded
    (hb : ∀ (q : ℕ) (a : Adversary P R), Bounded a q limit →
      QuantumGame.sampledWin μ O h a ≤ bound q) :
    Secure P R μ O h limit bound :=
  QuantumGame.Secure.of_bounded hb

theorem Secure.apply_bounded (hs : Secure P R μ O h limit bound) (q : ℕ) (a : Adversary P R)
    (ha : Bounded a q limit) : QuantumGame.sampledWin μ O h a ≤ bound q :=
  QuantumGame.Secure.apply_bounded hs q a ha

end

variable {D : Type} [Fintype D] [DecidableEq D] {P : ℕ}

theorem romAtWithin_eq_stop (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary P (romReg D)) :
    romAtWithin enc p q s a = romAt enc p (stop q s a) := by
  rw [romAtWithin, sampledWinWithin_eq_stop, romAt]

theorem romChoiceAtWithin_eq_stop (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary P (choiceReg D)) :
    romChoiceAtWithin enc p q s a = romChoiceAt enc p (stop q s a) := by
  rw [romChoiceAtWithin, sampledWinWithin_eq_stop, romChoiceAt]

theorem romWinWithin_eq_stop (p : Profile) (q s : ℕ)
    (a : Adversary P (romReg Address)) :
    romWinWithin p q s a = romWin p (stop q s a) :=
  romAtWithin_eq_stop address p q s a

theorem romChoiceWinWithin_eq_stop (p : Profile) (q s : ℕ)
    (a : Adversary P (choiceReg Address)) :
    romChoiceWinWithin p q s a = romChoiceWin p (stop q s a) :=
  romChoiceAtWithin_eq_stop address p q s a

theorem rpmWinWithin_eq_stop (p : Profile) (q s : ℕ)
    (a : Adversary P Rpm) :
    rpmWinWithin p q s a = rpmWin p (stop q s a) := by
  rw [rpmWinWithin, sampledWinWithin_eq_stop, rpmWin]

theorem rpmChoiceWinWithin_eq_stop (p : Profile) (q s : ℕ)
    (a : Adversary P RpmC) :
    rpmChoiceWinWithin p q s a = rpmChoiceWin p (stop q s a) := by
  rw [rpmChoiceWinWithin, sampledWinWithin_eq_stop, rpmChoiceWin]

theorem permutationWinWithin_eq_stop {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (e : Model.KeccakState ≃ S) (p : Profile) (q s : ℕ) (a : Adversary P (rpmReg S)) :
    permutationWinWithin e p q s a = permutationWin e p (stop q s a) := by
  simp only [permutationWinWithin, winWithin_eq_stop, permutationWin, oracle, win]

theorem rpmWinWithin_eq (p : Profile) (q s : ℕ) (a : Adversary P Rpm) :
    rpmWinWithin p q s a = permutationWinWithin keccakStateEquiv p q s a := by
  rw [rpmWinWithin, sampledWinWithin_eq_stop, sampledWin, sampledWin_uniform, avg_prod]
  simp only [permutationWinWithin, winWithin_eq_stop]
  rfl

theorem romAtWithin_one (enc : Bytes → D) (p : Profile) (q s : ℕ) (a : Adversary 1 (romReg D)) :
    romAtWithin enc p q s a = QuantumGame.romAtWithin enc p q s (toScalar a) :=
  (sampledWinWithin_toScalar (uniform (HashWorld D)) (fun w ↦ romAct w.1 w.2.1)
    (hashHonest enc p) q s a).symm

theorem romChoiceAtWithin_one (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary 1 (choiceReg D)) :
    romChoiceAtWithin enc p q s a = Choice.romChoiceAtWithin enc p q s (toScalar a) :=
  (sampledWinWithin_toScalar (uniform (HashWorld D))
    (fun w ↦ Choice.choiceAct (Choice.romSplit D) (romAct w.1 w.2.1)) (hashHonest enc p) q s a).symm

theorem permutationWinWithin_one (p : Profile) (q s : ℕ) (a : Adversary 1 Rpm) :
    permutationWinWithin keccakStateEquiv p q s a =
      QuantumGame.permutationWinWithin keccakStateEquiv p q s (toScalar a) := by
  rw [← rpmWinWithin_eq, ← sampledWinWithin_qrpm]
  exact (sampledWinWithin_toScalar (uniform PermWorld) (fun w ↦ rpmAction w.1)
    (permHonest p) q s a).symm

theorem rpmChoiceWinWithin_one (p : Profile) (q s : ℕ) (a : Adversary 1 RpmC) :
    rpmChoiceWinWithin p q s a = Choice.rpmChoiceWinWithin p q s (toScalar a) :=
  (sampledWinWithin_toScalar (uniform PermWorld)
    (fun w ↦ Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction w.1)) (permHonest p) q s a).symm

end leanSphincs.QuantumGame.Parallel
