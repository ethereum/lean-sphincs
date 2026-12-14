module

public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Budget.Game

@[expose] public section

namespace leanSphincs.QuantumGame

open Spec QuantumBridge _root_.Quantum.Qrom

variable {D : Type} [Fintype D] [DecidableEq D]

theorem romAtWithin_eq_stop (enc : Bytes → D) (p : Profile) (q s : ℕ) (a : Adversary (romReg D)) :
    romAtWithin enc p q s a = romAt enc p (stop q s a) := by
  rw [romAtWithin, sampledWinWithin_eq_stop, sampledWin_qrom]

theorem romWinWithin_eq_stop (p : Profile) (q s : ℕ) (a : Adversary (romReg Address)) :
    romWinWithin p q s a = romWin p (stop q s a) :=
  romAtWithin_eq_stop address p q s a

theorem permutationWinWithin_eq_stop {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (e : Model.KeccakState ≃ S) (p : Profile) (q s : ℕ) (a : Adversary (rpmReg S)) :
    permutationWinWithin e p q s a = permutationWin e p (stop q s a) := by
  simp only [permutationWinWithin, winWithin_eq_stop, permutationWin, win]

theorem sampledWinWithin_qrpm (p : Profile) (q s : ℕ) (a : Adversary (rpmReg (X × Z))) :
    rpmWinWithin p q s a = permutationWinWithin keccakStateEquiv p q s a := by
  rw [rpmWinWithin, sampledWinWithin_eq_stop, sampledWin_qrpm, permutationWinWithin_eq_stop]

theorem rpmWinWithin_eq_stop (p : Profile) (q s : ℕ) (a : Adversary (rpmReg (X × Z))) :
    rpmWinWithin p q s a = rpmWin p (stop q s a) := by
  rw [sampledWinWithin_qrpm, permutationWinWithin_eq_stop, permutationWin_eq]

namespace Choice

theorem romChoiceAtWithin_eq_stop (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary (fun _ : Unit ↦ romChoiceReg D)) :
    romChoiceAtWithin enc p q s a = romChoiceAt enc p (stop q s a) := by
  rw [romChoiceAtWithin, sampledWinWithin_eq_stop, sampledWin_uniform, avg_prod]
  refine avg_congr fun H ↦ ?_
  rw [avg_prod]
  rfl

theorem romChoiceWinWithin_eq_stop (p : Profile) (q s : ℕ)
    (a : Adversary (fun _ : Unit ↦ romChoiceReg Address)) :
    romChoiceWinWithin p q s a = romChoiceWin p (stop q s a) :=
  romChoiceAtWithin_eq_stop address p q s a

theorem rpmChoiceWinWithin_eq_stop (p : Profile) (q s : ℕ)
    (a : Adversary (fun _ : Unit ↦ rpmChoiceReg (X × Z))) :
    rpmChoiceWinWithin p q s a = rpmChoiceWin p (stop q s a) := by
  rw [rpmChoiceWinWithin, sampledWinWithin_eq_stop, sampledWin_uniform, avg_prod]
  rfl

end Choice

end leanSphincs.QuantumGame
