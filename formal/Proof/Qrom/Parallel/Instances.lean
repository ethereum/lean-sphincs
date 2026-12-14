module

public import Model.Quantum.Parallel.SufCma
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Model.Quantum.Parallel.Instances
public import Proof.Quantum.Games.HashBridge

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Spec
open scoped ENNReal

variable {D : Type} [Fintype D] [DecidableEq D] {P : ℕ}

theorem romChoiceAt_eq (enc : Bytes → D) (p : Profile) (a : Adversary P (choiceReg D)) :
    romChoiceAt enc p a = avg fun H ↦ avg fun Xp ↦ avg fun s ↦
      win (act P (Choice.choiceAct (Choice.romSplit D) (romAct H Xp)))
        (honest p s (romHashes enc H Xp)) a := by
  rw [romChoiceAt, sampledWin, sampledWin_uniform, avg_prod]
  refine avg_congr fun H ↦ ?_
  rw [avg_prod]
  simp only [hashHonest, hashScheme_eq, choiceHashes, oracle, win]

end leanSphincs.QuantumGame.Parallel
