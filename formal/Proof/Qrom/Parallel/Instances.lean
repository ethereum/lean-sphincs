module

public import Model.Quantum.Parallel.SufCma
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Spec
open scoped ENNReal

variable {D : Type} [Fintype D] [DecidableEq D] {P : ℕ}

/-- A classical vector of port indices, with one pair of fixed tables for all lanes. -/
noncomputable def hashes (P : ℕ) (w : HashWorld D) := oracle P (romAct w.1 w.2.1)

/-- In the controlled game every lane has its own coherent summand tag. -/
abbrev choiceReg (D : Type) [Fintype D] [DecidableEq D] : Unit → QReg :=
  fun _ ↦ Choice.romChoiceReg D

noncomputable def choiceHashes (P : ℕ) (w : HashWorld D) :=
  oracle P (Choice.choiceAct (Choice.romSplit D) (romAct w.1 w.2.1))

noncomputable def romAt (enc : Bytes → D) (p : Profile) (a : Adversary P (romReg D)) : ℝ≥0∞ :=
  sampledWin (uniform (HashWorld D)) (hashes P) (hashHonest enc p) a

noncomputable def romChoiceAt (enc : Bytes → D) (p : Profile) (a : Adversary P (choiceReg D)) :
    ℝ≥0∞ := sampledWin (uniform (HashWorld D)) (choiceHashes P) (hashHonest enc p) a

noncomputable def romWin (p : Profile) (a : Adversary P (romReg Address)) : ℝ≥0∞ :=
  romAt address p a

noncomputable def romChoiceWin (p : Profile) (a : Adversary P (choiceReg Address)) : ℝ≥0∞ :=
  romChoiceAt address p a

theorem romChoiceAt_eq (enc : Bytes → D) (p : Profile) (a : Adversary P (choiceReg D)) :
    romChoiceAt enc p a = avg fun H ↦ avg fun Xp ↦ avg fun s ↦
      win (act P (Choice.choiceAct (Choice.romSplit D) (romAct H Xp)))
        (honest p s (romHashes enc H Xp)) a := by
  rw [romChoiceAt, sampledWin, sampledWin_uniform, avg_prod]
  exact avg_congr fun H ↦ avg_prod (fun t ↦ winOf (choiceHashes (D := D) P (H,t))
    (hashHonest enc p (H,t)) a)

end leanSphincs.QuantumGame.Parallel
