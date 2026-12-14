module

public import Proof.Qrom.Parallel.Instances
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.One

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum _root_.Quantum.Qrom Spec QuantumBridge
open scoped ENNReal

variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D) (p : Profile)

theorem romAt_one (a : Adversary 1 (romReg D)) :
    romAt enc p a = QuantumGame.romAt enc p (toScalar a) :=
  (sampledWin_toScalar (uniform (HashWorld D)) (fun w ↦ romAct w.1 w.2.1)
    (hashHonest enc p) a).symm.trans (sampledWin_qrom enc p _)

theorem romChoiceAt_one (a : Adversary 1 (choiceReg D)) :
    romChoiceAt enc p a = Choice.romChoiceAt enc p (toScalar a) := by
  simp only [romChoiceAt_eq, Choice.romChoiceAt, hashScheme_eq]
  exact avg_congr fun _ ↦ avg_congr fun _ ↦ avg_congr fun _ ↦ (win_toScalar _ _ a).symm

theorem direct_secure {P s : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : Secure P (choiceReg D) (uniform (HashWorld D)) (choiceHashes P) (hashHonest enc p) s bound) :
    Secure P (romReg D) (uniform (HashWorld D)) (hashes P) (hashHonest enc p) s bound :=
  secure_of_choice (A := fun w : HashWorld D ↦ romAct w.1 w.2.1) (Choice.romSplit D) h

end leanSphincs.QuantumGame.Parallel
