module

public import Proof.Qrom.Parallel.Decouple
public import Proof.Qrom.Parallel.HideX
public import Proof.Qrom.Parallel.Transport
public import Proof.Qrom.Parallel.Ledger
public import Proof.Qrom.Assembly.Verified
public import Proof.Quantum.Parallel.Serial

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrom

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Spec QuantumGame.Qrom
open scoped ENNReal

variable {P q : ℕ} (p : Profile)

/-- Only the analysis of the fixed public H table uses scalar expansion. The depth
in the two hidden-key comparisons below is the original depth, not the work. -/
theorem private_serial (b : Adversary P OnlyH) :
    privateWin p b = QuantumGame.Qrom.privateWin p (serial P b) := by
  exact avg_congr fun _ ↦ avg_congr fun _ ↦ avg_congr fun _ ↦ avg_congr fun _ ↦
    (win_serial _ _ b).symm

theorem private_ranked (b : Adversary P OnlyH) :
    privateWin p b ≤ Graph.rankedWin p (serial P (Surrogates.forget p b)) + truncation p := by
  rw [private_serial, truncation, ← add_assoc]
  exact Graph.private_le_rankedWin p (serial P b)

variable {D : Type} [Fintype D] [DecidableEq D]

theorem public_bound (enc : Bytes → D) (hinj : Set.InjOn enc {m | m.length ≤ 842})
    (inner : ∀ b : Adversary P OnlyH, Bounded b q p.limit → privateWin p b ≤ privateBound p P q)
    {a : Adversary P (choiceReg D)} (ha : Bounded a q p.limit) :
    romChoiceAt enc p a ≤ curve p P q := by
  apply win_le_curve
  · rw [romChoiceAt_eq]
    exact avg_le fun _ ↦ avg_le fun _ ↦ avg_le fun _ ↦ Compare.win_le_one _ _ _
  exact Curves.root_le_of_le_sq (choiceDecouple p enc hinj ha fun r _ hE X xE ↦
    detached_le p inner r hE (Sum.elim X xE ∘ r) ha)

end leanSphincs.QuantumGame.Parallel.Qrom
