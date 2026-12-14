module

public import Proof.Qrom.NoDirect.Dominance
public import Proof.Qrom.NoDirect.Transfer
public import Proof.Qrom.NoDirect.Cost
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Wide

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.NoDirect

open Spec QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

variable (p : Profile)

theorem romWin_zero {a : Adversary (romReg Address)} (ha : Bounded a 0 p.limit) :
    romWin p a ≤ 902 / 2 ^ 159 := by
  obtain ⟨t, hf, h⟩ := derandomize p ha
  rw [sampledWin_qrom] at h
  exact h.trans ((transfer p t hf).trans (cost p t hf))

variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
  (hinj : Set.InjOn enc {m | m.length ≤ 842})
include hinj

theorem romAt_zero {a : Adversary (romReg D)} (ha : Bounded a 0 p.limit) :
    romAt enc p a ≤ 902 / 2 ^ 159 :=
  romAt_le enc hinj (fun _ h ↦ romWin_zero p h) ha

theorem romChoiceAt_zero {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg D)}
    (ha : Bounded a 0 p.limit) : Choice.romChoiceAt enc p a ≤ 902 / 2 ^ 159 := by
  rw [Choice.romChoiceAt_eq enc (enc [])]
  exact romAt_zero p enc hinj (Choice.bounded_compile _ _ ha)

end leanSphincs.QuantumGame.Qrom.NoDirect
