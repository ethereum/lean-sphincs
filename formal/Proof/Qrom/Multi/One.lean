module

public import Proof.Qrom.Multi.Instances
public import Proof.Quantum.Multi.OneLaw

@[expose] public section

/-!
# One user of the shared-table games is the single-key table game

The one-user world `((H, X), S)` with `S : Fin 1 → Seed` is the scalar world `(H, X, S 0)`
(`OneUser.hashWorld`), and the uniform laws correspond along that bijection. The direct runtime
and the honest algorithms of a world are the scalar ones, so the averaged one-user winning
masses are the single-key masses of the translated adversaries, for the direct and the coherent
choice games (`multiRomAt_one`, `multiRomChoiceAt_one`), in both directions.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Spec

variable {D : Type} [Fintype D] [DecidableEq D] {P : ℕ}

/-- The scalar table world as the one-user table world. -/
def OneUser.hashWorld (D : Type) : QuantumGame.HashWorld D ≃ HashWorld 1 D where
  toFun w := ((w.1, w.2.1), fun _ ↦ w.2.2)
  invFun w := (w.1.1, w.1.2, w.2 0)
  left_inv _ := rfl
  right_inv w := Prod.ext rfl (funext fun u ↦ congrArg w.2 (Subsingleton.elim 0 u))

theorem OneUser.hashHonest_hashWorld (enc : Bytes → D) (p : Profile)
    (w : QuantumGame.HashWorld D) :
    hashHonest enc p (OneUser.hashWorld D w) = fun _ ↦ QuantumGame.hashHonest enc p w :=
  funext fun _ ↦ rfl

theorem multiRomAt_one (enc : Bytes → D) (p : Profile) {P : ℕ}
    (a : Adversary 1 P (romReg D)) :
    romAt enc p a = Parallel.romAt enc p (toParallel a) := by
  rw [romAt, sampledWin_uniform, Parallel.romAt, Parallel.sampledWin,
    QuantumGame.sampledWin_uniform]
  refine (avg_equiv (OneUser.hashWorld D) _).symm.trans (avg_congr fun w ↦ ?_)
  rw [OneUser.hashHonest_hashWorld]
  exact (winOf_toParallel _ _ a).symm

theorem multiRomChoiceAt_one (enc : Bytes → D) (p : Profile) {P : ℕ}
    (a : Adversary 1 P (Parallel.choiceReg D)) :
    romChoiceAt enc p a = Parallel.romChoiceAt enc p (toParallel a) := by
  rw [romChoiceAt, sampledWin_uniform, Parallel.romChoiceAt, Parallel.sampledWin,
    QuantumGame.sampledWin_uniform]
  refine (avg_equiv (OneUser.hashWorld D) _).symm.trans (avg_congr fun w ↦ ?_)
  rw [OneUser.hashHonest_hashWorld]
  exact (winOf_toParallel _ _ a).symm

theorem romAt_ofParallel (enc : Bytes → D) (p : Profile) (a : Parallel.Adversary P (romReg D)) :
    romAt enc p (ofParallel a) = Parallel.romAt enc p a := by
  rw [romAt, sampledWin_uniform, Parallel.romAt, Parallel.sampledWin,
    QuantumGame.sampledWin_uniform]
  exact (avg_equiv (OneUser.hashWorld D) _).symm.trans
    (avg_congr fun w ↦ winOf_ofParallel _ _ a)

theorem romChoiceAt_ofParallel (enc : Bytes → D) (p : Profile)
    (a : Parallel.Adversary P (Parallel.choiceReg D)) :
    romChoiceAt enc p (ofParallel a) = Parallel.romChoiceAt enc p a := by
  rw [romChoiceAt, sampledWin_uniform, Parallel.romChoiceAt, Parallel.sampledWin,
    QuantumGame.sampledWin_uniform]
  exact (avg_equiv (OneUser.hashWorld D) _).symm.trans
    (avg_congr fun w ↦ winOf_ofParallel _ _ a)

end leanSphincs.QuantumGame.Multi
