module

public import Proof.Qrom.Multi.Instances
public import Proof.Quantum.Multi.OneLaw
public import Proof.Quantum.Multi.Within

@[expose] public section

/-!
# One user of the shared-table games is the single-key table game

The one-user world `((H, X), S)` with `S : Fin 1 → Seed` is the scalar world `(H, X, S 0)`
(`OneUser.hashWorld`), and the uniform laws correspond along that bijection. The direct runtime
and the honest algorithms of a world are the scalar ones, so the averaged one-user winning
masses are the single-key masses of the translated adversaries, for the direct and the coherent
choice games (`multiRomAt_one`, `multiRomChoiceAt_one`), in both directions.

The same holds within the budgets: the one-user mass within `q` rounds, `B` signing requests and
`s` per user is the single-key mass within `q` rounds and `min B s` signing requests
(`multiRomAtWithin_one`, `multiRomChoiceAtWithin_one`, `romAtWithin_ofParallel`,
`romChoiceAtWithin_ofParallel`). For every number of users the in-budget mass is the raw mass of
the stopped adversary (`romAtWithin_eq_stop`, `romChoiceAtWithin_eq_stop`).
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

theorem sampledWinWithin_uniform {I Ω : Type} [Fintype Ω] [Nonempty Ω] {n : ℕ} {R : I → QReg}
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest n) (q B s : ℕ)
    (a : Adversary n P R) :
    sampledWinWithin (uniform Ω) O h q B s a = avg fun w ↦ winWithin (O w) (h w) q B s a := by
  rw [sampledWinWithin, tsum_fintype, avg, Finset.mul_sum]
  rfl

theorem OneUser.sampledWinWithin_uniform {I Ω : Type} [Fintype Ω] [Nonempty Ω] {R : I → QReg}
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → QuantumGame.Honest)
    (q s : ℕ) (a : Parallel.Adversary P R) :
    Parallel.sampledWinWithin (uniform Ω) O h q s a =
      avg fun w ↦ QuantumGame.winWithin (O w) (h w) q s a := by
  rw [Parallel.sampledWinWithin, QuantumGame.sampledWinWithin, tsum_fintype, avg,
    Finset.mul_sum]
  rfl

/-- **The in-budget mass is the raw mass of the stopped adversary**, for every number of users. -/
theorem romAtWithin_eq_stop {n : ℕ} (enc : Bytes → D) (p : Profile) (q B s : ℕ)
    (a : Adversary n P (romReg D)) :
    romAtWithin enc p q B s a = romAt enc p (stop q B s a) := by
  rw [romAtWithin, sampledWinWithin_eq_stop, romAt]

theorem romChoiceAtWithin_eq_stop {n : ℕ} (enc : Bytes → D) (p : Profile) (q B s : ℕ)
    (a : Adversary n P (Parallel.choiceReg D)) :
    romChoiceAtWithin enc p q B s a = romChoiceAt enc p (stop q B s a) := by
  rw [romChoiceAtWithin, sampledWinWithin_eq_stop, romChoiceAt]

/-- **One user within the budgets is the single-key table game with cap `min B s`.** -/
theorem multiRomAtWithin_one (enc : Bytes → D) (p : Profile) (q B s : ℕ)
    (a : Adversary 1 P (romReg D)) :
    romAtWithin enc p q B s a = Parallel.romAtWithin enc p q (min B s) (toParallel a) := by
  rw [romAtWithin, sampledWinWithin_uniform, Parallel.romAtWithin,
    OneUser.sampledWinWithin_uniform]
  refine (avg_equiv (OneUser.hashWorld D) _).symm.trans (avg_congr fun w ↦ ?_)
  rw [OneUser.hashHonest_hashWorld]
  exact (winWithin_toParallel _ _ q B s a).symm

theorem multiRomChoiceAtWithin_one (enc : Bytes → D) (p : Profile) (q B s : ℕ)
    (a : Adversary 1 P (Parallel.choiceReg D)) :
    romChoiceAtWithin enc p q B s a =
      Parallel.romChoiceAtWithin enc p q (min B s) (toParallel a) := by
  rw [romChoiceAtWithin, sampledWinWithin_uniform, Parallel.romChoiceAtWithin,
    OneUser.sampledWinWithin_uniform]
  refine (avg_equiv (OneUser.hashWorld D) _).symm.trans (avg_congr fun w ↦ ?_)
  rw [OneUser.hashHonest_hashWorld]
  exact (winWithin_toParallel _ _ q B s a).symm

theorem romAtWithin_ofParallel (enc : Bytes → D) (p : Profile) (q B s : ℕ)
    (a : Parallel.Adversary P (romReg D)) :
    romAtWithin enc p q B s (ofParallel a) = Parallel.romAtWithin enc p q (min B s) a := by
  rw [romAtWithin, sampledWinWithin_uniform, Parallel.romAtWithin,
    OneUser.sampledWinWithin_uniform]
  exact (avg_equiv (OneUser.hashWorld D) _).symm.trans
    (avg_congr fun w ↦ winWithin_ofParallel _ _ q B s a)

theorem romChoiceAtWithin_ofParallel (enc : Bytes → D) (p : Profile) (q B s : ℕ)
    (a : Parallel.Adversary P (Parallel.choiceReg D)) :
    romChoiceAtWithin enc p q B s (ofParallel a) =
      Parallel.romChoiceAtWithin enc p q (min B s) a := by
  rw [romChoiceAtWithin, sampledWinWithin_uniform, Parallel.romChoiceAtWithin,
    OneUser.sampledWinWithin_uniform]
  exact (avg_equiv (OneUser.hashWorld D) _).symm.trans
    (avg_congr fun w ↦ winWithin_ofParallel _ _ q B s a)

end leanSphincs.QuantumGame.Multi
