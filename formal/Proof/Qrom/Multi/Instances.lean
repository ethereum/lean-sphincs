module

public import Model.Quantum.MultiSecurity
public import Proof.Quantum.Games.Encoding
public import Proof.Qrom.Parallel.Instances

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Spec
open scoped ENNReal

variable {I Ω : Type} {n P : ℕ} {R : I → QReg}

theorem sampledWin_uniform [Fintype Ω] [Nonempty Ω]
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest n)
    (a : Adversary n P R) :
    sampledWin (uniform Ω) O h a = avg fun w ↦ winOf (O w) (h w) a := by
  rw [sampledWin, tsum_fintype, avg, Finset.mul_sum]
  rfl

variable {D : Type} [Fintype D] [DecidableEq D]

noncomputable def romAt (enc : Bytes → D) (p : Profile) (a : Adversary n P (romReg D)) : ℝ≥0∞ :=
  sampledWin (uniform (HashWorld n D)) (hashes P) (hashHonest enc p) a

noncomputable def romChoiceAt (enc : Bytes → D) (p : Profile)
    (a : Adversary n P (Parallel.choiceReg D)) : ℝ≥0∞ :=
  sampledWin (uniform (HashWorld n D)) (choiceHashes P) (hashHonest enc p) a

noncomputable def romWin (p : Profile) (a : Adversary n P (romReg Address)) : ℝ≥0∞ :=
  romAt address p a

noncomputable def romChoiceWin (p : Profile) (a : Adversary n P (Parallel.choiceReg Address)) :
    ℝ≥0∞ := romChoiceAt address p a

noncomputable def romWinWithin (p : Profile) (q B s : ℕ) (a : Adversary n P (romReg Address)) :
    ℝ≥0∞ := romAtWithin address p q B s a

noncomputable def romChoiceWinWithin (p : Profile) (q B s : ℕ)
    (a : Adversary n P (Parallel.choiceReg Address)) : ℝ≥0∞ :=
  romChoiceAtWithin address p q B s a

theorem romChoiceAt_eq (enc : Bytes → D) (p : Profile) (a : Adversary n P (Parallel.choiceReg D)) :
    romChoiceAt enc p a = avg fun H ↦ avg fun Xp ↦ avg fun s : Fin n → Seed ↦
      winOf (Parallel.oracle P (Choice.choiceAct (Choice.romSplit D) (romAct H Xp)))
        (fun u ↦ honest p (s u) (romHashes enc H Xp)) a := by
  rw [romChoiceAt, sampledWin_uniform, avg_prod, avg_prod]
  refine avg_congr fun H ↦ avg_congr fun Xp ↦ avg_congr fun s ↦ ?_
  exact congrArg (fun h ↦ winOf (choiceHashes P ((H, Xp), s)) h a)
    (funext fun u ↦ hashScheme_eq enc p (s u) H Xp)

end leanSphincs.QuantumGame.Multi
