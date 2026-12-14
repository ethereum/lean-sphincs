module

public import Model.Quantum.Multi.SufCma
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

abbrev Tables (D : Type) := (D → DigestResponse) × (D → ExpansionResponse)
abbrev HashWorld (n : ℕ) (D : Type) := World n (Tables D)

def hashHonest {D : Type} (enc : Bytes → D) (p : Profile) (w : HashWorld n D) : Honest n :=
  fun u ↦ QuantumGame.hashHonest enc p (w.1.1, w.1.2, w.2 u)

variable {D : Type} [Fintype D] [DecidableEq D]

noncomputable def hashes (P : ℕ) (w : HashWorld n D) :=
  Parallel.oracle P (romAct w.1.1 w.1.2)

noncomputable def choiceHashes (P : ℕ) (w : HashWorld n D) :=
  Parallel.oracle P (Choice.choiceAct (Choice.romSplit D) (romAct w.1.1 w.1.2))

noncomputable def romAt (enc : Bytes → D) (p : Profile) (a : Adversary n P (romReg D)) : ℝ≥0∞ :=
  sampledWin (uniform (HashWorld n D)) (hashes P) (hashHonest enc p) a

noncomputable def romChoiceAt (enc : Bytes → D) (p : Profile)
    (a : Adversary n P (Parallel.choiceReg D)) : ℝ≥0∞ :=
  sampledWin (uniform (HashWorld n D)) (choiceHashes P) (hashHonest enc p) a

noncomputable def romWin (p : Profile) (a : Adversary n P (romReg Address)) : ℝ≥0∞ :=
  romAt address p a

noncomputable def romChoiceWin (p : Profile) (a : Adversary n P (Parallel.choiceReg Address)) :
    ℝ≥0∞ := romChoiceAt address p a

theorem romChoiceAt_eq (enc : Bytes → D) (p : Profile) (a : Adversary n P (Parallel.choiceReg D)) :
    romChoiceAt enc p a = avg fun H ↦ avg fun Xp ↦ avg fun s : Fin n → Seed ↦
      winOf (Parallel.oracle P (Choice.choiceAct (Choice.romSplit D) (romAct H Xp)))
        (fun u ↦ honest p (s u) (romHashes enc H Xp)) a := by
  rw [romChoiceAt, sampledWin_uniform, avg_prod, avg_prod]
  rfl

end leanSphincs.QuantumGame.Multi
