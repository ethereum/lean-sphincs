module

public import Model.Quantum.MultiSufCma
public import Model.Quantum.Security

/-!
# Multi-user parallel security with independent random functions

One pair of XOR oracles serves every user, the adversary and the final verifier. Only the seeds
are sampled separately for each key. `HashScheme` uses the same two tables throughout the run.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.Qrom Spec
open scoped ENNReal

abbrev Tables (D : Type) := (D → DigestResponse) × (D → ExpansionResponse)
abbrev HashWorld (n : ℕ) (D : Type) := World n (Tables D)

variable {n P : ℕ}

def hashHonest {D : Type} (enc : Bytes → D) (p : Profile) (w : HashWorld n D) : Honest n :=
  fun u ↦ QuantumGame.hashHonest enc p (w.1.1, w.1.2, w.2 u)

section
variable {D : Type} [Fintype D] [DecidableEq D]

noncomputable def hashes (P : ℕ) (w : HashWorld n D) :=
  Parallel.oracle P (romAct w.1.1 w.1.2)

noncomputable def choiceHashes (P : ℕ) (w : HashWorld n D) :=
  Parallel.oracle P (Choice.choiceAct (Choice.romSplit D) (romAct w.1.1 w.1.2))

noncomputable def romAtWithin (enc : Bytes → D) (p : Profile) (q B s : ℕ)
    (a : Adversary n P (romReg D)) : ℝ≥0∞ :=
  sampledWinWithin (uniform (HashWorld n D)) (hashes P) (hashHonest enc p) q B s a

noncomputable def romChoiceAtWithin (enc : Bytes → D) (p : Profile) (q B s : ℕ)
    (a : Adversary n P (Parallel.choiceReg D)) : ℝ≥0∞ :=
  sampledWinWithin (uniform (HashWorld n D)) (choiceHashes P) (hashHonest enc p) q B s a

end

/-- The same bound holds for classical port vectors and for coherent selection in each slot.
Only the inputs reachable by the honest algorithms must have distinct encodings. -/
def QromSecure (p : Profile) (n P q B limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D),
    Set.InjOn enc {m | m.length ≤ 842} →
      (∀ a : Adversary n P (romReg D), romAtWithin enc p q B limit a ≤ bound) ∧
      (∀ a : Adversary n P (Parallel.choiceReg D), romChoiceAtWithin enc p q B limit a ≤ bound)

end leanSphincs.QuantumGame.Multi
