module

public import Proof.Qrom.Multi.Route
public import Proof.Qrom.Parallel.HideX
public import Proof.Quantum.Multi.Serial
public import Proof.Quantum.Multi.Direct
public import Proof.Quantum.Multi.Budgets

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Spec Private QuantumGame.Qrom
open scoped ENNReal

variable {n P q B s : ℕ}

/-- Fix the public fields but not the secret expansion material, public hash or private bases. -/
noncomputable def privateAt (p : Profile) (A : Fin n → Word) (b : Adversary n P OnlyH) : ℝ≥0∞ :=
  avg fun T : Fin n → Table ↦ avg fun H : Digests ↦ avg fun R : Fin n → Bases ↦
    winOf (Parallel.oracle P (hAct H))
      (fun u ↦ detached p (publicH H) (A u) (T u) (R u)) b

theorem privateAt_serial (p : Profile) (A : Fin n → Word) (b : Adversary n P OnlyH) :
    privateAt p A b = avg fun T : Fin n → Table ↦ avg fun H : Digests ↦
      avg fun R : Fin n → Bases ↦ winOf (unitaryOracle (hAct H))
        (fun u ↦ detached p (publicH H) (A u) (T u) (R u)) (serial P b) := by
  simp only [privateAt, winOf_serial_unitary]

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

noncomputable def detachedAt (p : Profile) (A : Fin n → Word) (r : D ↪ Address ⊕ E)
    (hE : E → DigestResponse) (X : Expansions) (xE : E → ExpansionResponse)
    (a : Adversary n P (Parallel.choiceReg D)) : ℝ≥0∞ :=
  avg fun T : Fin n → Table ↦ avg fun H : Digests ↦ avg fun R : Fin n → Bases ↦
    winOf (unitaryOracle (Parallel.Qrom.routed P r H hE X xE))
      (fun u ↦ detached p (publicH H) (A u) (T u) (R u)) a

theorem detached_eq (p : Profile) (A : Fin n → Word) (r : D ↪ Address ⊕ E)
    (hE : E → DigestResponse) (X : Expansions) (xE : E → ExpansionResponse)
    (a : Adversary n P (Parallel.choiceReg D)) :
    detachedAt p A r hE X xE a =
      privateAt p A (compile (Parallel.Qrom.hideX P r hE (Sum.elim X xE ∘ r)) a) := by
  unfold detachedAt privateAt
  refine avg_congr fun T ↦ avg_congr fun H ↦ avg_congr fun R ↦ ?_
  rw [winOf_compile, Parallel.oracle, Parallel.Qrom.oracle_hideX]
  rfl

theorem detached_le (p : Profile) (A : Fin n → Word) {ε : ℝ≥0∞}
    (inner : ∀ b : Adversary n P OnlyH, Bounded b q (min B (n*s)) s → privateAt p A b ≤ ε)
    (r : D ↪ Address ⊕ E) (hE : E → DigestResponse) (X : Expansions) (xE : E → ExpansionResponse)
    {a : Adversary n P (Parallel.choiceReg D)} (ha : Bounded a q B s) :
    detachedAt p A r hE X xE a ≤ ε := by
  rw [detached_eq]
  apply inner
  simpa only [one_mul] using bounded_compile (Parallel.Qrom.hideX P r hE (Sum.elim X xE ∘ r))
    ha.tighten

theorem secure_of_choiceHashes (enc : Bytes → D) (p : Profile) {f : ℕ → ℝ≥0∞}
    (h : Secure n P (Parallel.choiceReg D) (uniform (HashWorld n D)) (choiceHashes P)
      (hashHonest enc p) B s f) :
    Secure n P (romReg D) (uniform (HashWorld n D)) (hashes P) (hashHonest enc p) B s f :=
  secure_of_choice (A := fun w : HashWorld n D ↦ romAct w.1.1 w.1.2) (Choice.romSplit D) h

end leanSphincs.QuantumGame.Multi
