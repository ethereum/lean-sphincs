module

public import Model.Quantum.SufCma

@[expose] public section

namespace leanSphincs.QuantumGame

open Model Spec OracleComp
open scoped ENNReal

/-- Run an honest deterministic algorithm at the sampled permutation. The only coins of
`Spec.scheme` are its separately sampled seed: after `simulateQ` each computation here is
literally `pure`, so the answer function for residual coins is immaterial. -/
def deterministic {α : Type} (σ : Equiv.Perm KeccakState) (x : Perm α) : α :=
  evalWithAnswerFn (fun _ ↦ 0) (simulateQ (permutationImpl σ) x)

noncomputable def schemeAt (p : Profile) (s : Seed) (σ : Equiv.Perm KeccakState) : Honest :=
  let alg := scheme p
  let k := deterministic σ (alg.generateKeys s)
  ⟨k.1, fun m ↦ deterministic σ (alg.sign k.2 m),
    fun f ↦ deterministic σ (alg.verify k.1 f.1 f.2)⟩

variable {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]

/-- Both directions use the same permutation; `e` only changes the register encoding. -/
noncomputable def permutationWin (e : KeccakState ≃ S) (p : Profile)
    (a : Adversary (rpmReg S)) : ℝ≥0∞ :=
  avg fun σ : Equiv.Perm KeccakState ↦ avg fun s : Seed ↦
    win (rpmAct (e.symm.trans (σ.trans e))) (schemeAt p s σ) a

/-- The same experiment, counting only winning runs within both budgets. -/
noncomputable def permutationWinWithin (e : KeccakState ≃ S) (p : Profile) (q s : ℕ)
    (a : Adversary (rpmReg S)) : ℝ≥0∞ :=
  avg fun σ : Equiv.Perm KeccakState ↦ avg fun seed : Seed ↦
    winWithin (unitaryOracle (rpmAct (e.symm.trans (σ.trans e)))) (schemeAt p seed σ) q s a

end leanSphincs.QuantumGame
