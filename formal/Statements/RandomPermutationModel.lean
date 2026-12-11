module

public import Proof.Spec.Eager
public import Proof.VcvModel.Bridge

@[expose] public section

/-!
# leanSPHINCS: the random permutation model

`Model/RandomPermutationModel.lean` runs computations against a lazily sampled ideal permutation
(`runWithRandomPermutation`): starting with no edges, each fresh forward query `π x` draws uniformly
outside the current range, and each fresh inverse query `π⁻¹ y` draws uniformly outside the current
domain.

The theorems below show that this lazy formulation is equivalent to the standard eager formulation of
the ideal permutation model: draw one uniformly random bijection `σ : Equiv.Perm KeccakState` at the
start (`uniformPermutation`), and answer every forward query `π x` with `σ x` and every inverse query
`π⁻¹ y` with `σ.symm y` (`permutationImpl σ`). The proof lives in `Proof/Spec/Eager.lean`, bridged
to the standalone `Model/` via `Proof/VcvModel/Bridge.lean`.
-/

namespace leanSphincs

open Model

/-- Running any computation against the lazily sampled random permutation (`runWithRandomPermutation`)
gives the same output distribution (`=ᵈ`) as drawing a uniformly random permutation `σ` of
`KeccakState` at the start (`uniformPermutation`) and answering `π` with `σ` and `π⁻¹` with `σ.symm`
(`permutationImpl σ`). -/
theorem randomPermutationModelEquiv {α : Type}
    (game : Model.OracleComp RandomPermutationOracles α) :
    EvalDistEq (runWithRandomPermutation game)
      (uniformPermutation >>= fun σ ↦ simulateQ (permutationImpl σ) game) :=
  VcvModel.Bridge.randomPermutationModelEquiv VcvModel.runWithRandomPermutation_evalDistEq game

/-- Equivalently, every event has the same probability when a computation is run against the lazily
sampled random permutation as when a uniformly random permutation is drawn at the start. -/
theorem randomPermutationModelEquiv_prEvent {α : Type}
    (game : Model.OracleComp RandomPermutationOracles α) (p : α → Prop) :
    prEvent (runWithRandomPermutation game) p =
      prEvent (uniformPermutation >>= fun σ ↦ simulateQ (permutationImpl σ) game) p :=
  VcvModel.Bridge.randomPermutationModelEquiv_prEvent VcvModel.runWithRandomPermutation_evalDistEq
    game p

end leanSphincs
