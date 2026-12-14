module

public import Model.Quantum.Parallel.Instances

/-!
# One-user quantum security

The parallel experiments bound the probability of a fresh, verifying forgery on a run with at
most `q` layers of `P` oracle calls and at most `limit` signing requests. Both counts are tested
on that run, not imposed on the adversary. The measured experiment counts individual calls.
-/

@[expose] public section

namespace leanSphincs.QuantumGame

open Spec
open scoped ENNReal

/-- `HashScheme` with two independent random functions queried by XOR. The bound holds both for
classically selected ports and for coherent port choice in each slot. Any finite input register
is allowed if the encoding distinguishes all inputs used by the honest algorithms. -/
def QromSecure (p : Profile) (P q limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D),
    Set.InjOn enc {m | m.length ≤ 688} →
      (∀ a : Parallel.Adversary P (romReg D), Parallel.romAtWithin enc p q limit a ≤ bound) ∧
      (∀ a : Parallel.Adversary P (Parallel.choiceReg D),
        Parallel.romChoiceAtWithin enc p q limit a ≤ bound)

/-- `Spec.scheme p` with one uniform permutation of the Keccak state. Each layer selects a
classical vector of directions; the inputs and answers can be entangled across slots. -/
def QrpmDirectSecure (p : Profile) (P q limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ a : Parallel.Adversary P Parallel.Rpm, Parallel.rpmWinWithin p q limit a ≤ bound

/-- `Spec.scheme p` with one uniform permutation of the Keccak state. Each slot can coherently
select the permutation or its inverse. The width counts slots, not simulated calls. -/
def QrpmCoherentSecure (p : Profile) (P q limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ a : Parallel.Adversary P Parallel.CoherentPermutationPorts,
    Parallel.rpmChoiceWinWithin p q limit a ≤ bound

/-- `Spec.scheme p` with one uniform permutation of the Keccak state. Each forward or inverse
call measures its input in the computational basis. The adversary retains its quantum workspace. -/
def MeasuredRpmSecure (p : Profile) (limit : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  QuantumGame.Secure (uniform PermWorld) classicalPermutation (permHonest p) limit bound

end leanSphincs.QuantumGame
