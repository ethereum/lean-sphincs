module

public import Proof.Qrom.Multi.Ranked
public import Proof.Qrom.Multi.Private

@[expose] public section

/-!
# The ranked game of the width-`P` private game

`Multi.privateAt p A b` is the private game of `Ranked.privateWin` with the layer runtime
`Parallel.oracle P (hAct H)` (`privateAt_eq`). At distinct public fields it is at most the
ranked game of the adversary forgetting the announced surrogates, plus `n (W + D₀)`
(`privateAt_le_ranked`); the forgetting adversary has the same charges (`bounded_forgetₙ`).
-/

namespace leanSphincs.QuantumGame.Multi.Ranked

open Spec Private QuantumGame.Qrom _root_.Quantum _root_.Quantum.Qrom
open scoped ENNReal

variable (p : Profile) {n P : ℕ} (A : Fin n → Word) (b : Adversary n P OnlyH)

/-- The layer runtime of the width-`P` private game. -/
noncomputable abbrev layers (P : ℕ) (H : Digests) := Parallel.oracle P (hAct H)

theorem privateAt_eq : privateAt p A b = privateWin p A (layers P) b := rfl

/-- **The width-`P` private game** at distinct public fields is at most the ranked game plus
`n (W + D₀)`. -/
theorem privateAt_le_ranked {A : Fin n → Word} (hA : Function.Injective A) :
    privateAt p A b ≤ rankedWin p hA (layers P) (forgetₙ p b) + staticLoss p n :=
  private_le_ranked p hA (layers P) b

end leanSphincs.QuantumGame.Multi.Ranked

end
