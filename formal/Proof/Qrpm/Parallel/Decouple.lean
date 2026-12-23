module

public import Proof.Qrpm.Histories
public import Proof.Qrpm.Material
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Compat.Security
public import Proof.Qrpm.Reprogram
public import Proof.Qrpm.Parallel.Histories
public import Proof.Quantum.Games.Instances

@[expose] public section

/-!
# The P1 loss of both hops against a parallel adversary

The two hops of the scalar proof (SHAKE, then PRF) against a parallel adversary share one
bidirectional permutation across every lane of every layer. Each hop costs `cost P q s δ + √β`, so
the layer term is `2 q √(P δ)`, not `2 P q √δ` (`loss`).
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Model Spec Private Compare QuantumBridge QuantumGame.Qrpm
open scoped ENNReal

variable {P : ℕ}

/-- The P1 loss of both hops. -/
noncomputable def loss (P q s : ℕ) : ℝ≥0∞ :=
  (cost P q s prfHit + prfBad ^ (2⁻¹ : ℝ)) + (cost P q s shakeHit + shakeBad ^ (2⁻¹ : ℝ))

end leanSphincs.QuantumGame.Parallel.Qrpm
