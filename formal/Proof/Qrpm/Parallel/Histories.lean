module

public import Proof.Qrpm.Cost
public import Proof.Quantum.Parallel.Compare

@[expose] public section

/-!
# The history comparison for one batched layer

The reference histories of the scalar proof (`Qrpm.Histories`) are reused unchanged: they only
concern the honest algorithms, which never make a direct call. A direct layer of width `P` is a
single basis tuple of the register `reg P Ports`. The action of the batch differs only if one of
its lanes does (`avg_changed_act`), with no assumption on repeated inputs, related forward/inverse
inputs or opposite directions in the same layer. Hence the lane density `δ` becomes `P * δ` for
the layer, and the comparison is applied once per layer, while each step of the deterministic
honest histories is still charged at the lane density `δ`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Model Spec Private Compare QuantumGame.Qrpm
open scoped ENNReal

/-- Cost in square-root probability for `q` layers of width `P` and `s` signing requests. Only
the layer term sees the width. -/
noncomputable def cost (P q s : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  (920 * δ) ^ (2⁻¹ : ℝ) + 2 * q * (P * δ) ^ (2⁻¹ : ℝ) +
    (s * (2^35 * δ)) ^ (2⁻¹ : ℝ) + (2^30 * δ) ^ (2⁻¹ : ℝ)

variable {Θ : Type} [Fintype Θ] [Nonempty Θ] {P : ℕ}

omit [Nonempty Θ] in
/-- A lane density `δ` of the basis answers bounds the density of every basis tuple of a layer
by `P * δ`. -/
theorem support_layer (π : Permutation) (τ : Θ → Permutation) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ) :
    ∀ i x, avg (fun θ ↦ flag (act P (rpmAction π) i x ≠ act P (rpmAction (τ θ)) i x)) ≤
      P * δ :=
  avg_changed_act (rpmAction π) (fun θ ↦ rpmAction (τ θ)) (support_action π τ hc)

end leanSphincs.QuantumGame.Parallel.Qrpm
