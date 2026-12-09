module

public import Proof.Signing.Spec
public import Proof.Spec.Costs

@[expose] public section

/-!
# leanSphincs: the costs of the honest parties

Key generation and verification make a fixed number of calls of `π` (`fixedCosts…`). Signing is
bounded against an adversary that chooses the seed and the message after its own calls of `π`, except
with a probability that grows with those calls (`signingCost…`).
-/

namespace leanSphincs

open Model
open scoped ENNReal

/-- The standard profile: key generation makes at most 565,258 calls of `π` and a verification at
most 829. -/
theorem fixedCostsStandardUsers : CostsAtMost (Spec.scheme .standard) 565_258 829 :=
  sorry

/-- The automated profile: key generation makes at most 144,703,488 calls of `π` and a verification
at most 829. -/
theorem fixedCostsAutomatedUsers : CostsAtMost (Spec.scheme .automated) 144_703_488 829 :=
  sorry

/-- The standard profile: whatever seed and message an adversary chooses after `q` calls of `π`, the
signer returns a signature within 267,017 calls of `π`, except with probability `(q + 1)² · 2^-144`. -/
theorem signingCostStandardUsers :
    SignsWithin (Spec.scheme .standard) 267_017 fun q ↦ ((q : ℝ≥0∞) + 1) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 144 :=
  sorry

/-- The automated profile: whatever seed and message an adversary chooses after `q` calls of `π`, the
signer returns a signature within 266,742 calls of `π`, except with probability `(q + 1)² · 2^-144`. -/
theorem signingCostAutomatedUsers :
    SignsWithin (Spec.scheme .automated) 266_742 fun q ↦ ((q : ℝ≥0∞) + 1) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 144 :=
  sorry

end leanSphincs
