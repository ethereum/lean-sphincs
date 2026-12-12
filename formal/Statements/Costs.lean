module

public import Proof.Signing.Spec
public import Proof.Spec.Costs

@[expose] public section

/-!
# leanSPHINCS: the costs of the honest parties

Key generation and verification make a fixed number of calls of `π` (`fixedCosts…`). Signing is
bounded for a message chosen by an adversary that sees the public key, makes its own calls of `π`
and `π⁻¹` and asks for earlier signatures, except with a probability linear in those calls
(`signingCost…`).
-/

namespace leanSphincs

open Model
open scoped ENNReal

/-- The standard profile: key generation makes at most 628,746 calls of `π` and a verification at
most 918. -/
theorem fixedCostsStandardUsers : CostsAtMost (Spec.scheme .standard) 628_746 918 :=
  Spec.costsAtMost .standard

/-- The automated profile: key generation makes at most 160,956,416 calls of `π` and a verification
at most 918. -/
theorem fixedCostsAutomatedUsers : CostsAtMost (Spec.scheme .automated) 160_956_416 918 :=
  Spec.costsAtMost .automated

/-- The standard profile: for a message an adversary chooses after at most `q` calls of `π` and
`π⁻¹` and at most 89,600 signing requests, the signer returns a signature within 353,936 calls of `π`,
except with probability `(q + 1) · 2^-160`. -/
theorem signingCostStandardUsers :
    SignsWithin (Spec.scheme .standard) (maxSignings := 89_600) (calls := 353_936)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
  Signing.specScheme_signsWithin_standard

/-- The automated profile: for a message an adversary chooses after at most `q` calls of `π` and
`π⁻¹` and at most 6,930,000 signing requests, the signer returns a signature within 362,628 calls of `π`,
except with probability `(q + 1) · 2^-160`. -/
theorem signingCostAutomatedUsers :
    SignsWithin (Spec.scheme .automated) (maxSignings := 6_930_000) (calls := 362_628)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
  Signing.specScheme_signsWithin_automated

end leanSphincs
