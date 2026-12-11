module

public import Proof.Scheme.Code
public import Proof.Scheme.Search

@[expose] public section

/-! One encoding trial: at least `2 ^ (256 - 15)` of the `2 ^ 256` answers decode. -/

open Finset ENNReal OracleComp OracleSpec

namespace leanSphincs.Completeness

variable [Params]

open TargetSum

theorem probEvent_accept :
    Pr{let u ←
        ($ᵗ HashOutput : ProbComp HashOutput)}[(decodeOutput u).isSome]
      = ((univ.filter fun u : HashOutput => (decodeOutput u).isSome).card : ℝ≥0∞)
          / (Fintype.card HashOutput : ℝ≥0∞) := by
  rw [SampleableType.prEvent_uniformSample]

end leanSphincs.Completeness
