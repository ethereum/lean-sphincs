module

public import Proof.LazyRun.Graph
public import Proof.Reduction.EagerOracle
public import Proof.LazyRun.Cost

@[expose] public section

/-! The size of the digest space, `space = 2^digestBits`, its real form `spaceReal`, and the share
`probeFactor p = 1 - 1 / (2^digestBits - p)` that one hazard of size `1 / (2^digestBits - p)` keeps. -/

open ENNReal

namespace leanSphincs.Security.HiddenDebt

variable [Params]

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

noncomputable def space : ℝ≥0∞ := (2 : ℝ≥0∞) ^ digestBits

theorem card_digest : Fintype.card Digest = 2 ^ digestBits := by
  simp [Digest, digestBits]

noncomputable def spaceReal : ℝ := (2 : ℝ) ^ digestBits

theorem spaceReal_pos : 0 < spaceReal := by unfold spaceReal; positivity

theorem space_eq_ofReal : space = ENNReal.ofReal spaceReal := by
  rw [space, spaceReal, ENNReal.ofReal_pow (by norm_num)]
  simp

/-- The share kept by one hazard of size `1 / (N - p)`. -/
noncomputable def probeFactor (probes : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - 1 / (spaceReal - probes))

end leanSphincs.Security.HiddenDebt
