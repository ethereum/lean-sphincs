module

public import Proof.Scheme.LandedDigest
public import Proof.Base.Domination

@[expose] public section

/-! The probability `landing = 2^-(totalHeight - subtreeHeight)` that a uniform digest lands in the kept
subtree. -/

open ENNReal

namespace leanSphincs.Security.ForsPrice

variable [Params]

/-- The probability that a uniform digest lands in the kept subtree. -/
noncomputable def landing : ℝ≥0∞ := ((2 ^ (totalHeight - subtreeHeight) : ℕ) : ℝ≥0∞)⁻¹

theorem landing_le_one : landing ≤ 1 := by
  unfold landing
  exact ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_two_pow)

end leanSphincs.Security.ForsPrice
