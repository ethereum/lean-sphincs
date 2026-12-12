module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs06

@[expose] public section

/-!
# The automated interval checks, block 7 of 14: intervals 14..15

Endpoints 14..16 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 14..16 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock07 : List ℕ := [20447907840, 20517903360, 20585711520]

/-- The automated intervals 14..15 pass `intervalOk`. -/
theorem autoIvsBlock07_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock07 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
