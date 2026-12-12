module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs12

@[expose] public section

/-!
# The standard interval checks, block 13 of 19: intervals 65..69

Endpoints 65..70 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 65..70 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock13 : List ℕ := [21095627349, 21108465515, 21121303681, 21134141847, 21146980013, 21159818179]

/-- The standard intervals 65..69 pass `intervalOk`. -/
theorem stdIvsBlock13_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock13 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
