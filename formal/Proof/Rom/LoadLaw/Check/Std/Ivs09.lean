module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs08

@[expose] public section

/-!
# The standard interval checks, block 9 of 19: intervals 45..49

Endpoints 45..50 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 45..50 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock09 : List ℕ := [20838864029, 20851702195, 20864540361, 20877378527, 20890216693, 20903054859]

/-- The standard intervals 45..49 pass `intervalOk`. -/
theorem stdIvsBlock09_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock09 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
