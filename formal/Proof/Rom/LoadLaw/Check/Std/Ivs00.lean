module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints

@[expose] public section

/-!
# The standard interval checks, block 0 of 19: intervals 0..4

Endpoints 0..5 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`.
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 0..5 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock00 : List ℕ := [0, 2147483648, 6442450944, 10737418240, 13958643712, 15569256448]

/-- The standard intervals 0..4 pass `intervalOk`. -/
theorem stdIvsBlock00_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock00 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
