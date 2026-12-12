module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs04

@[expose] public section

/-!
# The standard interval checks, block 5 of 19: intervals 25..29

Endpoints 25..30 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 25..30 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock05 : List ℕ := [20490051856, 20517133050, 20543367956, 20566323498, 20589279040, 20609365139]

/-- The standard intervals 25..29 pass `intervalOk`. -/
theorem stdIvsBlock05_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock05 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
