module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs05

@[expose] public section

/-!
# The standard interval checks, block 6 of 19: intervals 30..34

Endpoints 30..35 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 30..35 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock06 : List ℕ := [20609365139, 20629451238, 20648281955, 20665935752, 20683037867, 20699605540]

/-- The standard intervals 30..34 pass `intervalOk`. -/
theorem stdIvsBlock06_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock06 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
