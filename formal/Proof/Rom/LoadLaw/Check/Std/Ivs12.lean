module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs11

@[expose] public section

/-!
# The standard interval checks, block 12 of 19: intervals 60..64

Endpoints 60..65 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 60..65 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock12 : List ℕ := [21031436519, 21044274685, 21057112851, 21069951017, 21082789183, 21095627349]

/-- The standard intervals 60..64 pass `intervalOk`. -/
theorem stdIvsBlock12_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock12 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
