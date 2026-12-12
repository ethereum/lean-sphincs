module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs14

@[expose] public section

/-!
# The standard interval checks, block 15 of 19: intervals 75..79

Endpoints 75..80 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 75..80 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock15 : List ℕ := [21275361673, 21301038005, 21326714337, 21352390669, 21378067001, 21403743333]

/-- The standard intervals 75..79 pass `intervalOk`. -/
theorem stdIvsBlock15_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock15 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
