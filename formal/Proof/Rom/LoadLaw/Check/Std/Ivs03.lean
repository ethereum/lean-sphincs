module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs02

@[expose] public section

/-!
# The standard interval checks, block 3 of 19: intervals 15..19

Endpoints 15..20 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 15..20 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock03 : List ℕ := [19980091648, 20060106688, 20137621258, 20205446506, 20256315442, 20307184378]

/-- The standard intervals 15..19 pass `intervalOk`. -/
theorem stdIvsBlock03_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock03 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
