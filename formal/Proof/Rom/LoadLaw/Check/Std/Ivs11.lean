module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs10

@[expose] public section

/-!
# The standard interval checks, block 11 of 19: intervals 55..59

Endpoints 55..60 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 55..60 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock11 : List ℕ := [20967245689, 20980083855, 20992922021, 21005760187, 21018598353, 21031436519]

/-- The standard intervals 55..59 pass `intervalOk`. -/
theorem stdIvsBlock11_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock11 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
