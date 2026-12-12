module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs01

@[expose] public section

/-!
# The standard interval checks, block 2 of 5: intervals 44..65

Endpoints 44..66 of `stdIvs` (22 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another.
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 44..66 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock02 : List ℕ := [20826025863, 20838864029, 20851702195, 20864540361, 20877378527, 20890216693,
    20903054859, 20915893025, 20928731191, 20941569357, 20954407523, 20967245689, 20980083855, 20992922021, 21005760187,
    21018598353, 21031436519, 21044274685, 21057112851, 21069951017, 21082789183, 21095627349, 21108465515]

/-- The standard intervals 44..65 pass `intervalOk`. -/
theorem stdIvsBlock02_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock02 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
