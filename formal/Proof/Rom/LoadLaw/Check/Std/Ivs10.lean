module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs09

@[expose] public section

/-!
# The standard interval checks, block 10 of 19: intervals 50..54

Endpoints 50..55 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 50..55 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock10 : List ℕ := [20903054859, 20915893025, 20928731191, 20941569357, 20954407523, 20967245689]

/-- The standard intervals 50..54 pass `intervalOk`. -/
theorem stdIvsBlock10_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock10 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
