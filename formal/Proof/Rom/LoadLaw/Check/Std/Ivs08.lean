module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs07

@[expose] public section

/-!
# The standard interval checks, block 8 of 19: intervals 40..44

Endpoints 40..45 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 40..45 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock08 : List ℕ := [20773003300, 20786683095, 20799935396, 20813187697, 20826025863, 20838864029]

/-- The standard intervals 40..44 pass `intervalOk`. -/
theorem stdIvsBlock08_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock08 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
