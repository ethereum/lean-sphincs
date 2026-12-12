module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs03

@[expose] public section

/-!
# The standard interval checks, block 4 of 5: intervals 88..93

Endpoints 88..94 of `stdIvs` (6 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another.
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 88..94 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock04 : List ℕ := [21968622637, 22174033293, 22379443949, 22790265261, 23611907885, 25255193133,
    549755813888]

/-- The standard intervals 88..93 pass `intervalOk`. -/
theorem stdIvsBlock04_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock04 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
