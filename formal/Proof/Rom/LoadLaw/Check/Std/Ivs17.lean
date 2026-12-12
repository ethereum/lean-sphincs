module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs16

@[expose] public section

/-!
# The standard interval checks, block 17 of 19: intervals 85..89

Endpoints 85..90 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 85..90 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock17 : List ℕ := [21660506653, 21763211981, 21865917309, 21968622637, 22174033293, 22379443949]

/-- The standard intervals 85..89 pass `intervalOk`. -/
theorem stdIvsBlock17_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock17 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
