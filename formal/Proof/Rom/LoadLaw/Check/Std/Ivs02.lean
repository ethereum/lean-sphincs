module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs01

@[expose] public section

/-!
# The standard interval checks, block 2 of 19: intervals 10..14

Endpoints 10..15 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 10..15 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock02 : List ℕ := [19155386368, 19403112448, 19588907008, 19751477248, 19873404928, 19980091648]

/-- The standard intervals 10..14 pass `intervalOk`. -/
theorem stdIvsBlock02_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock02 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
