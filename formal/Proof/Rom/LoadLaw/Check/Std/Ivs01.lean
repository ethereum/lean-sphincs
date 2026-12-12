module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs00

@[expose] public section

/-!
# The standard interval checks, block 1 of 19: intervals 5..9

Endpoints 5..10 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 5..10 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock01 : List ℕ := [15569256448, 17079205888, 17834180608, 18494783488, 18825084928, 19155386368]

/-- The standard intervals 5..9 pass `intervalOk`. -/
theorem stdIvsBlock01_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock01 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
