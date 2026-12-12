module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs15

@[expose] public section

/-!
# The standard interval checks, block 16 of 19: intervals 80..84

Endpoints 80..85 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 80..85 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock16 : List ℕ := [21403743333, 21455095997, 21506448661, 21557801325, 21609153989, 21660506653]

/-- The standard intervals 80..84 pass `intervalOk`. -/
theorem stdIvsBlock16_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock16 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
