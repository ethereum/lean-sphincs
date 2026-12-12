module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs13

@[expose] public section

/-!
# The standard interval checks, block 14 of 19: intervals 70..74

Endpoints 70..75 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 70..75 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock14 : List ℕ := [21159818179, 21172656345, 21198332677, 21224009009, 21249685341, 21275361673]

/-- The standard intervals 70..74 pass `intervalOk`. -/
theorem stdIvsBlock14_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock14 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
