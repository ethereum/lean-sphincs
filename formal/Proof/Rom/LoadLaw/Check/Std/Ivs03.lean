module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs02

@[expose] public section

/-!
# The standard interval checks, block 3 of 5: intervals 66..87

Endpoints 66..88 of `stdIvs` (22 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another.
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 66..88 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock03 : List ℕ := [21108465515, 21121303681, 21134141847, 21146980013, 21159818179, 21172656345,
    21198332677, 21224009009, 21249685341, 21275361673, 21301038005, 21326714337, 21352390669, 21378067001, 21403743333,
    21455095997, 21506448661, 21557801325, 21609153989, 21660506653, 21763211981, 21865917309, 21968622637]

/-- The standard intervals 66..87 pass `intervalOk`. -/
theorem stdIvsBlock03_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock03 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
