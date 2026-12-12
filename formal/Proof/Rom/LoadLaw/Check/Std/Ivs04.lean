module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs03

@[expose] public section

/-!
# The standard interval checks, block 4 of 19: intervals 20..24

Endpoints 20..25 of `stdIvs` (5 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 20..25 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock04 : List ℕ := [20307184378, 20351694697, 20390641226, 20427153596, 20459101919, 20490051856]

/-- The standard intervals 20..24 pass `intervalOk`. -/
theorem stdIvsBlock04_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock04 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
