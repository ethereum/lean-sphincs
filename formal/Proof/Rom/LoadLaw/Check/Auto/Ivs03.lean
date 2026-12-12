module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs02

@[expose] public section

/-!
# The automated interval checks, block 3 of 14: intervals 6..7

Endpoints 6..8 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 6..8 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock03 : List ℕ := [18018729984, 18928893952, 19383975936]

/-- The automated intervals 6..7 pass `intervalOk`. -/
theorem autoIvsBlock03_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock03 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
