module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs00

@[expose] public section

/-!
# The automated interval checks, block 1 of 14: intervals 2..3

Endpoints 2..4 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 2..4 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock01 : List ℕ := [6442450944, 10737418240, 14898167808]

/-- The automated intervals 2..3 pass `intervalOk`. -/
theorem autoIvsBlock01_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock01 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
