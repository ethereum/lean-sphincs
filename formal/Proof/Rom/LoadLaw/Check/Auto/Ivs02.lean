module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs01

@[expose] public section

/-!
# The automated interval checks, block 2 of 14: intervals 4..5

Endpoints 4..6 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 4..6 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock02 : List ℕ := [14898167808, 16978542592, 18018729984]

/-- The automated intervals 4..5 pass `intervalOk`. -/
theorem autoIvsBlock02_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock02 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
