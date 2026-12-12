module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs12

@[expose] public section

/-!
# The automated interval checks, block 13 of 14: intervals 26..27

Endpoints 26..28 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 26..28 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock13 : List ℕ := [21880953310, 25822302558, 549755813888]

/-- The automated intervals 26..27 pass `intervalOk`. -/
theorem autoIvsBlock13_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock13 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
