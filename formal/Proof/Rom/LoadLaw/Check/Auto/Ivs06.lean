module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs05

@[expose] public section

/-!
# The automated interval checks, block 6 of 14: intervals 12..13

Endpoints 12..14 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 12..14 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock06 : List ℕ := [20261253120, 20354580480, 20447907840]

/-- The automated intervals 12..13 pass `intervalOk`. -/
theorem autoIvsBlock06_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock06 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
