module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs00

@[expose] public section

/-!
# The automated interval checks, block 1 of 4: intervals 9..17

Endpoints 9..18 of `autoIvs` (9 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another.
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 9..18 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock01 : List ℕ := [19782172672, 19981271040, 20167925760, 20261253120, 20354580480, 20447907840,
    20517903360, 20585711520, 20649281670, 20710865252]

/-- The automated intervals 9..17 pass `intervalOk`. -/
theorem autoIvsBlock01_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock01 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
