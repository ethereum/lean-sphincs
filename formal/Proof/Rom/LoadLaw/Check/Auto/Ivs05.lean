module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs04

@[expose] public section

/-!
# The automated interval checks, block 5 of 14: intervals 10..11

Endpoints 10..12 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 10..12 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock05 : List ℕ := [19981271040, 20167925760, 20261253120]

/-- The automated intervals 10..11 pass `intervalOk`. -/
theorem autoIvsBlock05_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock05 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
