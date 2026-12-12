module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs11

@[expose] public section

/-!
# The automated interval checks, block 12 of 14: intervals 24..25

Endpoints 24..26 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 24..26 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock12 : List ℕ := [21141950326, 21388284654, 21880953310]

/-- The automated intervals 24..25 pass `intervalOk`. -/
theorem autoIvsBlock12_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock12 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
