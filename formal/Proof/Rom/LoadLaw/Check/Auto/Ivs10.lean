module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs09

@[expose] public section

/-!
# The automated interval checks, block 10 of 14: intervals 20..21

Endpoints 20..22 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 20..22 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock10 : List ℕ := [20834032416, 20895615998, 20957199580]

/-- The automated intervals 20..21 pass `intervalOk`. -/
theorem autoIvsBlock10_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock10 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
