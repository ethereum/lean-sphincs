module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs10

@[expose] public section

/-!
# The automated interval checks, block 11 of 14: intervals 22..23

Endpoints 22..24 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 22..24 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock11 : List ℕ := [20957199580, 21018783162, 21141950326]

/-- The automated intervals 22..23 pass `intervalOk`. -/
theorem autoIvsBlock11_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock11 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
