module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs01

@[expose] public section

/-!
# The automated interval checks, block 2 of 4: intervals 18..26

Endpoints 18..27 of `autoIvs` (9 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another.
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 18..27 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock02 : List ℕ := [20710865252, 20772448834, 20834032416, 20895615998, 20957199580, 21018783162,
    21141950326, 21388284654, 21880953310, 25822302558]

/-- The automated intervals 18..26 pass `intervalOk`. -/
theorem autoIvsBlock02_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock02 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
