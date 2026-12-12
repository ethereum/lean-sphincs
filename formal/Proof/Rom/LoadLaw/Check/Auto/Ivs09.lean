module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs08

@[expose] public section

/-!
# The automated interval checks, block 9 of 14: intervals 18..19

Endpoints 18..20 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 18..20 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock09 : List ℕ := [20710865252, 20772448834, 20834032416]

/-- The automated intervals 18..19 pass `intervalOk`. -/
theorem autoIvsBlock09_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock09 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
