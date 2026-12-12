module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Auto.Ivs03

@[expose] public section

/-!
# The automated interval checks, block 4 of 14: intervals 8..9

Endpoints 8..10 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 8..10 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock04 : List ℕ := [19383975936, 19782172672, 19981271040]

/-- The automated intervals 8..9 pass `intervalOk`. -/
theorem autoIvsBlock04_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock04 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
