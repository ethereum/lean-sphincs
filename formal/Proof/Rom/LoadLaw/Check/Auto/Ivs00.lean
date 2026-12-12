module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs18

@[expose] public section

/-!
# The automated interval checks, block 0 of 14: intervals 0..1

Endpoints 0..2 of `autoIvs` (2 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another (each needs a few GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 0..2 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock00 : List ℕ := [0, 2147483648, 6442450944]

/-- The automated intervals 0..1 pass `intervalOk`. -/
theorem autoIvsBlock00_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock00 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
