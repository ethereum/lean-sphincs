module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints

@[expose] public section

/-!
# The automated interval checks, block 0 of 4: intervals 0..8

Endpoints 0..9 of `autoIvs` (9 intervals, 4017 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = autoTau` (`autoTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`.
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 0..9 of the automated intervals, at scale `2^40`. -/
def autoIvsBlock00 : List ℕ := [0, 2147483648, 6442450944, 10737418240, 14898167808, 16978542592, 18018729984,
    18928893952, 19383975936, 19782172672]

/-- The automated intervals 0..8 pass `intervalOk`. -/
theorem autoIvsBlock00_ok : intervalsWalk autoStatement.G autoCells autoTau autoT1 autoIvsBlock00 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
