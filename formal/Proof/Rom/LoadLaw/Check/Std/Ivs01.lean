module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
import Proof.Rom.LoadLaw.Check.Std.Ivs00

@[expose] public section

/-!
# The standard interval checks, block 1 of 5: intervals 22..43

Endpoints 22..44 of `stdIvs` (22 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`. The file imports the previous block only so that the
interval checks build one after another.
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 22..44 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock01 : List ℕ := [20390641226, 20427153596, 20459101919, 20490051856, 20517133050, 20543367956,
    20566323498, 20589279040, 20609365139, 20629451238, 20648281955, 20665935752, 20683037867, 20699605540, 20715137733,
    20730184544, 20744761142, 20758882221, 20773003300, 20786683095, 20799935396, 20813187697, 20826025863]

/-- The standard intervals 22..43 pass `intervalOk`. -/
theorem stdIvsBlock01_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock01 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
