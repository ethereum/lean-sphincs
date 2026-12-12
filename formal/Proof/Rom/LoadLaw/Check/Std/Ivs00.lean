module

public import Proof.Rom.LoadLaw.IntervalKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints

@[expose] public section

/-!
# The standard interval checks, block 0 of 5: intervals 0..21

Endpoints 0..22 of `stdIvs` (22 intervals, 1800 cells). The kernel runs the kernel-tuned walk (`intervalsWalkR`,
`Proof/Rom/LoadLaw/IntervalKernel.lean`) over the block, at `τ = stdTau` (`stdTau_ok`: `τ = p_up`);
`intervalsWalkR_eq` reads the check as `intervalsWalk`.
-/

namespace leanSphincs.Rom.LoadLaw

/-- Endpoints 0..22 of the standard intervals, at scale `2^40`. -/
def stdIvsBlock00 : List ℕ := [0, 2147483648, 6442450944, 10737418240, 13958643712, 15569256448, 17079205888,
    17834180608, 18494783488, 18825084928, 19155386368, 19403112448, 19588907008, 19751477248, 19873404928, 19980091648,
    20060106688, 20137621258, 20205446506, 20256315442, 20307184378, 20351694697, 20390641226]

/-- The standard intervals 0..21 pass `intervalOk`. -/
theorem stdIvsBlock00_ok : intervalsWalk stdStatement.G stdCells stdTau stdT1 stdIvsBlock00 = true := by
  rw [← intervalsWalkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
