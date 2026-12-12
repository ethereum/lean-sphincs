module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State24
public import Proof.Rom.LoadLaw.Data.Auto.State25
import Proof.Rom.LoadLaw.Check.Auto.Chunk23

@[expose] public section

/-!
# The automated law, chunk 24 of 27: operations 2308..2327

From operation 2308 (high class 48 (load 11, value 37595233524740859/2^44, op 0 of 5)) to operation 2327 (high class
52 (load 12, value 169477237320450048/2^44, op 0 of 5)); 486,972 units (one unit: one convolution multiplication or
one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 24 and compares the result with the state at mark 25; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 24: operations `2308 ≤ k < 2327` take mark 24 to mark 25. -/
theorem autoChunk24 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2308 2327 autoS24 autoS25 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
