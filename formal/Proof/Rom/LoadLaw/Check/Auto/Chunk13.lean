module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State13
public import Proof.Rom.LoadLaw.Data.Auto.State14
import Proof.Rom.LoadLaw.Check.Auto.Chunk12

@[expose] public section

/-!
# The automated law, chunk 13 of 27: operations 2165..2178

From operation 2165 (high class 29 (load 6, value 2821109907456/2^44, op 15 of 28)) to operation 2178 (high class 30
(load 7, value 16955576821225/2^44, op 0 of 6)); 272,870 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 13 and compares the result with the state at mark 14; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 13: operations `2165 ≤ k < 2178` take mark 13 to mark 14. -/
theorem autoChunk13 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2165 2178 autoS13 autoS14 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
