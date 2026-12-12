module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State14
public import Proof.Rom.LoadLaw.Data.Auto.State15
import Proof.Rom.LoadLaw.Check.Auto.Chunk13

@[expose] public section

/-!
# The automated law, chunk 14 of 27: operations 2178..2198

From operation 2178 (high class 30 (load 7, value 16955576821225/2^44, op 0 of 6)) to operation 2198 (high class 33
(load 7, value 24416030622564/2^44, op 0 of 9)); 419,034 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 14 and compares the result with the state at mark 15; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 14: operations `2178 ≤ k < 2198` take mark 14 to mark 15. -/
theorem autoChunk14 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2178 2198 autoS14 autoS15 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
