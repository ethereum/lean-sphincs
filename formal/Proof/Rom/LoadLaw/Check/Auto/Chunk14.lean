module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State14
public import Proof.Rom.LoadLaw.Data.Auto.State15
import Proof.Rom.LoadLaw.Check.Auto.Chunk13

@[expose] public section

/-!
# The automated law, chunk 14 of 17: operations 2176..2206

From operation 2176 (high class 41 (load 8, value 281474976710656/2^44, op 0 of 8)) to operation 2206 (high class 46
(load 10, value 9000000000000000/2^44, op 0 of 5)); 458,934 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 14 and compares the result with the state at mark 15; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 14: operations `2176 ≤ k < 2206` take mark 14 to mark 15. -/
theorem autoChunk14 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2176 2206 autoS14 autoS15 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
