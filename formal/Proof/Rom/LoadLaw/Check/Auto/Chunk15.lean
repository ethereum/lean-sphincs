module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State15
public import Proof.Rom.LoadLaw.Data.Auto.State16
import Proof.Rom.LoadLaw.Check.Auto.Chunk14

@[expose] public section

/-!
# The automated law, chunk 15 of 17: operations 2206..2244

From operation 2206 (high class 46 (load 10, value 9000000000000000/2^44, op 0 of 5)) to operation 2244 (high class
54 (load 13, value 614230716169089084/2^44, op 0 of 4)); 486,222 units (one unit: one convolution multiplication or
one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 15 and compares the result with the state at mark 16; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 15: operations `2206 ≤ k < 2244` take mark 15 to mark 16. -/
theorem autoChunk15 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2206 2244 autoS15 autoS16 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
