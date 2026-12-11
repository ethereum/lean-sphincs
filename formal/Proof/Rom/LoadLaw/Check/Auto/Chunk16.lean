module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State16
public import Proof.Rom.LoadLaw.Data.Auto.State17
import Proof.Rom.LoadLaw.Check.Auto.Chunk15

@[expose] public section

/-!
# The automated law, chunk 16 of 17: operations 2244..2252

From operation 2244 (high class 54 (load 13, value 614230716169089084/2^44, op 0 of 4)) to operation 2252 (the end);
89,028 units (one unit: one convolution multiplication or one merge step). The kernel runs the kernel-tuned pipeline
(`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark 16 and compares the result with the state at
mark 17; `chunkOkR_eq` reads the check as `chunkOk`. The file imports the previous chunk only so that the chunk
checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 16: operations `2244 ≤ k < 2252` take mark 16 to mark 17. -/
theorem autoChunk16 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2244 2252 autoS16 autoS17 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
