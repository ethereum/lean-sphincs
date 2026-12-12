module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State22
public import Proof.Rom.LoadLaw.Data.Auto.State23
import Proof.Rom.LoadLaw.Check.Auto.Chunk21

@[expose] public section

/-!
# The automated law, chunk 22 of 27: operations 2277..2291

From operation 2277 (high class 43 (load 9, value 1647129056757192/2^44, op 0 of 7)) to operation 2291 (high class
45 (load 10, value 8000000000000000/2^44, op 0 of 5)); 470,353 units (one unit: one convolution multiplication or
one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 22 and compares the result with the state at mark 23; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 22: operations `2277 ≤ k < 2291` take mark 22 to mark 23. -/
theorem autoChunk22 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2277 2291 autoS22 autoS23 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
