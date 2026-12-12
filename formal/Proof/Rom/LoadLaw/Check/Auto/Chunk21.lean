module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State21
public import Proof.Rom.LoadLaw.Data.Auto.State22
import Proof.Rom.LoadLaw.Check.Auto.Chunk20

@[expose] public section

/-!
# The automated law, chunk 21 of 27: operations 2263..2277

From operation 2263 (high class 41 (load 8, value 281474976710656/2^44, op 0 of 8)) to operation 2277 (high class 43
(load 9, value 1647129056757192/2^44, op 0 of 7)); 463,045 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 21 and compares the result with the state at mark 22; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 21: operations `2263 ≤ k < 2277` take mark 21 to mark 22. -/
theorem autoChunk21 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2263 2277 autoS21 autoS22 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
