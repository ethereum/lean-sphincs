module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State11
public import Proof.Rom.LoadLaw.Data.Auto.State12
import Proof.Rom.LoadLaw.Check.Auto.Chunk10

@[expose] public section

/-!
# The automated law, chunk 11 of 17: operations 2092..2121

From operation 2092 (high class 30 (load 7, value 16955576821225/2^44, op 0 of 6)) to operation 2121 (high class 34
(load 7, value 28485369059658/2^44, op 0 of 11)); 343,570 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 11 and compares the result with the state at mark 12; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 11: operations `2092 ≤ k < 2121` take mark 11 to mark 12. -/
theorem autoChunk11 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2092 2121 autoS11 autoS12 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
