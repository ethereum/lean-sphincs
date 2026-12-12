module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State16
public import Proof.Rom.LoadLaw.Data.Auto.State17
import Proof.Rom.LoadLaw.Check.Auto.Chunk15

@[expose] public section

/-!
# The automated law, chunk 16 of 27: operations 2207..2218

From operation 2207 (high class 34 (load 7, value 28485369059658/2^44, op 0 of 11)) to operation 2218 (high class 35
(load 7, value 33232930569601/2^44, op 0 of 13)); 344,589 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 16 and compares the result with the state at mark 17; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 16: operations `2207 ≤ k < 2218` take mark 16 to mark 17. -/
theorem autoChunk16 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2207 2218 autoS16 autoS17 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
