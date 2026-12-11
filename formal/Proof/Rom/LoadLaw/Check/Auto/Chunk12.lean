module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State12
public import Proof.Rom.LoadLaw.Data.Auto.State13
import Proof.Rom.LoadLaw.Check.Auto.Chunk11

@[expose] public section

/-!
# The automated law, chunk 12 of 17: operations 2121..2149

From operation 2121 (high class 34 (load 7, value 28485369059658/2^44, op 0 of 11)) to operation 2149 (high class 37
(load 8, value 184717953466368/2^44, op 0 of 6)); 461,749 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 12 and compares the result with the state at mark 13; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 12: operations `2121 ≤ k < 2149` take mark 12 to mark 13. -/
theorem autoChunk12 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2121 2149 autoS12 autoS13 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
