module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State10
public import Proof.Rom.LoadLaw.Data.Auto.State11
import Proof.Rom.LoadLaw.Check.Auto.Chunk09

@[expose] public section

/-!
# The automated law, chunk 10 of 27: operations 2039..2109

From operation 2039 (high class 15 (load 6, value 557256278016/2^44, op 0 of 4)) to operation 2109 (high class 26
(load 6, value 1880739938304/2^44, op 0 of 9)); 494,279 units (one unit: one convolution multiplication or one merge
step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the state at
mark 10 and compares the result with the state at mark 11; `chunkOkR_eq` reads the check as `chunkOk`. The file
imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 10: operations `2039 ≤ k < 2109` take mark 10 to mark 11. -/
theorem autoChunk10 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2039 2109 autoS10 autoS11 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
