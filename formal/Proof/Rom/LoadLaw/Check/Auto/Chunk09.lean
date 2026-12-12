module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State09
public import Proof.Rom.LoadLaw.Data.Auto.State10
import Proof.Rom.LoadLaw.Check.Auto.Chunk08

@[expose] public section

/-!
# The automated law, chunk 9 of 27: operations 1971..2039

From operation 1971 (high class 14 (load 5, value 152587890625/2^44, op 92 of 160)) to operation 2039 (high class 15
(load 6, value 557256278016/2^44, op 0 of 4)); 351,315 units (one unit: one convolution multiplication or one merge
step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the state at
mark 9 and compares the result with the state at mark 10; `chunkOkR_eq` reads the check as `chunkOk`. The file
imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 9: operations `1971 ≤ k < 2039` take mark 9 to mark 10. -/
theorem autoChunk09 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1971 2039 autoS09 autoS10 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
