module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State20
public import Proof.Rom.LoadLaw.Data.Auto.State21
import Proof.Rom.LoadLaw.Check.Auto.Chunk19

@[expose] public section

/-!
# The automated law, chunk 20 of 27: operations 2255..2263

From operation 2255 (high class 40 (load 8, value 246290604621824/2^44, op 0 of 8)) to operation 2263 (high class 41
(load 8, value 281474976710656/2^44, op 0 of 8)); 285,810 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 20 and compares the result with the state at mark 21; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 20: operations `2255 ≤ k < 2263` take mark 20 to mark 21. -/
theorem autoChunk20 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2255 2263 autoS20 autoS21 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
