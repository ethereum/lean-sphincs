module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State19
public import Proof.Rom.LoadLaw.Data.Auto.State20
import Proof.Rom.LoadLaw.Check.Auto.Chunk18

@[expose] public section

/-!
# The automated law, chunk 19 of 27: operations 2248..2255

From operation 2248 (high class 39 (load 8, value 215504279044096/2^44, op 0 of 7)) to operation 2255 (high class 40
(load 8, value 246290604621824/2^44, op 0 of 8)); 222,649 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 19 and compares the result with the state at mark 20; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 19: operations `2248 ≤ k < 2255` take mark 19 to mark 20. -/
theorem autoChunk19 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2248 2255 autoS19 autoS20 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
