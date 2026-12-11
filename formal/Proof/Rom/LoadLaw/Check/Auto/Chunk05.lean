module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State05
public import Proof.Rom.LoadLaw.Data.Auto.State06
import Proof.Rom.LoadLaw.Check.Auto.Chunk04

@[expose] public section

/-!
# The automated law, chunk 5 of 17: operations 1291..1392

From operation 1291 (exact class 28 (load 4, value 4294967296/2^44, op 558 of 927)) to operation 1392 (exact class
28 (load 4, value 4294967296/2^44, op 659 of 927)); 492,274 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 5 and compares the result with the state at mark 6; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 5: operations `1291 ≤ k < 1392` take mark 5 to mark 6. -/
theorem autoChunk05 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1291 1392 autoS05 autoS06 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
