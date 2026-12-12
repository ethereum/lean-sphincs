module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State04
public import Proof.Rom.LoadLaw.Data.Auto.State05
import Proof.Rom.LoadLaw.Check.Auto.Chunk03

@[expose] public section

/-!
# The automated law, chunk 4 of 27: operations 1282..1434

From operation 1282 (exact class 28 (load 4, value 4294967296/2^44, op 633 of 1054)) to operation 1434 (exact class
28 (load 4, value 4294967296/2^44, op 785 of 1054)); 435,480 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 4 and compares the result with the state at mark 5; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 4: operations `1282 ≤ k < 1434` take mark 4 to mark 5. -/
theorem autoChunk04 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1282 1434 autoS04 autoS05 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
