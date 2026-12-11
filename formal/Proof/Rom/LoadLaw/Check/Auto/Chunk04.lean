module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State04
public import Proof.Rom.LoadLaw.Data.Auto.State05
import Proof.Rom.LoadLaw.Check.Auto.Chunk03

@[expose] public section

/-!
# The automated law, chunk 4 of 17: operations 1180..1291

From operation 1180 (exact class 28 (load 4, value 4294967296/2^44, op 447 of 927)) to operation 1291 (exact class
28 (load 4, value 4294967296/2^44, op 558 of 927)); 493,950 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 4 and compares the result with the state at mark 5; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 4: operations `1180 ≤ k < 1291` take mark 4 to mark 5. -/
theorem autoChunk04 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1180 1291 autoS04 autoS05 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
