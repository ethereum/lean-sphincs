module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State03
public import Proof.Rom.LoadLaw.Data.Auto.State04
import Proof.Rom.LoadLaw.Check.Auto.Chunk02

@[expose] public section

/-!
# The automated law, chunk 3 of 27: operations 1110..1282

From operation 1110 (exact class 28 (load 4, value 4294967296/2^44, op 461 of 1054)) to operation 1282 (exact class
28 (load 4, value 4294967296/2^44, op 633 of 1054)); 437,052 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 3 and compares the result with the state at mark 4; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 3: operations `1110 ≤ k < 1282` take mark 3 to mark 4. -/
theorem autoChunk03 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1110 1282 autoS03 autoS04 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
