module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State03
public import Proof.Rom.LoadLaw.Data.Auto.State04
import Proof.Rom.LoadLaw.Check.Auto.Chunk02

@[expose] public section

/-!
# The automated law, chunk 3 of 17: operations 1056..1180

From operation 1056 (exact class 28 (load 4, value 4294967296/2^44, op 323 of 927)) to operation 1180 (exact class
28 (load 4, value 4294967296/2^44, op 447 of 927)); 493,520 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 3 and compares the result with the state at mark 4; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 3: operations `1056 ≤ k < 1180` take mark 3 to mark 4. -/
theorem autoChunk03 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1056 1180 autoS03 autoS04 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
