module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State02
public import Proof.Rom.LoadLaw.Data.Auto.State03
import Proof.Rom.LoadLaw.Check.Auto.Chunk01

@[expose] public section

/-!
# The automated law, chunk 2 of 27: operations 909..1110

From operation 909 (exact class 28 (load 4, value 4294967296/2^44, op 260 of 1054)) to operation 1110 (exact class
28 (load 4, value 4294967296/2^44, op 461 of 1054)); 435,768 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 2 and compares the result with the state at mark 3; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 2: operations `909 ≤ k < 1110` take mark 2 to mark 3. -/
theorem autoChunk02 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 909 1110 autoS02 autoS03 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
