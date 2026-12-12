module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State01
public import Proof.Rom.LoadLaw.Data.Auto.State02
import Proof.Rom.LoadLaw.Check.Auto.Chunk00

@[expose] public section

/-!
# The automated law, chunk 1 of 27: operations 649..909

From operation 649 (exact class 28 (load 4, value 4294967296/2^44, op 0 of 1054)) to operation 909 (exact class 28
(load 4, value 4294967296/2^44, op 260 of 1054)); 437,156 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 1 and compares the result with the state at mark 2; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 1: operations `649 ≤ k < 909` take mark 1 to mark 2. -/
theorem autoChunk01 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 649 909 autoS01 autoS02 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
