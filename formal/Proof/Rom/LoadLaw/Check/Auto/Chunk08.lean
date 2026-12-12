module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State08
public import Proof.Rom.LoadLaw.Data.Auto.State09
import Proof.Rom.LoadLaw.Check.Auto.Chunk07

@[expose] public section

/-!
# The automated law, chunk 8 of 27: operations 1879..1971

From operation 1879 (high class 14 (load 5, value 152587890625/2^44, op 0 of 160)) to operation 1971 (high class 14
(load 5, value 152587890625/2^44, op 92 of 160)); 344,127 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 8 and compares the result with the state at mark 9; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 8: operations `1879 ≤ k < 1971` take mark 8 to mark 9. -/
theorem autoChunk08 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1879 1971 autoS08 autoS09 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
