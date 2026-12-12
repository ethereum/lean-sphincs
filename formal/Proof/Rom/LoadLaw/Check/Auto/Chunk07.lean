module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State07
public import Proof.Rom.LoadLaw.Data.Auto.State08
import Proof.Rom.LoadLaw.Check.Auto.Chunk06

@[expose] public section

/-!
# The automated law, chunk 7 of 27: operations 1703..1879

From operation 1703 (regrid) to operation 1879 (high class 14 (load 5, value 152587890625/2^44, op 0 of 160));
275,328 units (one unit: one convolution multiplication or one merge step). The kernel runs the kernel-tuned
pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark 7 and compares the result with the
state at mark 8; `chunkOkR_eq` reads the check as `chunkOk`. The file imports the previous chunk only so that the
chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 7: operations `1703 ≤ k < 1879` take mark 7 to mark 8. -/
theorem autoChunk07 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1703 1879 autoS07 autoS08 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
