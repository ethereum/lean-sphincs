module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State15
public import Proof.Rom.LoadLaw.Data.Auto.State16
import Proof.Rom.LoadLaw.Check.Auto.Chunk14

@[expose] public section

/-!
# The automated law, chunk 15 of 27: operations 2198..2207

From operation 2198 (high class 33 (load 7, value 24416030622564/2^44, op 0 of 9)) to operation 2207 (high class 34
(load 7, value 28485369059658/2^44, op 0 of 11)); 233,566 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 15 and compares the result with the state at mark 16; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 15: operations `2198 ≤ k < 2207` take mark 15 to mark 16. -/
theorem autoChunk15 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2198 2207 autoS15 autoS16 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
