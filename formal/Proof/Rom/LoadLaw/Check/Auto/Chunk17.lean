module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State17
public import Proof.Rom.LoadLaw.Data.Auto.State18
import Proof.Rom.LoadLaw.Check.Auto.Chunk16

@[expose] public section

/-!
# The automated law, chunk 17 of 27: operations 2218..2231

From operation 2218 (high class 35 (load 7, value 33232930569601/2^44, op 0 of 13)) to operation 2231 (high class 36
(load 8, value 158329674399744/2^44, op 0 of 5)); 495,158 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 17 and compares the result with the state at mark 18; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 17: operations `2218 ≤ k < 2231` take mark 17 to mark 18. -/
theorem autoChunk17 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2218 2231 autoS17 autoS18 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
