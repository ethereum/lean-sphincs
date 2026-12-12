module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State23
public import Proof.Rom.LoadLaw.Data.Auto.State24
import Proof.Rom.LoadLaw.Check.Auto.Chunk22

@[expose] public section

/-!
# The automated law, chunk 23 of 27: operations 2291..2308

From operation 2291 (high class 45 (load 10, value 8000000000000000/2^44, op 0 of 5)) to operation 2308 (high class
48 (load 11, value 37595233524740859/2^44, op 0 of 5)); 495,020 units (one unit: one convolution multiplication or
one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 23 and compares the result with the state at mark 24; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 23: operations `2291 ≤ k < 2308` take mark 23 to mark 24. -/
theorem autoChunk23 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2291 2308 autoS23 autoS24 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
