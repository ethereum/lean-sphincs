module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State12
public import Proof.Rom.LoadLaw.Data.Auto.State13
import Proof.Rom.LoadLaw.Check.Auto.Chunk11

@[expose] public section

/-!
# The automated law, chunk 12 of 27: operations 2150..2165

From operation 2150 (high class 29 (load 6, value 2821109907456/2^44, op 0 of 28)) to operation 2165 (high class 29
(load 6, value 2821109907456/2^44, op 15 of 28)); 252,536 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 12 and compares the result with the state at mark 13; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 12: operations `2150 ≤ k < 2165` take mark 12 to mark 13. -/
theorem autoChunk12 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2150 2165 autoS12 autoS13 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
