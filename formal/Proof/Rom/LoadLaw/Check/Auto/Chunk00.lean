module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State00
public import Proof.Rom.LoadLaw.Data.Auto.State01
import Proof.Rom.LoadLaw.Check.Std.Chunk17

@[expose] public section

/-!
# The automated law, chunk 0 of 27: operations 0..649

From operation 0 (exact class 0 (load 3, value 1062882/2^44, op 0 of 3)) to operation 649 (exact class 28 (load 4,
value 4294967296/2^44, op 0 of 1054)); 304,160 units (one unit: one convolution multiplication or one merge step).
The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark 0
and compares the result with the state at mark 1; `chunkOkR_eq` reads the check as `chunkOk`. The file imports the
previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 0: operations `0 ≤ k < 649` take mark 0 to mark 1. -/
theorem autoChunk00 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 0 649 autoS00 autoS01 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
