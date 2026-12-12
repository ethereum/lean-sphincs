module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State02
public import Proof.Rom.LoadLaw.Data.Std.State03
import Proof.Rom.LoadLaw.Check.Std.Chunk01

@[expose] public section

/-!
# The standard law, chunk 2 of 18: operations 571..727

From operation 571 (exact class 28 (load 4, value 4294967296/2^44, op 238 of 394)) to operation 727 (regrid);
353,482 units (one unit: one convolution multiplication or one merge step). The kernel runs the kernel-tuned
pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark 2 and compares the result with the
state at mark 3; `chunkOkR_eq` reads the check as `chunkOk`. The file imports the previous chunk only so that the
chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 2: operations `571 ≤ k < 727` take mark 2 to mark 3. -/
theorem stdChunk02 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 571 727 stdS02 stdS03 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
