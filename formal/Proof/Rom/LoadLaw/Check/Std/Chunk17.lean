module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State17
public import Proof.Rom.LoadLaw.Data.Std.State18
import Proof.Rom.LoadLaw.Check.Std.Chunk16

@[expose] public section

/-!
# The standard law, chunk 17 of 18: operations 1276..1286

From operation 1276 (high class 55 (load 13, value 614230716169089084/2^44, op 0 of 5)) to operation 1286 (the end);
349,812 units (one unit: one convolution multiplication or one merge step). The kernel runs the kernel-tuned
pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark 17 and compares the result with the
state at mark 18; `chunkOkR_eq` reads the check as `chunkOk`. The file imports the previous chunk only so that the
chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 17: operations `1276 ≤ k < 1286` take mark 17 to mark 18. -/
theorem stdChunk17 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1276 1286 stdS17 stdS18 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
