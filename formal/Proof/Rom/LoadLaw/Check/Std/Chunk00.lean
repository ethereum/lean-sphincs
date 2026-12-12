module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State00
public import Proof.Rom.LoadLaw.Data.Std.State01

@[expose] public section

/-!
# The standard law, chunk 0 of 18: operations 0..333

From operation 0 (exact class 0 (load 3, value 1062882/2^44, op 0 of 3)) to operation 333 (exact class 28 (load 4,
value 4294967296/2^44, op 0 of 394)); 76,447 units (one unit: one convolution multiplication or one merge step). The
kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark 0 and
compares the result with the state at mark 1; `chunkOkR_eq` reads the check as `chunkOk`.
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 0: operations `0 ≤ k < 333` take mark 0 to mark 1. -/
theorem stdChunk00 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 0 333 stdS00 stdS01 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
