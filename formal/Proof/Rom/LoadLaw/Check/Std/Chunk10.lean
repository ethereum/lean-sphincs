module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State10
public import Proof.Rom.LoadLaw.Data.Std.State11
import Proof.Rom.LoadLaw.Check.Std.Chunk09

@[expose] public section

/-!
# The standard law, chunk 10 of 13: operations 1188..1211

From operation 1188 (high class 46 (load 10, value 9000000000000000/2^44, op 0 of 6)) to operation 1211 (high class
50 (load 11, value 45949729863572161/2^44, op 0 of 6)); 406,997 units (one unit: one convolution multiplication or
one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 10 and compares the result with the state at mark 11; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 10: operations `1188 ≤ k < 1211` take mark 10 to mark 11. -/
theorem stdChunk10 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1188 1211 stdS10 stdS11 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
