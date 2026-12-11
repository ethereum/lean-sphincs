module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State09
public import Proof.Rom.LoadLaw.Data.Std.State10
import Proof.Rom.LoadLaw.Check.Std.Chunk08

@[expose] public section

/-!
# The standard law, chunk 9 of 13: operations 1163..1188

From operation 1163 (high class 42 (load 9, value 1441237924662543/2^44, op 0 of 6)) to operation 1188 (high class
46 (load 10, value 9000000000000000/2^44, op 0 of 6)); 466,399 units (one unit: one convolution multiplication or
one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 9 and compares the result with the state at mark 10; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 9: operations `1163 ≤ k < 1188` take mark 9 to mark 10. -/
theorem stdChunk09 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1163 1188 stdS09 stdS10 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
