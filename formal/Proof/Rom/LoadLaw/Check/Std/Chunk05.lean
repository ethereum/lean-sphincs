module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State05
public import Proof.Rom.LoadLaw.Data.Std.State06
import Proof.Rom.LoadLaw.Check.Std.Chunk04

@[expose] public section

/-!
# The standard law, chunk 5 of 18: operations 1120..1142

From operation 1120 (high class 33 (load 7, value 24416030622564/2^44, op 0 of 10)) to operation 1142 (high class 35
(load 7, value 33232930569601/2^44, op 0 of 14)); 431,592 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 5 and compares the result with the state at mark 6; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 5: operations `1120 ≤ k < 1142` take mark 5 to mark 6. -/
theorem stdChunk05 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1120 1142 stdS05 stdS06 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
