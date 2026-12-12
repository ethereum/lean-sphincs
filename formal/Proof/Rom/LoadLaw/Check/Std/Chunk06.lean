module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State06
public import Proof.Rom.LoadLaw.Data.Std.State07
import Proof.Rom.LoadLaw.Check.Std.Chunk05

@[expose] public section

/-!
# The standard law, chunk 6 of 18: operations 1142..1161

From operation 1142 (high class 35 (load 7, value 33232930569601/2^44, op 0 of 14)) to operation 1161 (high class 37
(load 8, value 184717953466368/2^44, op 0 of 7)); 468,556 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 6 and compares the result with the state at mark 7; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 6: operations `1142 ≤ k < 1161` take mark 6 to mark 7. -/
theorem stdChunk06 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1142 1161 stdS06 stdS07 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
