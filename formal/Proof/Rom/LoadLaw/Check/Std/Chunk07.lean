module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State07
public import Proof.Rom.LoadLaw.Data.Std.State08
import Proof.Rom.LoadLaw.Check.Std.Chunk06

@[expose] public section

/-!
# The standard law, chunk 7 of 13: operations 1129..1144

From operation 1129 (high class 38 (load 8, value 211106232532992/2^44, op 0 of 7)) to operation 1144 (high class 40
(load 8, value 246290604621824/2^44, op 0 of 9)); 311,834 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 7 and compares the result with the state at mark 8; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 7: operations `1129 ≤ k < 1144` take mark 7 to mark 8. -/
theorem stdChunk07 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1129 1144 stdS07 stdS08 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
