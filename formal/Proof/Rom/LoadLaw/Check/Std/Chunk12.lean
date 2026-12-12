module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State12
public import Proof.Rom.LoadLaw.Data.Std.State13
import Proof.Rom.LoadLaw.Check.Std.Chunk11

@[expose] public section

/-!
# The standard law, chunk 12 of 18: operations 1215..1228

From operation 1215 (high class 44 (load 9, value 1853020188851841/2^44, op 0 of 8)) to operation 1228 (high class
46 (load 10, value 9000000000000000/2^44, op 0 of 6)); 497,049 units (one unit: one convolution multiplication or
one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 12 and compares the result with the state at mark 13; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 12: operations `1215 ≤ k < 1228` take mark 12 to mark 13. -/
theorem stdChunk12 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1215 1228 stdS12 stdS13 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
