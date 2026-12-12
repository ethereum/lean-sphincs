module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State13
public import Proof.Rom.LoadLaw.Data.Std.State14
import Proof.Rom.LoadLaw.Check.Std.Chunk12

@[expose] public section

/-!
# The standard law, chunk 13 of 18: operations 1228..1240

From operation 1228 (high class 46 (load 10, value 9000000000000000/2^44, op 0 of 6)) to operation 1240 (high class
48 (load 11, value 37595233524740859/2^44, op 0 of 5)); 444,996 units (one unit: one convolution multiplication or
one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 13 and compares the result with the state at mark 14; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 13: operations `1228 ≤ k < 1240` take mark 13 to mark 14. -/
theorem stdChunk13 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1228 1240 stdS13 stdS14 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
