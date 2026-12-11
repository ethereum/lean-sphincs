module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State11
public import Proof.Rom.LoadLaw.Data.Std.State12
import Proof.Rom.LoadLaw.Check.Std.Chunk10

@[expose] public section

/-!
# The standard law, chunk 11 of 13: operations 1211..1241

From operation 1211 (high class 50 (load 11, value 45949729863572161/2^44, op 0 of 6)) to operation 1241 (high class
56 (load 13, value 665416609183179841/2^44, op 0 of 5)); 484,367 units (one unit: one convolution multiplication or
one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 11 and compares the result with the state at mark 12; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 11: operations `1211 ≤ k < 1241` take mark 11 to mark 12. -/
theorem stdChunk11 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1211 1241 stdS11 stdS12 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
