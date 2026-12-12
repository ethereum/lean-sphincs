module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State15
public import Proof.Rom.LoadLaw.Data.Std.State16
import Proof.Rom.LoadLaw.Check.Std.Chunk14

@[expose] public section

/-!
# The standard law, chunk 15 of 18: operations 1251..1262

From operation 1251 (high class 50 (load 11, value 45949729863572161/2^44, op 0 of 6)) to operation 1262 (high class
52 (load 12, value 169477237320450048/2^44, op 0 of 5)); 409,772 units (one unit: one convolution multiplication or
one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 15 and compares the result with the state at mark 16; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 15: operations `1251 ≤ k < 1262` take mark 15 to mark 16. -/
theorem stdChunk15 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1251 1262 stdS15 stdS16 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
