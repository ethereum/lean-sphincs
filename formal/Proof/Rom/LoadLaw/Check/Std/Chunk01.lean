module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State01
public import Proof.Rom.LoadLaw.Data.Std.State02
import Proof.Rom.LoadLaw.Check.Std.Chunk00

@[expose] public section

/-!
# The standard law, chunk 1 of 13: operations 324..551

From operation 324 (exact class 28 (load 4, value 4294967296/2^44, op 0 of 376)) to operation 551 (exact class 28
(load 4, value 4294967296/2^44, op 227 of 376)); 318,459 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 1 and compares the result with the state at mark 2; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 1: operations `324 ≤ k < 551` take mark 1 to mark 2. -/
theorem stdChunk01 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 324 551 stdS01 stdS02 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
