module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State08
public import Proof.Rom.LoadLaw.Data.Std.State09
import Proof.Rom.LoadLaw.Check.Std.Chunk07

@[expose] public section

/-!
# The standard law, chunk 8 of 18: operations 1175..1183

From operation 1175 (high class 39 (load 8, value 215504279044096/2^44, op 0 of 8)) to operation 1183 (high class 40
(load 8, value 246290604621824/2^44, op 0 of 9)); 255,756 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 8 and compares the result with the state at mark 9; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 8: operations `1175 ≤ k < 1183` take mark 8 to mark 9. -/
theorem stdChunk08 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1175 1183 stdS08 stdS09 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
