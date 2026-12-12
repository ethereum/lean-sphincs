module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State04
public import Proof.Rom.LoadLaw.Data.Std.State05
import Proof.Rom.LoadLaw.Check.Std.Chunk03

@[expose] public section

/-!
# The standard law, chunk 4 of 18: operations 1072..1120

From operation 1072 (high class 29 (load 6, value 2821109907456/2^44, op 0 of 27)) to operation 1120 (high class 33
(load 7, value 24416030622564/2^44, op 0 of 10)); 494,607 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 4 and compares the result with the state at mark 5; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 4: operations `1072 ≤ k < 1120` take mark 4 to mark 5. -/
theorem stdChunk04 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1072 1120 stdS04 stdS05 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
