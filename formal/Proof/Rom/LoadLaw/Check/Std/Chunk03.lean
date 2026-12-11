module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State03
public import Proof.Rom.LoadLaw.Data.Std.State04
import Proof.Rom.LoadLaw.Check.Std.Chunk02

@[expose] public section

/-!
# The standard law, chunk 3 of 13: operations 700..1035

From operation 700 (regrid) to operation 1035 (high class 29 (load 6, value 2821109907456/2^44, op 0 of 26));
439,897 units (one unit: one convolution multiplication or one merge step). The kernel runs the kernel-tuned
pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark 3 and compares the result with the
state at mark 4; `chunkOkR_eq` reads the check as `chunkOk`. The file imports the previous chunk only so that the
chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 3: operations `700 ≤ k < 1035` take mark 3 to mark 4. -/
theorem stdChunk03 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 700 1035 stdS03 stdS04 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
