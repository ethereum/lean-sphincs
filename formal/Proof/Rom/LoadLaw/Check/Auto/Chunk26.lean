module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State26
public import Proof.Rom.LoadLaw.Data.Auto.State27
import Proof.Rom.LoadLaw.Check.Auto.Chunk25

@[expose] public section

/-!
# The automated law, chunk 26 of 27: operations 2345..2349

From operation 2345 (high class 56 (load 13, value 665416609183179841/2^44, op 0 of 4)) to operation 2349 (the end);
89,088 units (one unit: one convolution multiplication or one merge step). The kernel runs the kernel-tuned pipeline
(`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark 26 and compares the result with the state at
mark 27; `chunkOkR_eq` reads the check as `chunkOk`. The file imports the previous chunk only so that the chunk
checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 26: operations `2345 ≤ k < 2349` take mark 26 to mark 27. -/
theorem autoChunk26 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2345 2349 autoS26 autoS27 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
