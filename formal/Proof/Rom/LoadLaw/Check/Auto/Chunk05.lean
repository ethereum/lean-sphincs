module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State05
public import Proof.Rom.LoadLaw.Data.Auto.State06
import Proof.Rom.LoadLaw.Check.Auto.Chunk04

@[expose] public section

/-!
# The automated law, chunk 5 of 27: operations 1434..1572

From operation 1434 (exact class 28 (load 4, value 4294967296/2^44, op 785 of 1054)) to operation 1572 (exact class
28 (load 4, value 4294967296/2^44, op 923 of 1054)); 435,390 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 5 and compares the result with the state at mark 6; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 5: operations `1434 ≤ k < 1572` take mark 5 to mark 6. -/
theorem autoChunk05 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1434 1572 autoS05 autoS06 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
