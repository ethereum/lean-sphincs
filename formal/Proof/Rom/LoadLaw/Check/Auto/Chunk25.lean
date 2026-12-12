module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State25
public import Proof.Rom.LoadLaw.Data.Auto.State26
import Proof.Rom.LoadLaw.Check.Auto.Chunk24

@[expose] public section

/-!
# The automated law, chunk 25 of 27: operations 2327..2345

From operation 2327 (high class 52 (load 12, value 169477237320450048/2^44, op 0 of 5)) to operation 2345 (high
class 56 (load 13, value 665416609183179841/2^44, op 0 of 4)); 444,930 units (one unit: one convolution
multiplication or one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`,
`Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark 25 and compares the result with the state at mark 26;
`chunkOkR_eq` reads the check as `chunkOk`. The file imports the previous chunk only so that the chunk checks build
one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 25: operations `2327 ≤ k < 2345` take mark 25 to mark 26. -/
theorem autoChunk25 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2327 2345 autoS25 autoS26 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
