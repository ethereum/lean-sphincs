module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Auto.Hints
public import Proof.Rom.LoadLaw.Data.Auto.State18
public import Proof.Rom.LoadLaw.Data.Auto.State19
import Proof.Rom.LoadLaw.Check.Auto.Chunk17

@[expose] public section

/-!
# The automated law, chunk 18 of 27: operations 2231..2248

From operation 2231 (high class 36 (load 8, value 158329674399744/2^44, op 0 of 5)) to operation 2248 (high class 39
(load 8, value 215504279044096/2^44, op 0 of 7)); 451,754 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/Rom/LoadLaw/LawKernel.lean`) from the
state at mark 18 and compares the result with the state at mark 19; `chunkOkR_eq` reads the check as `chunkOk`. The
file imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated law, chunk 18: operations `2231 ≤ k < 2248` take mark 18 to mark 19. -/
theorem autoChunk18 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2231 2248 autoS18 autoS19 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
