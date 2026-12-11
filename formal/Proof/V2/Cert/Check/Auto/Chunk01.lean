module

public import Proof.V2.Cert.LawKernel
public import Proof.V2.Cert.Data.Auto.Hints
public import Proof.V2.Cert.Data.Auto.State01
public import Proof.V2.Cert.Data.Auto.State02
import Proof.V2.Cert.Check.Auto.Chunk00

@[expose] public section

/-!
# The automated law, chunk 1 of 17: operations 733..912

From operation 733 (exact class 28 (load 4, value 4294967296/2^44, op 0 of 927)) to operation 912 (exact class 28
(load 4, value 4294967296/2^44, op 179 of 927)); 495,007 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/V2/Cert/LawKernel.lean`) from the state
at mark 1 and compares the result with the state at mark 2; `chunkOkR_eq` reads the check as `chunkOk`. The file
imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.V2.Cert

/-- The automated law, chunk 1: operations `733 ≤ k < 912` take mark 1 to mark 2. -/
theorem autoChunk01 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 733 912 autoS01 autoS02 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.V2.Cert
