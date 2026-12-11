module

public import Proof.V2.Cert.LawKernel
public import Proof.V2.Cert.Data.Auto.Hints
public import Proof.V2.Cert.Data.Auto.State10
public import Proof.V2.Cert.Data.Auto.State11
import Proof.V2.Cert.Check.Auto.Chunk09

@[expose] public section

/-!
# The automated law, chunk 10 of 17: operations 2001..2092

From operation 2001 (high class 23 (load 6, value 1360488960000/2^44, op 0 of 8)) to operation 2092 (high class 30
(load 7, value 16955576821225/2^44, op 0 of 6)); 475,170 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/V2/Cert/LawKernel.lean`) from the state
at mark 10 and compares the result with the state at mark 11; `chunkOkR_eq` reads the check as `chunkOk`. The file
imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.V2.Cert

/-- The automated law, chunk 10: operations `2001 ≤ k < 2092` take mark 10 to mark 11. -/
theorem autoChunk10 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2001 2092 autoS10 autoS11 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.V2.Cert
