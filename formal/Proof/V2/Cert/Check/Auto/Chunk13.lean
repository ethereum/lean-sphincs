module

public import Proof.V2.Cert.LawKernel
public import Proof.V2.Cert.Data.Auto.Hints
public import Proof.V2.Cert.Data.Auto.State13
public import Proof.V2.Cert.Data.Auto.State14
import Proof.V2.Cert.Check.Auto.Chunk12

@[expose] public section

/-!
# The automated law, chunk 13 of 17: operations 2149..2176

From operation 2149 (high class 37 (load 8, value 184717953466368/2^44, op 0 of 6)) to operation 2176 (high class 41
(load 8, value 281474976710656/2^44, op 0 of 8)); 438,305 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/V2/Cert/LawKernel.lean`) from the state
at mark 13 and compares the result with the state at mark 14; `chunkOkR_eq` reads the check as `chunkOk`. The file
imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.V2.Cert

/-- The automated law, chunk 13: operations `2149 ≤ k < 2176` take mark 13 to mark 14. -/
theorem autoChunk13 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 2149 2176 autoS13 autoS14 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.V2.Cert
