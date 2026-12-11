module

public import Proof.V2.Cert.LawKernel
public import Proof.V2.Cert.Data.Auto.Hints
public import Proof.V2.Cert.Data.Auto.State09
public import Proof.V2.Cert.Data.Auto.State10
import Proof.V2.Cert.Check.Auto.Chunk08

@[expose] public section

/-!
# The automated law, chunk 9 of 17: operations 1660..2001

From operation 1660 (regrid) to operation 2001 (high class 23 (load 6, value 1360488960000/2^44, op 0 of 8));
494,025 units (one unit: one convolution multiplication or one merge step). The kernel runs the kernel-tuned
pipeline (`chunkOkR`, `Proof/V2/Cert/LawKernel.lean`) from the state at mark 9 and compares the result with the
state at mark 10; `chunkOkR_eq` reads the check as `chunkOk`. The file imports the previous chunk only so that the
chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.V2.Cert

/-- The automated law, chunk 9: operations `1660 ≤ k < 2001` take mark 9 to mark 10. -/
theorem autoChunk09 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1660 2001 autoS09 autoS10 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.V2.Cert
