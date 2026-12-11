module

public import Proof.V2.Cert.LawKernel
public import Proof.V2.Cert.Data.Auto.Hints
public import Proof.V2.Cert.Data.Auto.State08
public import Proof.V2.Cert.Data.Auto.State09
import Proof.V2.Cert.Check.Auto.Chunk07

@[expose] public section

/-!
# The automated law, chunk 8 of 17: operations 1574..1660

From operation 1574 (exact class 28 (load 4, value 4294967296/2^44, op 841 of 927)) to operation 1660 (regrid);
512,374 units (one unit: one convolution multiplication or one merge step). The kernel runs the kernel-tuned
pipeline (`chunkOkR`, `Proof/V2/Cert/LawKernel.lean`) from the state at mark 8 and compares the result with the
state at mark 9; `chunkOkR_eq` reads the check as `chunkOk`. The file imports the previous chunk only so that the
chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.V2.Cert

/-- The automated law, chunk 8: operations `1574 ≤ k < 1660` take mark 8 to mark 9. -/
theorem autoChunk08 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1574 1660 autoS08 autoS09 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.V2.Cert
