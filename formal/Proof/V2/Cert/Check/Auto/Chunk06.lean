module

public import Proof.V2.Cert.LawKernel
public import Proof.V2.Cert.Data.Auto.Hints
public import Proof.V2.Cert.Data.Auto.State06
public import Proof.V2.Cert.Data.Auto.State07
import Proof.V2.Cert.Check.Auto.Chunk05

@[expose] public section

/-!
# The automated law, chunk 6 of 17: operations 1392..1486

From operation 1392 (exact class 28 (load 4, value 4294967296/2^44, op 659 of 927)) to operation 1486 (exact class
28 (load 4, value 4294967296/2^44, op 753 of 927)); 494,816 units (one unit: one convolution multiplication or one
merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/V2/Cert/LawKernel.lean`) from the state
at mark 6 and compares the result with the state at mark 7; `chunkOkR_eq` reads the check as `chunkOk`. The file
imports the previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.V2.Cert

/-- The automated law, chunk 6: operations `1392 ≤ k < 1486` take mark 6 to mark 7. -/
theorem autoChunk06 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 1392 1486 autoS06 autoS07 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.V2.Cert
