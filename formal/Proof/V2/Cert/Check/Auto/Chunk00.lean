module

public import Proof.V2.Cert.LawKernel
public import Proof.V2.Cert.Data.Auto.Hints
public import Proof.V2.Cert.Data.Auto.State00
public import Proof.V2.Cert.Data.Auto.State01
import Proof.V2.Cert.Check.Std.Chunk12

@[expose] public section

/-!
# The automated law, chunk 0 of 17: operations 0..733

From operation 0 (exact class 0 (load 3, value 1062882/2^44, op 0 of 3)) to operation 733 (exact class 28 (load 4,
value 4294967296/2^44, op 0 of 927)); 481,704 units (one unit: one convolution multiplication or one merge step).
The kernel runs the kernel-tuned pipeline (`chunkOkR`, `Proof/V2/Cert/LawKernel.lean`) from the state at mark 0 and
compares the result with the state at mark 1; `chunkOkR_eq` reads the check as `chunkOk`. The file imports the
previous chunk only so that the chunk checks build one after another (each needs several GB).
-/

namespace leanSphincs.V2.Cert

/-- The automated law, chunk 0: operations `0 ≤ k < 733` take mark 0 to mark 1. -/
theorem autoChunk00 :
    chunkOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) 0 733 autoS00 autoS01 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.V2.Cert
