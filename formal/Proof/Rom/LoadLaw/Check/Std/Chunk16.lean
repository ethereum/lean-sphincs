module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.Std.Hints
public import Proof.Rom.LoadLaw.Data.Std.State16
public import Proof.Rom.LoadLaw.Data.Std.State17
import Proof.Rom.LoadLaw.Check.Std.Chunk15

@[expose] public section

/-!
# The standard law, chunk 16 of 18: operations 1262..1276

From operation 1262 (high class 52 (load 12, value 169477237320450048/2^44, op 0 of 5)) to operation 1276 (high
class 55 (load 13, value 614230716169089084/2^44, op 0 of 5)); 463,428 units (one unit: one convolution
multiplication or one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`,
`Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark 16 and compares the result with the state at mark 17;
`chunkOkR_eq` reads the check as `chunkOk`. The file imports the previous chunk only so that the chunk checks build
one after another (each needs several GB).
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard law, chunk 16: operations `1262 ≤ k < 1276` take mark 16 to mark 17. -/
theorem stdChunk16 :
    chunkOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) 1262 1276 stdS16 stdS17 = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
