module

public import Proof.Rom.LoadLaw.LawFacts
public import Proof.Rom.LoadLaw.Check.Std.Prefix
public import Proof.Rom.LoadLaw.Check.Std.Chunk00
public import Proof.Rom.LoadLaw.Check.Std.Chunk01
public import Proof.Rom.LoadLaw.Check.Std.Chunk02
public import Proof.Rom.LoadLaw.Check.Std.Chunk03
public import Proof.Rom.LoadLaw.Check.Std.Chunk04
public import Proof.Rom.LoadLaw.Check.Std.Chunk05
public import Proof.Rom.LoadLaw.Check.Std.Chunk06
public import Proof.Rom.LoadLaw.Check.Std.Chunk07
public import Proof.Rom.LoadLaw.Check.Std.Chunk08
public import Proof.Rom.LoadLaw.Check.Std.Chunk09
public import Proof.Rom.LoadLaw.Check.Std.Chunk10
public import Proof.Rom.LoadLaw.Check.Std.Chunk11
public import Proof.Rom.LoadLaw.Check.Std.Chunk12
public import Proof.Rom.LoadLaw.Check.Std.Chunk13
public import Proof.Rom.LoadLaw.Check.Std.Chunk14
public import Proof.Rom.LoadLaw.Check.Std.Chunk15
public import Proof.Rom.LoadLaw.Check.Std.Chunk16
public import Proof.Rom.LoadLaw.Check.Std.Chunk17

@[expose] public section

/-!
# The standard certificate passes the checker

The standard profile: `b = 20`, `N = 348,900`, `z = 5/2`; `scripts/law/certs/std_348900.json`: 1 `θ`, 29 windows, 57
`kmax`, 1800 cells, 94 intervals; the law pipeline has 1,286 operations in 18 chunks.

`check stdStatement stdCert = true` is assembled from separate kernel checks (`decide +kernel`), with no monolithic
evaluation: `Proof/Rom/LoadLaw/Check/Std/Prefix.lean` (everything but the law's chunks) and one file per chunk of
the law pipeline (`Proof/Rom/LoadLaw/Check/Std/ChunkNN.lean`).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Every chunk of the standard law. -/
theorem stdChunks_ok :
    chunksOk (lawEnv stdStatement) (lawOps stdStatement stdWindows stdKmax) stdMarks = true := by
  unfold stdMarks
  simp only [chunksOk_cons_cons, chunksOk_singleton, stdChunk00, stdChunk01, stdChunk02, stdChunk03, stdChunk04,
    stdChunk05, stdChunk06, stdChunk07, stdChunk08, stdChunk09, stdChunk10, stdChunk11, stdChunk12, stdChunk13,
    stdChunk14, stdChunk15, stdChunk16, stdChunk17, Bool.and_self]

/-- The standard law passes `lawOk`. -/
theorem stdLaw_ok : lawOk stdStatement stdLaw stdAtoms stdT1 = true :=
  lawOk_eq_true stdLawPrefix_ok stdChunks_ok

/-- The standard certificate passes the checker. -/
theorem stdCert_ok : check stdStatement stdCert = true :=
  check_eq_true stdStatement_ok stdPUp_ok stdTau_ok stdLaw_ok (by decide) stdCells_ok stdIvs_ok

end leanSphincs.Rom.LoadLaw
