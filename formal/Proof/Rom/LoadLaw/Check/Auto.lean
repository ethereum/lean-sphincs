module

public import Proof.Rom.LoadLaw.LawFacts
public import Proof.Rom.LoadLaw.Check.Auto.Prefix
public import Proof.Rom.LoadLaw.Check.Auto.Chunk00
public import Proof.Rom.LoadLaw.Check.Auto.Chunk01
public import Proof.Rom.LoadLaw.Check.Auto.Chunk02
public import Proof.Rom.LoadLaw.Check.Auto.Chunk03
public import Proof.Rom.LoadLaw.Check.Auto.Chunk04
public import Proof.Rom.LoadLaw.Check.Auto.Chunk05
public import Proof.Rom.LoadLaw.Check.Auto.Chunk06
public import Proof.Rom.LoadLaw.Check.Auto.Chunk07
public import Proof.Rom.LoadLaw.Check.Auto.Chunk08
public import Proof.Rom.LoadLaw.Check.Auto.Chunk09
public import Proof.Rom.LoadLaw.Check.Auto.Chunk10
public import Proof.Rom.LoadLaw.Check.Auto.Chunk11
public import Proof.Rom.LoadLaw.Check.Auto.Chunk12
public import Proof.Rom.LoadLaw.Check.Auto.Chunk13
public import Proof.Rom.LoadLaw.Check.Auto.Chunk14
public import Proof.Rom.LoadLaw.Check.Auto.Chunk15
public import Proof.Rom.LoadLaw.Check.Auto.Chunk16

@[expose] public section

/-!
# The automated certificate passes the checker

The automated profile: `b = 28`, `N = 32,610,000`, `z = 3`; `scripts/law/certs/auto_32610000.json`: 2 `θ`s, 29
windows, 56 `kmax`, 20 cells, 3 intervals; the law pipeline has 2,252 operations in 17 chunks.

`check autoStatement autoCert = true` is assembled from separate kernel checks (`decide +kernel`), with no
monolithic evaluation: `Proof/Rom/LoadLaw/Check/Auto/Prefix.lean` (everything but the law's chunks) and one file per
chunk of the law pipeline (`Proof/Rom/LoadLaw/Check/Auto/ChunkNN.lean`).
-/

namespace leanSphincs.Rom.LoadLaw

/-- Every chunk of the automated law. -/
theorem autoChunks_ok :
    chunksOk (lawEnv autoStatement) (lawOps autoStatement autoWindows autoKmax) autoMarks = true := by
  unfold autoMarks
  simp only [chunksOk_cons_cons, chunksOk_singleton, autoChunk00, autoChunk01, autoChunk02, autoChunk03, autoChunk04,
    autoChunk05, autoChunk06, autoChunk07, autoChunk08, autoChunk09, autoChunk10, autoChunk11, autoChunk12,
    autoChunk13, autoChunk14, autoChunk15, autoChunk16, Bool.and_self]

/-- The automated law passes `lawOk`. -/
theorem autoLaw_ok : lawOk autoStatement autoLaw autoAtoms autoT1 = true :=
  lawOk_eq_true autoLawPrefix_ok autoChunks_ok

/-- The automated certificate passes the checker. -/
theorem autoCert_ok : check autoStatement autoCert = true :=
  check_eq_true autoStatement_ok autoPUp_ok autoTau_ok autoLaw_ok (by decide) autoCells_ok autoIvs_ok

end leanSphincs.Rom.LoadLaw
