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
public import Proof.Rom.LoadLaw.Check.Auto.Chunk17
public import Proof.Rom.LoadLaw.Check.Auto.Chunk18
public import Proof.Rom.LoadLaw.Check.Auto.Chunk19
public import Proof.Rom.LoadLaw.Check.Auto.Chunk20
public import Proof.Rom.LoadLaw.Check.Auto.Chunk21
public import Proof.Rom.LoadLaw.Check.Auto.Chunk22
public import Proof.Rom.LoadLaw.Check.Auto.Chunk23
public import Proof.Rom.LoadLaw.Check.Auto.Chunk24
public import Proof.Rom.LoadLaw.Check.Auto.Chunk25
public import Proof.Rom.LoadLaw.Check.Auto.Chunk26

@[expose] public section

/-!
# The automated certificate passes the checker

The automated profile: `b = 28`, `N = 34,845,500`, `z = 3`; `scripts/law/certs/auto_34845500.json`: 1 `θ`, 29
windows, 57 `kmax`, 4017 cells, 28 intervals; the law pipeline has 2,349 operations in 27 chunks.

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
    autoChunk13, autoChunk14, autoChunk15, autoChunk16, autoChunk17, autoChunk18, autoChunk19, autoChunk20,
    autoChunk21, autoChunk22, autoChunk23, autoChunk24, autoChunk25, autoChunk26, Bool.and_self]

/-- The automated law passes `lawOk`. -/
theorem autoLaw_ok : lawOk autoStatement autoLaw autoAtoms autoT1 = true :=
  lawOk_eq_true autoLawPrefix_ok autoChunks_ok

/-- The automated certificate passes the checker. -/
theorem autoCert_ok : check autoStatement autoCert = true :=
  check_eq_true autoStatement_ok autoPUp_ok autoTau_ok autoLaw_ok (by decide) autoCells_ok autoIvs_ok

end leanSphincs.Rom.LoadLaw
