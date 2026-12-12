module

public import Proof.Rom.LoadLaw.Data.Auto
public import Proof.Rom.LoadLaw.Check.Auto.Ivs00
public import Proof.Rom.LoadLaw.Check.Auto.Ivs01
public import Proof.Rom.LoadLaw.Check.Auto.Ivs02
public import Proof.Rom.LoadLaw.Check.Auto.Ivs03
public import Proof.Rom.LoadLaw.Check.Auto.Ivs04
public import Proof.Rom.LoadLaw.Check.Auto.Ivs05
public import Proof.Rom.LoadLaw.Check.Auto.Ivs06
public import Proof.Rom.LoadLaw.Check.Auto.Ivs07
public import Proof.Rom.LoadLaw.Check.Auto.Ivs08
public import Proof.Rom.LoadLaw.Check.Auto.Ivs09
public import Proof.Rom.LoadLaw.Check.Auto.Ivs10
public import Proof.Rom.LoadLaw.Check.Auto.Ivs11
public import Proof.Rom.LoadLaw.Check.Auto.Ivs12
public import Proof.Rom.LoadLaw.Check.Auto.Ivs13

@[expose] public section

/-!
# The automated certificate: everything but the law's chunks

`autoStatement_matches`: the Lean statement `autoStatement` carries the parameters of the JSON certificate
(`scripts/law/certs/auto_34845500.json`) from which the data was generated. Then the kernel checks
(`decide +kernel`) of the parts of `check autoStatement autoCert` other than the chunks of the law pipeline:
`lawPrefixOk` (coefficients, the Chernoff walk and `Q_low`, the window and `kmax` hints against their stop rules,
`T₁`, the first and last marks), `p_up < 1` and its echo, the cells, and the interval checks: their endpoint
conditions here, the walk over the intervals in 14 blocks (`Proof/Rom/LoadLaw/Check/Auto/IvsNN.lean`).
`Proof/Rom/LoadLaw/Check/Auto.lean` assembles them with the chunks.
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated statement has the parameters of the certificate's JSON statement. -/
theorem autoStatement_matches :
    autoStatement.b = 28 ∧ autoStatement.N = 34845500 ∧ autoStatement.Nsig = 34845564 ∧ autoStatement.z = (3, 1) ∧
    autoStatement.dP = 17710 ∧ autoStatement.G = 11 ∧ autoStatement.RL = 2 ∧ autoStatement.RX = 4 ∧
    autoStatement.GF = 13 ∧ autoStatement.RH = 13 ∧ autoStatement.J = [4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1] ∧
    autoStatement.isplit = 4 ∧ autoStatement.gammaNum = 257 ∧ autoStatement.gammaDen = 256 ∧
    autoStatement.ptiny = (1, 100000000000000000000) ∧ autoStatement.muMin = (1, 1000000000000000) ∧
    autoStatement.lowTail = (1, 100000000000000000000) := by
  decide

/-- The automated law, all but the chunks. -/
theorem autoLawPrefix_ok : lawPrefixOk autoStatement autoLaw autoAtoms autoT1 = true := by
  decide +kernel

/-- `p_up < 1` and the Robbins precondition, automated profile. -/
theorem autoPUp_ok : pUpOk autoStatement = true := by
  decide +kernel

/-- The certificate's `tau` is `p_up`, automated profile. -/
theorem autoTau_ok : autoTau = pUp autoStatement := by
  decide +kernel

/-- The cells dominate the atoms, automated profile. -/
theorem autoCells_ok : cellsDominate autoStatement.G autoAtoms autoCells = true := by
  decide +kernel

/-- The endpoint conditions of the interval checks and `mPos` at every cell top, automated profile. -/
theorem autoIvsFrame_ok : ivsFrameOk autoStatement.G autoCells autoIvs = true := by
  rw [← ivsFrameOkR_eq]
  decide +kernel

/-- The automated endpoints: the blocks of `Check/Auto/IvsNN.lean`, joined at their shared end points. -/
theorem autoIvs_blocks :
    autoIvs = ivsJoin [autoIvsBlock00, autoIvsBlock01, autoIvsBlock02, autoIvsBlock03, autoIvsBlock04, autoIvsBlock05,
      autoIvsBlock06, autoIvsBlock07, autoIvsBlock08, autoIvsBlock09, autoIvsBlock10, autoIvsBlock11, autoIvsBlock12,
      autoIvsBlock13] := by
  decide +kernel

/-- The interval checks, automated profile: the endpoint conditions and the walk over the blocks. -/
theorem autoIvs_ok : intervalsOk autoStatement.G autoCells (pUp autoStatement) autoT1 autoIvs = true := by
  rw [intervalsOk_eq_frame, autoIvsFrame_ok, Bool.true_and, ← autoTau_ok, autoIvs_blocks,
    intervalsWalk_ivsJoin _ _ _ _ _ (by decide +kernel)]
  simp only [List.all_cons, List.all_nil, autoIvsBlock00_ok, autoIvsBlock01_ok, autoIvsBlock02_ok, autoIvsBlock03_ok,
    autoIvsBlock04_ok, autoIvsBlock05_ok, autoIvsBlock06_ok, autoIvsBlock07_ok, autoIvsBlock08_ok, autoIvsBlock09_ok,
    autoIvsBlock10_ok, autoIvsBlock11_ok, autoIvsBlock12_ok, autoIvsBlock13_ok, Bool.and_true]

end leanSphincs.Rom.LoadLaw
