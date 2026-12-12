module

public import Proof.Rom.LoadLaw.Data.Std
public import Proof.Rom.LoadLaw.Check.Std.Ivs00
public import Proof.Rom.LoadLaw.Check.Std.Ivs01
public import Proof.Rom.LoadLaw.Check.Std.Ivs02
public import Proof.Rom.LoadLaw.Check.Std.Ivs03
public import Proof.Rom.LoadLaw.Check.Std.Ivs04
public import Proof.Rom.LoadLaw.Check.Std.Ivs05
public import Proof.Rom.LoadLaw.Check.Std.Ivs06
public import Proof.Rom.LoadLaw.Check.Std.Ivs07
public import Proof.Rom.LoadLaw.Check.Std.Ivs08
public import Proof.Rom.LoadLaw.Check.Std.Ivs09
public import Proof.Rom.LoadLaw.Check.Std.Ivs10
public import Proof.Rom.LoadLaw.Check.Std.Ivs11
public import Proof.Rom.LoadLaw.Check.Std.Ivs12
public import Proof.Rom.LoadLaw.Check.Std.Ivs13
public import Proof.Rom.LoadLaw.Check.Std.Ivs14
public import Proof.Rom.LoadLaw.Check.Std.Ivs15
public import Proof.Rom.LoadLaw.Check.Std.Ivs16
public import Proof.Rom.LoadLaw.Check.Std.Ivs17
public import Proof.Rom.LoadLaw.Check.Std.Ivs18

@[expose] public section

/-!
# The standard certificate: everything but the law's chunks

`stdStatement_matches`: the Lean statement `stdStatement` carries the parameters of the JSON certificate
(`scripts/law/certs/std_348900.json`) from which the data was generated. Then the kernel checks (`decide +kernel`)
of the parts of `check stdStatement stdCert` other than the chunks of the law pipeline: `lawPrefixOk` (coefficients,
the Chernoff walk and `Q_low`, the window and `kmax` hints against their stop rules, `T₁`, the first and last
marks), `p_up < 1` and its echo, the cells, and the interval checks: their endpoint conditions here, the walk over
the intervals in 19 blocks (`Proof/Rom/LoadLaw/Check/Std/IvsNN.lean`). `Proof/Rom/LoadLaw/Check/Std.lean` assembles
them with the chunks.
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard statement has the parameters of the certificate's JSON statement. -/
theorem stdStatement_matches :
    stdStatement.b = 20 ∧ stdStatement.N = 348900 ∧ stdStatement.Nsig = 348964 ∧ stdStatement.z = (5, 2) ∧
    stdStatement.dP = 1477 ∧ stdStatement.G = 10 ∧ stdStatement.RL = 2 ∧ stdStatement.RX = 4 ∧
    stdStatement.GF = 14 ∧ stdStatement.RH = 13 ∧ stdStatement.J = [4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1] ∧
    stdStatement.isplit = 4 ∧ stdStatement.gammaNum = 1025 ∧ stdStatement.gammaDen = 1024 ∧
    stdStatement.ptiny = (1, 100000000000000000000) ∧ stdStatement.muMin = (1, 1000000000000000) ∧
    stdStatement.lowTail = (1, 100000000000000000000) := by
  decide

/-- The standard law, all but the chunks. -/
theorem stdLawPrefix_ok : lawPrefixOk stdStatement stdLaw stdAtoms stdT1 = true := by
  decide +kernel

/-- `p_up < 1` and the Robbins precondition, standard profile. -/
theorem stdPUp_ok : pUpOk stdStatement = true := by
  decide +kernel

/-- The certificate's `tau` is `p_up`, standard profile. -/
theorem stdTau_ok : stdTau = pUp stdStatement := by
  decide +kernel

/-- The cells dominate the atoms, standard profile. -/
theorem stdCells_ok : cellsDominate stdStatement.G stdAtoms stdCells = true := by
  decide +kernel

/-- The endpoint conditions of the interval checks and `mPos` at every cell top, standard profile. -/
theorem stdIvsFrame_ok : ivsFrameOk stdStatement.G stdCells stdIvs = true := by
  rw [← ivsFrameOkR_eq]
  decide +kernel

/-- The standard endpoints: the blocks of `Check/Std/IvsNN.lean`, joined at their shared end points. -/
theorem stdIvs_blocks :
    stdIvs = ivsJoin [stdIvsBlock00, stdIvsBlock01, stdIvsBlock02, stdIvsBlock03, stdIvsBlock04, stdIvsBlock05,
      stdIvsBlock06, stdIvsBlock07, stdIvsBlock08, stdIvsBlock09, stdIvsBlock10, stdIvsBlock11, stdIvsBlock12,
      stdIvsBlock13, stdIvsBlock14, stdIvsBlock15, stdIvsBlock16, stdIvsBlock17, stdIvsBlock18] := by
  decide +kernel

/-- The interval checks, standard profile: the endpoint conditions and the walk over the blocks. -/
theorem stdIvs_ok : intervalsOk stdStatement.G stdCells (pUp stdStatement) stdT1 stdIvs = true := by
  rw [intervalsOk_eq_frame, stdIvsFrame_ok, Bool.true_and, ← stdTau_ok, stdIvs_blocks,
    intervalsWalk_ivsJoin _ _ _ _ _ (by decide +kernel)]
  simp only [List.all_cons, List.all_nil, stdIvsBlock00_ok, stdIvsBlock01_ok, stdIvsBlock02_ok, stdIvsBlock03_ok,
    stdIvsBlock04_ok, stdIvsBlock05_ok, stdIvsBlock06_ok, stdIvsBlock07_ok, stdIvsBlock08_ok, stdIvsBlock09_ok,
    stdIvsBlock10_ok, stdIvsBlock11_ok, stdIvsBlock12_ok, stdIvsBlock13_ok, stdIvsBlock14_ok, stdIvsBlock15_ok,
    stdIvsBlock16_ok, stdIvsBlock17_ok, stdIvsBlock18_ok, Bool.and_true]

end leanSphincs.Rom.LoadLaw
