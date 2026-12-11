module

public import Proof.Rom.LoadLaw.Data.Std

@[expose] public section

/-!
# The standard certificate: everything but the law's chunks

`stdStatement_matches`: the Lean statement `stdStatement` carries the parameters of the JSON certificate
(`scripts/law/certs/std_340000.json`) from which the data was generated. Then the kernel checks (`decide +kernel`)
of the parts of `check stdStatement stdCert` other than the chunks of the law pipeline: `lawPrefixOk` (coefficients,
the Chernoff walk and `Q_low`, the window and `kmax` hints against their stop rules, `T₁`, the first and last
marks), `p_up < 1` and its echo, the cells, and the interval checks. `Proof/Rom/LoadLaw/Check/Std.lean` assembles
them with the chunks.
-/

namespace leanSphincs.Rom.LoadLaw

/-- The standard statement has the parameters of the certificate's JSON statement. -/
theorem stdStatement_matches :
    stdStatement.b = 20 ∧ stdStatement.N = 340000 ∧ stdStatement.Nsig = 340064 ∧ stdStatement.z = (5, 2) ∧
    stdStatement.dP = 1458 ∧ stdStatement.G = 10 ∧ stdStatement.RL = 2 ∧ stdStatement.RX = 4 ∧
    stdStatement.GF = 14 ∧ stdStatement.RH = 13 ∧ stdStatement.J = [4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1] ∧
    stdStatement.isplit = 4 ∧ stdStatement.gammaNum = 65 ∧ stdStatement.gammaDen = 64 ∧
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

/-- The interval checks, standard profile. -/
theorem stdIvs_ok : intervalsOk stdStatement.G stdCells (pUp stdStatement) stdT1 stdIvs = true := by
  decide +kernel

end leanSphincs.Rom.LoadLaw
