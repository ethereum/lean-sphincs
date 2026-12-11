module

public import Proof.Rom.LoadLaw.Data.Auto

@[expose] public section

/-!
# The automated certificate: everything but the law's chunks

`autoStatement_matches`: the Lean statement `autoStatement` carries the parameters of the JSON certificate
(`scripts/law/certs/auto_32610000.json`) from which the data was generated. Then the kernel checks
(`decide +kernel`) of the parts of `check autoStatement autoCert` other than the chunks of the law pipeline:
`lawPrefixOk` (coefficients, the Chernoff walk and `Q_low`, the window and `kmax` hints against their stop rules,
`T₁`, the first and last marks), `p_up < 1` and its echo, the cells, and the interval checks.
`Proof/Rom/LoadLaw/Check/Auto.lean` assembles them with the chunks.
-/

namespace leanSphincs.Rom.LoadLaw

/-- The automated statement has the parameters of the certificate's JSON statement. -/
theorem autoStatement_matches :
    autoStatement.b = 28 ∧ autoStatement.N = 32610000 ∧ autoStatement.Nsig = 32610064 ∧ autoStatement.z = (3, 1) ∧
    autoStatement.dP = 17132 ∧ autoStatement.G = 10 ∧ autoStatement.RL = 2 ∧ autoStatement.RX = 4 ∧
    autoStatement.GF = 14 ∧ autoStatement.RH = 13 ∧ autoStatement.J = [4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1] ∧
    autoStatement.isplit = 4 ∧ autoStatement.gammaNum = 65 ∧ autoStatement.gammaDen = 64 ∧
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

/-- The interval checks, automated profile. -/
theorem autoIvs_ok : intervalsOk autoStatement.G autoCells (pUp autoStatement) autoT1 autoIvs = true := by
  decide +kernel

end leanSphincs.Rom.LoadLaw
