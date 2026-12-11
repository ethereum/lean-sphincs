module

public import Proof.V2.Cert.Defs
public import Proof.V2.Cert.Data.Auto.Hints
public import Proof.V2.Cert.Data.Auto.State00
public import Proof.V2.Cert.Data.Auto.State01
public import Proof.V2.Cert.Data.Auto.State02
public import Proof.V2.Cert.Data.Auto.State03
public import Proof.V2.Cert.Data.Auto.State04
public import Proof.V2.Cert.Data.Auto.State05
public import Proof.V2.Cert.Data.Auto.State06
public import Proof.V2.Cert.Data.Auto.State07
public import Proof.V2.Cert.Data.Auto.State08
public import Proof.V2.Cert.Data.Auto.State09
public import Proof.V2.Cert.Data.Auto.State10
public import Proof.V2.Cert.Data.Auto.State11
public import Proof.V2.Cert.Data.Auto.State12
public import Proof.V2.Cert.Data.Auto.State13
public import Proof.V2.Cert.Data.Auto.State14
public import Proof.V2.Cert.Data.Auto.State15
public import Proof.V2.Cert.Data.Auto.State16
public import Proof.V2.Cert.Data.Auto.State17

@[expose] public section

/-!
# The automated certificate data

The automated profile: `b = 28`, `N = 32,610,000`, `z = 3`; `auto_32610000_v4.json`: 2 `θ`s, 29 windows, 56 `kmax`,
20 cells, 3 intervals. The law pipeline has 2,252 operations (7,701,848 units), cut into 17 chunks by 18 marks; the
states at the marks are in `Data/Auto/StateNN.lean`.

Untrusted data (PHASE2-v2 §4.3, PHASE2-v3 §4.3, PHASE2-v4 §1), generated from the saved JSON certificate and the law
states of `rig/law.py` by the certificate exporter. The atoms are the final law: the state at the last mark.
-/

namespace leanSphincs.V2.Cert

/-- The marks of the automated law: (operation index, state). -/
noncomputable def autoMarks : List (ℕ × LawState) :=
  [(0, autoS00),
    (733, autoS01),
    (912, autoS02),
    (1056, autoS03),
    (1180, autoS04),
    (1291, autoS05),
    (1392, autoS06),
    (1486, autoS07),
    (1574, autoS08),
    (1660, autoS09),
    (2001, autoS10),
    (2092, autoS11),
    (2121, autoS12),
    (2149, autoS13),
    (2176, autoS14),
    (2206, autoS15),
    (2244, autoS16),
    (2252, autoS17)]

/-- The automated law data. -/
noncomputable def autoLaw : LawData := ⟨autoThetas, autoWindows, autoKmax, autoMarks⟩

/-- The automated atoms: the final law (the state at the last mark), positions at scale `2^128`. -/
noncomputable def autoAtoms : List (ℕ × ℕ) := atomsOf autoStatement.G autoS17.X

/-- The automated certificate. -/
noncomputable def autoCert : Certificate := ⟨autoLaw, autoAtoms, autoTau, autoT1, autoCells, autoIvs⟩

end leanSphincs.V2.Cert
