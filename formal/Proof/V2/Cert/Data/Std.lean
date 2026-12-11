module

public import Proof.V2.Cert.Defs
public import Proof.V2.Cert.Data.Std.Hints
public import Proof.V2.Cert.Data.Std.State00
public import Proof.V2.Cert.Data.Std.State01
public import Proof.V2.Cert.Data.Std.State02
public import Proof.V2.Cert.Data.Std.State03
public import Proof.V2.Cert.Data.Std.State04
public import Proof.V2.Cert.Data.Std.State05
public import Proof.V2.Cert.Data.Std.State06
public import Proof.V2.Cert.Data.Std.State07
public import Proof.V2.Cert.Data.Std.State08
public import Proof.V2.Cert.Data.Std.State09
public import Proof.V2.Cert.Data.Std.State10
public import Proof.V2.Cert.Data.Std.State11
public import Proof.V2.Cert.Data.Std.State12
public import Proof.V2.Cert.Data.Std.State13

@[expose] public section

/-!
# The standard certificate data

The standard profile: `b = 20`, `N = 340,000`, `z = 5/2`; `std_340000_v4.json`: 1 `θ`s, 29 windows, 57 `kmax`, 54
cells, 7 intervals. The law pipeline has 1,246 operations (4,726,324 units), cut into 13 chunks by 14 marks; the
states at the marks are in `Data/Std/StateNN.lean`.

Untrusted data (PHASE2-v2 §4.3, PHASE2-v3 §4.3, PHASE2-v4 §1), generated from the saved JSON certificate and the law
states of `rig/law.py` by the certificate exporter. The atoms are the final law: the state at the last mark.
-/

namespace leanSphincs.V2.Cert

/-- The marks of the standard law: (operation index, state). -/
noncomputable def stdMarks : List (ℕ × LawState) :=
  [(0, stdS00),
    (324, stdS01),
    (551, stdS02),
    (700, stdS03),
    (1035, stdS04),
    (1082, stdS05),
    (1104, stdS06),
    (1129, stdS07),
    (1144, stdS08),
    (1163, stdS09),
    (1188, stdS10),
    (1211, stdS11),
    (1241, stdS12),
    (1246, stdS13)]

/-- The standard law data. -/
noncomputable def stdLaw : LawData := ⟨stdThetas, stdWindows, stdKmax, stdMarks⟩

/-- The standard atoms: the final law (the state at the last mark), positions at scale `2^128`. -/
noncomputable def stdAtoms : List (ℕ × ℕ) := atomsOf stdStatement.G stdS13.X

/-- The standard certificate. -/
noncomputable def stdCert : Certificate := ⟨stdLaw, stdAtoms, stdTau, stdT1, stdCells, stdIvs⟩

end leanSphincs.V2.Cert
