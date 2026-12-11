module

public import Proof.ScanSigner.Scan
public import Proof.Classification.Win
public import Proof.ScanSigner.Group

@[expose] public section

/-! The signing randomness is inhabited (`Randomness` is nonempty). -/

namespace leanSphincs.Security.ForsPotential

variable [Params]

instance : Nonempty Randomness := ⟨0⟩

end leanSphincs.Security.ForsPotential
