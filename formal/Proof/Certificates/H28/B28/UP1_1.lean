module

public import Proof.Certificates.H28.B28.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p1Tabs_h28_b28_1_c0 : checkHingeCells 160 28 28 17 10 0 envExc_h28_b28 (p1Tabs_h28_b28_1.getD 0 ⟨0, []⟩) 0 7 = true := by decide +kernel
theorem p1Tabs_h28_b28_1_ok : p1Tabs_h28_b28_1.all (checkHingeTable 160 28 28 17 10 0 envExc_h28_b28) = true :=
  hingeTables_one_of_cells 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    p1Tabs_h28_b28_1_c0

end leanSphincs.Security.Unified
