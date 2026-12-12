module

public import Proof.Certificates.H28.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p1Tabs_h28_b20_3_c0 : checkHingeCells 160 28 20 17 10 0 envExc_h28_b20 (p1Tabs_h28_b20_3.getD 0 ⟨0, []⟩) 0 10 = true := by decide +kernel
theorem p1Tabs_h28_b20_3_ok : p1Tabs_h28_b20_3.all (checkHingeTable 160 28 20 17 10 0 envExc_h28_b20) = true :=
  hingeTables_one_of_cells 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    p1Tabs_h28_b20_3_c0

end leanSphincs.Security.Unified
