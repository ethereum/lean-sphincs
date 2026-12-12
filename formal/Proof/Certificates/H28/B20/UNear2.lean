module

public import Proof.Certificates.H28.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nearTabs_h28_b20_2_c0 : checkHingeCells 160 28 20 17 10 1 envExc_h28_b20 (nearTabs_h28_b20_2.getD 0 ⟨0, []⟩) 0 10 = true := by decide +kernel
theorem nearTabs_h28_b20_2_ok : nearTabs_h28_b20_2.all (checkHingeTable 160 28 20 17 10 1 envExc_h28_b20) = true :=
  hingeTables_one_of_cells 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    nearTabs_h28_b20_2_c0

end leanSphincs.Security.Unified
