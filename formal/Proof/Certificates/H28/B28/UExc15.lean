module

public import Proof.Certificates.H28.B28.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h28_b28_15_c0 : checkHingeCells 160 28 28 17 10 0 envExc_h28_b28 (excTabs_h28_b28_15.getD 0 ⟨0, []⟩) 0 7 = true := by decide +kernel
theorem excTabs_h28_b28_15_ok : excTabs_h28_b28_15.all (checkHingeTable 160 28 28 17 10 0 envExc_h28_b28) = true :=
  hingeTables_one_of_cells 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    excTabs_h28_b28_15_c0

end leanSphincs.Security.Unified
