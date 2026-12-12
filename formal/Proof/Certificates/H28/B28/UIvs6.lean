module

public import Proof.Certificates.H28.B28.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h28_b28_12_ok : intervals_h28_b28_12.all (checkInterval 160 40 28 28 17 10 6930000 envExc_h28_b28 envDelta_h28_b28 excTabs_h28_b28 nearTabs_h28_b28 p1Tabs_h28_b28 deltaCands_h28_b28) = true := by decide +kernel
theorem intervals_h28_b28_13_ok : intervals_h28_b28_13.all (checkInterval 160 40 28 28 17 10 6930000 envExc_h28_b28 envDelta_h28_b28 excTabs_h28_b28 nearTabs_h28_b28 p1Tabs_h28_b28 deltaCands_h28_b28) = true := by decide +kernel

end leanSphincs.Security.Unified
