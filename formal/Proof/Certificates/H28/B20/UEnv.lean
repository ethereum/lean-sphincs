module

public import Proof.Certificates.H28.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem envExc_h28_b20_ok : checkPoisEnv 160 28 20 17 10 89600 envExc_h28_b20 = true := by decide +kernel
theorem envDelta_h28_b20_ok : checkPoisEnv 160 28 20 17 10 89600 envDelta_h28_b20 = true := by decide +kernel
theorem cover_h28_b20_ok : checkIntervalsCover 361721655239398469010226459513012779533283098624 1 intervals_h28_b20 = true := by decide +kernel

end leanSphincs.Security.Unified
