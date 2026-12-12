module

public import Proof.Certificates.H28.B28.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem envExc_h28_b28_ok : checkPoisEnv 160 28 28 17 10 6930000 envExc_h28_b28 = true := by decide +kernel
theorem envDelta_h28_b28_ok : checkPoisEnv 160 28 28 17 10 6930000 envDelta_h28_b28 = true := by decide +kernel
theorem cover_h28_b28_ok : checkIntervalsCover 730750818665451459101842416358141509827966271487 1 intervals_h28_b28 = true := by decide +kernel

end leanSphincs.Security.Unified
