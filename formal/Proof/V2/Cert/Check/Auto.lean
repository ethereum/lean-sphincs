module

public import Proof.V2.Cert.Data.Auto

@[expose] public section

/-!
# The automated certificate passes the checker

The automated profile: `b = 28`, `N = 32,610,000`, `z = 3`; PHASE2-v3 §0: 114 `θ`s, 56 `kmax`, 20 cells, 3 intervals,
3.5 KB.

`check autoStatement autoCert = true` (PHASE2-v2 §7.1: `decide +kernel` once the data and `lawOk` exist). A leaf in
this slice.
-/

namespace leanSphincs.V2.Cert

/-- The automated certificate passes the checker. -/
theorem autoCert_ok : check autoStatement autoCert = true := by
  sorry

end leanSphincs.V2.Cert
