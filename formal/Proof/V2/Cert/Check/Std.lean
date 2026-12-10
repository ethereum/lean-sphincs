module

public import Proof.V2.Cert.Data.Std

@[expose] public section

/-!
# The standard certificate passes the checker

The standard profile: `b = 20`, `N = 340,000`; PHASE2-v2 §7.2: 49 `θ`s, 57 `kmax`, 74 cells, 5 intervals, 4.9 KB.

`check stdStatement stdCert = true` (PHASE2-v2 §7.1: `decide +kernel` once the data and `lawOk` exist). A leaf in
this slice.
-/

namespace leanSphincs.V2.Cert

/-- The standard certificate passes the checker. -/
theorem stdCert_ok : check stdStatement stdCert = true := by
  sorry

end leanSphincs.V2.Cert
