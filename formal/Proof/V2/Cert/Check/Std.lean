module

public import Proof.V2.Cert.Data.Std

@[expose] public section

/-!
# The standard certificate passes the checker

The standard profile: `b = 20`, `N = 340,000`, `z = 5/2`; PHASE2-v3 §0: 49 `θ`s, 57 `kmax`, 55 cells, 7 intervals,
4.1 KB.

`check stdStatement stdCert = true` (PHASE2-v2 §7.1: `decide +kernel` once the data and `lawOk` exist). A leaf in
this slice.
-/

namespace leanSphincs.V2.Cert

/-- The standard certificate passes the checker. -/
theorem stdCert_ok : check stdStatement stdCert = true := by
  sorry

end leanSphincs.V2.Cert
