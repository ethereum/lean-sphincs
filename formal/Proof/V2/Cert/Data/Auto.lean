module

public import Proof.V2.Cert.Defs

@[expose] public section

/-!
# The automated certificate data

The automated profile: `b = 28`, `N = 32,610,000`, `z = 3`; PHASE2-v3 §0 (`certs/auto_32610000_v3.json`): 114 `θ`s,
56 `kmax`, 20 cells, 3 intervals, 3.5 KB.

Untrusted data (PHASE2-v2 §4.3, PHASE2-v3 §4.3), generated from the saved JSON certificate. **A placeholder in this
slice**: the data is written by the certificate export of a later slice.
-/

namespace leanSphincs.V2.Cert

/-- The automated certificate (placeholder). -/
def autoCert : Certificate := sorry

end leanSphincs.V2.Cert
