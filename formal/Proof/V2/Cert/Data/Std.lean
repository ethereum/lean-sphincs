module

public import Proof.V2.Cert.Defs

@[expose] public section

/-!
# The standard certificate data

The standard profile: `b = 20`, `N = 340,000`, `z = 5/2`; PHASE2-v3 §0 (`certs/std_340000_v3.json`): 49 `θ`s,
57 `kmax`, 55 cells, 7 intervals, 4.1 KB.

Untrusted data (PHASE2-v2 §4.3, PHASE2-v3 §4.3), generated from the saved JSON certificate. **A placeholder in this
slice**: the data is written by the certificate export of a later slice.
-/

namespace leanSphincs.V2.Cert

/-- The standard certificate (placeholder). -/
def stdCert : Certificate := sorry

end leanSphincs.V2.Cert
