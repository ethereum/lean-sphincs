module

public import Proof.V2.Cert.Defs

@[expose] public section

/-!
# The standard certificate data

The standard profile: `b = 20`, `N = 340,000`; PHASE2-v2 §7.2: 49 `θ`s, 57 `kmax`, 74 cells, 5 intervals, 4.9 KB.

Untrusted data (PHASE2-v2 §4.3), generated from the saved JSON certificate. **A placeholder in this slice**: the
data is written by the certificate export of a later slice.
-/

namespace leanSphincs.V2.Cert

/-- The standard certificate (placeholder). -/
def stdCert : Certificate := sorry

end leanSphincs.V2.Cert
