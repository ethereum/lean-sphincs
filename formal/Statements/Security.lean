module

public import Proof.Rpm.Keys
public import Proof.Spec.Main
public import Proof.Spec.VerifyAccept
public import Proof.Transfer.OneUser
public import Proof.Transfer.VerifierMode

@[expose] public section

/-!
# leanSPHINCS: the strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/SufCma.lean`) with up to `maxUsers` users: the game counts the work of a
run by kind, and a counting mode says which kinds are charged to the adversary. The theorems are for
one user, in the mode `{direct, verifier}`: the adversary's own calls of `π` and `π⁻¹` and the calls
of `π` of the final verification are charged; key generation and the signer are not.
-/

namespace leanSphincs

open Model

/-- The standard profile has 143 bits of security for one user in the counting mode
`{direct, verifier}`: for every adversary and every `q ≥ 1`, the probability that the adversary forges
with at most 340,000 signing requests and with at most `q` calls of `π` and `π⁻¹`, its own and those
of the final verification, is at most `q · 2^-143`. -/
theorem unforgeabilityStandardUsers :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (maxSignings := 340_000) (mode := {.direct, .verifier}) (securityBits := 143) :=
  Transfer.stronglyUnforgeable_one _ <|
    stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers)
      (Spec.verify_accept_calls .standard) le_rfl

/-- The automated profile has 143 bits of security for one user in the counting mode
`{direct, verifier}`: for every adversary and every `q ≥ 1`, the probability that the adversary forges
with at most 32,610,000 signing requests and with at most `q` calls of `π` and `π⁻¹`, its own and
those of the final verification, is at most `q · 2^-143`. -/
theorem unforgeabilityAutomatedUsers :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (maxSignings := 32_610_000) (mode := {.direct, .verifier}) (securityBits := 143) :=
  Transfer.stronglyUnforgeable_one _ <|
    stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers)
      (Spec.verify_accept_calls .automated) le_rfl

end leanSphincs
