module

public import Proof.Rpm.Keys
public import Proof.Spec.Main
public import Proof.Spec.VerifyAccept
public import Proof.Transfer.OneUser
public import Proof.Transfer.VerifierMode
public import Proof.MultiUser.Main

@[expose] public section

/-!
# leanSPHINCS: the strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/SufCma.lean`) with up to `maxUsers` users: the game counts the work of a
run by kind, a counting mode says which kinds are charged to the adversary, and `maxSignings` caps
the signing requests for the user of the forgery.

The first two theorems are for one user, in the mode `{direct, verifier}`: the adversary's own calls of `π` and `π⁻¹`
and the calls of `π` of the final verification are charged; key generation and the signer are not.

The last two are for up to `2^10`, `2^20`, `2^30` and `2^40` users, in the mode `{direct, sign, verifier}`, which
charges the adversary's own calls, its signing requests (one unit each) and the final verification.  -/

namespace leanSphincs

open Model

/-- The standard profile has 143 bits of security for one user in the counting mode
`{direct, verifier}`: for every adversary and every `q ≥ 1`, the probability that the adversary forges
with at most 340,000 signing requests and with at most `q` calls of `π` and `π⁻¹`, its own and those
of the final verification, is at most `q · 2^-143`. -/
theorem unforgeabilityStandardUsers :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1)
      (maxSignings := 340_000)
      (countingMode := {.direct, .verifier})
      (securityBits := 143) :=
  Transfer.stronglyUnforgeable_one _ <|
    stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers)
      (Spec.verify_accept_calls .standard) le_rfl

/-- The automated profile has 143 bits of security for one user in the counting mode
`{direct, verifier}`: for every adversary and every `q ≥ 1`, the probability that the adversary forges
with at most 32,610,000 signing requests and with at most `q` calls of `π` and `π⁻¹`, its own and
those of the final verification, is at most `q · 2^-143`. -/
theorem unforgeabilityAutomatedUsers :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1)
      (maxSignings := 32_610_000)
      (countingMode := {.direct, .verifier})
      (securityBits := 143) :=
  Transfer.stronglyUnforgeable_one _ <|
    stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers)
      (Spec.verify_accept_calls .automated) le_rfl

/-- The standard profile has 138, 134, 130 and 126 bits of security for up to `2^10`, `2^20`,
`2^30` and `2^40` users in the counting mode `{direct, sign, verifier}`: for every number of users
up to the bound, every adversary and every `q ≥ 1`, the probability that the adversary forges for a
user to which it made at most 340,000 signing requests, with its own calls of `π` and `π⁻¹`, its
signing requests (for all users) and the calls of `π` of the final verification at most `q` in all,
is at most `q · 2^-bits`. -/
theorem multiUserUnforgeabilityStandardSignMode :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 10)
      (maxSignings := 340_000)
      (countingMode := {.direct, .sign, .verifier})
      (securityBits := 138) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 20)
      (maxSignings := 340_000)
      (countingMode := {.direct, .sign, .verifier})
      (securityBits := 134) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 30)
      (maxSignings := 340_000)
      (countingMode := {.direct, .sign, .verifier})
      (securityBits := 130) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40)
      (maxSignings := 340_000)
      (countingMode := {.direct, .sign, .verifier})
      (securityBits := 126) :=
  ⟨MultiUser.stronglyUnforgeable_standard_users10, MultiUser.stronglyUnforgeable_standard_users20,
    MultiUser.stronglyUnforgeable_standard_users30, MultiUser.stronglyUnforgeable_standard_users40⟩

/-- The automated profile has 139, 136, 133 and 130 bits of security for up to `2^10`, `2^20`,
`2^30` and `2^40` users in the counting mode `{direct, sign, verifier}`: for every number of users
up to the bound, every adversary and every `q ≥ 1`, the probability that the adversary forges for a
user to which it made at most 32,610,000 signing requests, with its own calls of `π` and `π⁻¹`, its
signing requests (for all users) and the calls of `π` of the final verification at most `q` in all,
is at most `q · 2^-bits`. -/
theorem multiUserUnforgeabilityAutomatedSignMode :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 10)
      (maxSignings := 32_610_000)
      (countingMode := {.direct, .sign, .verifier})
      (securityBits := 139) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 20)
      (maxSignings := 32_610_000)
      (countingMode := {.direct, .sign, .verifier})
      (securityBits := 136) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 30)
      (maxSignings := 32_610_000)
      (countingMode := {.direct, .sign, .verifier})
      (securityBits := 133) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40)
      (maxSignings := 32_610_000)
      (countingMode := {.direct, .sign, .verifier})
      (securityBits := 130) :=
  ⟨MultiUser.stronglyUnforgeable_automated_users10, MultiUser.stronglyUnforgeable_automated_users20,
    MultiUser.stronglyUnforgeable_automated_users30, MultiUser.stronglyUnforgeable_automated_users40⟩

end leanSphincs
