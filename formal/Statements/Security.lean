module

public import Proof.Rpm.Keys
public import Proof.Spec.Main
public import Proof.Transfer.CountingModes

@[expose] public section

/-!
# leanSphincs: the security theorems

The scheme (`Scheme/Spec.lean`): 18-byte hash values, a hypertree of three layers of heights 22, 6
and 6, WOTS+C with 36 chains of length 16 and target sum 340, FORS with 18 trees of height 9. The
standard profile keeps `2^9` leaves of the top layer, the automated profile all `2^22`.

The model (`Model/RandomPermutationModel.lean`): Keccak-f[1600] is a uniformly random permutation `π`
that every party queries, the adversary in both directions. Keccak-256 and SHAKE256 are sponges over
`π`, and the scheme runs over `π`.

The statement (`Model/SufCma.lean`): the game counts the work of a run by kind, and a counting mode
says which kinds are charged to the adversary. The theorems are in the mode `{direct}`: an adversary
that makes at most `N` signing requests and itself at most `q ≥ 1` calls of `π` and `π⁻¹`, each with
probability one, forges with probability at most `(q + slack) · 2^-143`. The slack, `2^42` or `2^51`,
covers the work of the honest parties, which this mode does not charge to `q`: key generation, the
verification, and `N` signatures, each at the calls of a signature whose searches end early (at most
5,556,176 for the standard profile and 1,361,874 for the automated profile; the worst case of a
signature is about `2^34` calls, `Statements/Costs.lean`). The runs in which a search of the signer
goes on for longer have probability at most `2^-143` in all, which the slack covers. The same bound
holds in every mode that charges more kinds (`StronglyUnforgeable.mono_mode`).

Without slack (`noSlackStandardUsers`, `noSlackAutomatedUsers`): in the mode `{sign, direct, verifier}`
a signing request is charged to `q` as one unit of work, next to the adversary's calls and those of
the verification of its output. An adversary of work `q` then makes at most `q` signing requests, so
the signatures cost the slack `q · 5,556,176` (`q · 1,361,874`) in place of `N` times that number,
and the bound is `(q · 5,556,177 + 284,532) · 2^-143` for the standard profile and
`(q · 1,361,875 + 2,315,257,701) · 2^-143` for the automated profile, where the constant is key
generation, the verification and two. For `q ≥ 1` that is at most `q · 2^-120` and `q · 2^-111`: 120
and 111 bits without slack. The automated profile has fewer bits because its key generation makes
about `2^31` calls, which this mode does not charge to `q`.

Obligation: the scheme is stateless, so the application must stop a key after `N` signatures.

Not covered: several keys; quantum adversaries; messages of other than 36 bytes; a signer other than
the deterministic one of `Scheme/Spec.lean`; a seed that is not uniformly random; the link between
this model and an implementation.
-/

namespace leanSphincs

open Model

/-- The standard profile has 143 bits of security: an adversary making `q` calls of `π` and `π⁻¹`
and at most 715,800 signing requests forges with probability at most `(q + 2^42) · 2^-143`. -/
theorem standardUsers :
    StronglyUnforgeable (Spec.scheme .standard) 715_800 {.direct} (2 ^ 42) 143 :=
  have onPaths : StronglyUnforgeableOnPaths (Spec.scheme .standard) 715_800 (2 ^ 42) 143 :=
    Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers
  stronglyUnforgeable_of_onPaths onPaths _ (by simp)

/-- The automated profile has 143 bits of security: an adversary making `q` calls of `π` and `π⁻¹`
and at most 1,480,000,000 signing requests forges with probability at most `(q + 2^51) · 2^-143`. -/
theorem automatedUsers :
    StronglyUnforgeable (Spec.scheme .automated) 1_480_000_000 {.direct} (2 ^ 51) 143 :=
  have onPaths : StronglyUnforgeableOnPaths (Spec.scheme .automated) 1_480_000_000 (2 ^ 51) 143 :=
    Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers
  stronglyUnforgeable_of_onPaths onPaths _ (by simp)

/-- The standard profile has 120 bits of security without slack when a signing request counts as
work: an adversary that makes at most 715,800 signing requests and whose calls of `π` and `π⁻¹`,
signing requests and calls of the verification of its output are at most `q` in all forges with
probability at most `q · 2^-120`. -/
theorem noSlackStandardUsers :
    StronglyUnforgeable (Spec.scheme .standard) 715_800 {.sign, .direct, .verifier} 0 120 :=
  -- `1 + 5,556,176 + 284,532 ≤ 2^23`, and `120 + 23 = 143`
  stronglyUnforgeable_of_onPaths_requests (bits := 120) (loss := 23)
    (fun n hn ↦ Spec.stronglyUnforgeable_of_rpm_requests .standard (Rpm.standardUsers_requests n hn))
    (by norm_num) _ (by simp) (by simp)

/-- The automated profile has 111 bits of security without slack when a signing request counts as
work: an adversary that makes at most 1,480,000,000 signing requests and whose calls of `π` and
`π⁻¹`, signing requests and calls of the verification of its output are at most `q` in all forges
with probability at most `q · 2^-111`. -/
theorem noSlackAutomatedUsers :
    StronglyUnforgeable (Spec.scheme .automated) 1_480_000_000 {.sign, .direct, .verifier} 0 111 :=
  -- `1 + 1,361,874 + 2,315,257,701 ≤ 2^32`, and `111 + 32 = 143`
  stronglyUnforgeable_of_onPaths_requests (bits := 111) (loss := 32)
    (fun n hn ↦ Spec.stronglyUnforgeable_of_rpm_requests .automated (Rpm.automatedUsers_requests n hn))
    (by norm_num) _ (by simp) (by simp)

end leanSphincs
