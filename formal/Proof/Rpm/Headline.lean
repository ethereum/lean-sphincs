module

public import Proof.Rpm.Security

@[expose] public section

/-! The claim in the random-permutation model, for a key `P`: `stronglyUnforgeableRpm_of` gives the form at the
adversary's own count, with bounds on every path (`StronglyUnforgeableOnPaths`), from the random-oracle
theorems (`SecurityBits`). The headline theorems of `Statements/Security.lean` follow from it
(`Proof/Rpm/Keys.lean`, `Proof/Transfer/CountingModes.lean`). -/

namespace leanSphincs

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

/-- `StronglyUnforgeableOnPaths` for the scheme over the permutation: an adversary that makes at most `q`
calls of `π` and `π⁻¹` and `signatureLimit` signing requests forges with probability at most
`(q + slack) · 2^-bits`. -/
def StronglyUnforgeableRpm (P : Params) (slack bits : ℕ) : Prop :=
  letI := P
  StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit slack bits

open Rpm.Cost in
/-- `SecurityBits` at `bits` bits, from 70 to 169, with the constant `slack` gives `StronglyUnforgeableRpm` with
the constant `slack + 1`, for a key whose honest parties make at most `2^70` permutation calls. -/
theorem stronglyUnforgeableRpm_of (P : Params) {slack bits : ℕ} (h : SecurityBits P bits slack)
    (hlow : 70 ≤ bits) (hhigh : 3 * bits + 2 ≤ 509)
    (hhonest : letI := P; keygenCost + signatureLimit * signCost + verifierCost ≤ 2 ^ 70) :
    StronglyUnforgeableRpm P (slack + 1) bits :=
  letI := P
  Rpm.stronglyUnforgeable_of_ownBits h hlow hhigh hhonest

end leanSphincs
