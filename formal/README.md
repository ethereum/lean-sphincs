# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of LeanSPHINCS. |
| [`Model/`](Model) | The random permutation model, what a signature scheme is, correctness, strong unforgeability with several users, the costs of the honest parties. |
| [`Scheme/`](Scheme) | The specification of leanSPHINCS, and the specs of Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

## Theorems

### Security and correctness

- `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` (`Statements/Security.lean`): proof of strong
  unforgeability (SUF-CMA) in the random permutation model, at 143 bits, for one user. The definition
  (`Model/SufCma.lean`) covers up to `maxUsers` users, each with its own key; the theorems are its case
  `maxUsers = 1`. See below for how the multi-user setting is modeled and for nuances on the bit-security notion.
- `multiUserUnforgeabilityStandardUsers` and `multiUserUnforgeabilityAutomatedUsers` (`Statements/Security.lean`):
  for every `k`, strong unforgeability for up to `2^k` users at `143 − k` bits, in a counting mode that also charges
  key generation and the signer (see below).
- `correctness` (`Statements/Correctness.lean`): for a seed and a message, the signer returns a valid signature, except
  with negligible probability.

### Performance

- `fixedCostsStandardUsers` and `fixedCostsAutomatedUsers` (`Statements/Costs.lean`): worst-case costs of key
  generation and of verification.
- `signingCostStandardUsers` and `signingCostAutomatedUsers` (`Statements/Costs.lean`): worst-case cost of
  signing a message that an adversary chooses, except with negligible probability.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Multi-user security

### The game

`Model/SufCma.lean` defines strong unforgeability (SUF-CMA) with several users, without corruption. With
`numUsers` users, the game samples a seed for each user and generates that user's key pair from it. The adversary
gets every public key. It can call the random permutation (`π` and `π⁻¹`, one permutation shared by all users) and
a signing oracle that takes a user and a message and answers with a signature of the message under that user's
secret key, or with nothing if the signer gives up. At the end it outputs a user, a message and a signature. It wins
if the signature verifies under that user's public key and the signing oracle never returned this signature for this
user and message. The game counts the work of a run by kind (`QueryKind`): the signing requests (`sign`), the
signing requests for the user of the forgery (`signTarget`), the adversary's own calls of `π` and `π⁻¹`
(`direct`), the calls of `π` of key generation (`keygen`), of the signer (`signer`) and of the verification of the
forgery (`verifier`); `sign`, `keygen` and `signer` are summed over all users.

A counting mode is a set of kinds; the work of a run in a mode is the sum of its counts of these kinds.
`StronglyUnforgeable scheme maxUsers bounds mode k` says: for every number of users from 1 to `maxUsers`, every
adversary and every `q ≥ 1`, the probability that the adversary wins with work at most `q` in the counting mode
`mode` and with work at most `b` in the counting mode `m` for each pair `(m, b)` in the list `bounds` is at most
`q / 2^k`. All these bounds are part of the event, so the definition covers every adversary, also one that exceeds
them on runs that it loses. The mode `mode` is the one charged to `q`; the pairs in `bounds` are fixed limits. All
security theorems have `bounds = [({signTarget}, limit)]`, with the signing limit of the profile (340,000 for
`standard`, 32,610,000 for `automated`): the signing limit applies only to the user of the forgery. Signing requests
for the other users are not limited, and in a mode that counts neither `sign` nor `signer` they are not charged
either. The first two security theorems are the case `maxUsers = 1`.

### The multi-user theorems

`multiUserUnforgeabilityStandardUsers k` and `multiUserUnforgeabilityAutomatedUsers k` give `143 − k` bits for up
to `2^k` users, in the counting mode `{direct, keygen, signer, verifier}`: `q` counts the adversary's calls of `π`
and `π⁻¹`, and the calls of `π` of key generation (of all users), of the signer (for all users) and of the
verification of the forgery.

The loss of `k` bits is not tight. A tight bound needs a direct proof for many users, as in the random-oracle
analysis of [`b-wagn/sphincs-multi-user-fv`](https://github.com/b-wagn/sphincs-multi-user-fv); such a tight bound
for this repository is work in progress. That analysis limits the signing requests of every user, and its mode
`{adversary, verifier}` charges neither key generation nor the signer; in our game the signing requests for other
users are not limited and, in `{direct, verifier}`, not charged.

### One profile for all users

The game runs one `scheme`, so all users use the same profile: all users are `standard`, or all are `automated`.
The definition does not cover a mix of users of both profiles that share the same permutation (Keccak-f).

### Why one profile suffices

Security for a mix of profiles follows from security for each profile alone by a generic reduction. Take an
adversary `A` against users of both profiles. For each profile, a reduction plays the game for that profile alone.
It forwards the public keys and signing requests of that profile's users. It simulates the users of the other
profile honestly: it generates their keys and answers their signing requests itself, with the shared random
permutation. When `A` forges for a user of the reduction's profile, the reduction outputs the same forgery and wins
with the same signing requests for that user; otherwise it outputs any forgery. Each profile keeps its own signing
limit (340,000 for `standard`, 32,610,000 for `automated`), and each reduction is held to the limit of its profile.
So the advantage of `A` is at most the sum of the two reductions' advantages. If the profiles give `k₁` and `k₂`
bits of security and each reduction does at most `q` work, the sum is at most
`q / 2^k₁ + q / 2^k₂ ≤ q / 2^(min(k₁, k₂) − 1)`. That is at least `min(k₁, k₂) − 1` bits.

This holds if the costs of the simulation, the key generation and signing for the other profile's users, are
included in the query budget, that is, if the counting mode of the mixed game counts them. Otherwise, a reduction
does more work than `A`, and these costs incur an additional security loss. For signing, this loss is bounded
only if the mode counts the signing requests or the signer's calls: otherwise `A` can make any number of signing
requests for the users of the other profile at no cost, and each of them costs the reduction the signer's calls.

So it suffices to prove multi-user security for each profile separately, and a generic composition lemma, without
complicating the underlying security proofs. This is a sketch: the composition lemma is not formalized yet.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition follows their *Definition 5*, with the bounds on the work and on the signing requests as part of the
event: it bounds, for every adversary, the probability of winning within the bounds. For an adversary that stays
within the bounds on every run, this is the probability that it wins.

Our SUF-CMA proof uses their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the random permutation
oracle (`π` and `π⁻¹`), and also the 829 calls to `π` that are needed to verify the forgery (see `QueryKind`). In their
most conservative mode, `{q_H}`, our bound becomes `(q + 829) / 2^143`.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanSphincs.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/`.

`python3 scripts/certificates.py regen` regenerates every certificate file in `Proof/Certificates/H28/`
(`B28` at 32,610,000 signatures, `B20` at 340,000 signatures including its tail heavy cover) and
`Proof/LifetimesH28.lean`, byte for byte, overwriting only the files it writes (requires Python 3.12 or later
and `numpy`; accepts `[ROOT]` and `--jobs N`).

Parts of the Keccak and permutation models are adapted from leanVM's `formal/`.
