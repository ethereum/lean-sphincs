# leanSphincs: the scheme in prose

> **Status: skeleton draft.** Sections marked **TBD** are placeholders.
>
> The specification is [formal/Scheme/Spec.lean](formal/Scheme/Spec.lean). This document describes the same scheme
> for a human reader; where the two disagree, the Lean file is right and this document has a bug.

The reader is assumed to know what a hash function and a Merkle tree are. Familiarity with SPHINCS+ / SLH-DSA helps
but is not assumed.

Contents:

1. [The scheme in brief](#1-the-scheme-in-brief): how the parts fit, enough to read the parameters
2. [Parameters](#2-parameters)
3. [Conventions and hashes](#3-conventions-and-hashes)
4. [WOTS+C](#4-wotsc)
5. [FORS](#5-fors)
6. [The hypertree and pruning](#6-the-hypertree-and-pruning)
7. [Key generation, signing, verification](#7-key-generation-signing-verification)
8. [Signature limits and security](#8-signature-limits-and-security)
9. [Rationale](#9-rationale)

Appendices: [A. Names in FIPS 205](#a-names-in-fips-205), [B. Differences from SLH-DSA](#b-differences-from-slh-dsa)

## 1. The scheme in brief

leanSphincs is a stateless hash-based signature scheme of the SPHINCS family. Its security rests only on the hash
functions it uses, Keccak-256 and SHAKE256.

A signature is a chain of four smaller signatures, each vouching for the next key up, ending at the public key:

```
message
   │  hashed with a fresh randomizer R; the digest selects one FORS key
   │  (out of 2^28) and what that key reveals
   ▼
FORS key            few-time key: 16 trees of 2^10 secrets, reveals one secret per tree
   │  signed by
   ▼
WOTS+C key          one-time key, a leaf of a bottom tree  (height 5)
   │  the tree's root is signed by
   ▼
WOTS+C key          one-time key, a leaf of a middle tree  (height 5)
   │  the tree's root is signed by
   ▼
WOTS+C key          one-time key, a leaf of the top tree   (height 18)
   │  the tree's root is
   ▼
public key root
```

The building blocks:

- **One-time signature (WOTS+C).** A key is 36 hash chains of 16 positions. What is signed is hashed to 36 digits,
  each in 0…15, and the signature reveals position `digit` of each chain; the verifier walks every chain to its end
  and hashes the ends into the one-time public key. A plain Winternitz signature needs extra checksum chains to stop a
  forger from walking chains further. WOTS+C drops them: the signer instead searches for a 4-byte counter that makes
  the digits sum to exactly 340, and the verifier rejects any other sum.
- **Merkle tree.** A tree's leaves are one-time public keys; its root commits to all of them. A signature carries the
  path of siblings from the used leaf to the root.
- **Hypertree.** Three layers of such trees. A one-time key in one layer signs the root of a tree in the layer below.
  There is one top tree; every tree below is derived from the seed on demand and never stored. The bottom layer has
  2^28 leaves in all.
- **Few-time signature (FORS).** Each bottom leaf signs the public key of one FORS key. A FORS key is 16 Merkle trees
  of 2^10 secrets each; signing reveals one secret per tree, chosen by the message digest. A FORS key tolerates being
  used a few times, which is what makes the scheme stateless: the signer does not track which keys it has used.
- **Randomized message digest.** The message is hashed with a per-signature randomizer `R`. The digest gives the
  28-bit index of the bottom leaf to use and the 16 FORS indices of 10 bits each.
- **Pruning.** The signer builds only the first `2^b` leaves of the top tree and replaces the rest by pseudorandom
  *surrogate* nodes. It then searches for a randomizer whose digest lands in the leaves it built. The verifier is
  unchanged and does not know `b`, but `b` changes the public key. Two values of `b` are defined, called *profiles*.

Everything secret is derived from one 32-byte seed. Key generation, signing and verification are deterministic.

> **TBD**: how much more to explain here (tweaked hashing, why few-time keys suffice, why the counter search is
> sound). This is the section whose depth is under discussion.

## 2. Parameters

Names are those of the Lean specification.

### 2.1 Chosen parameters

| Name      | Value         | Meaning                                                                          |
| --------- | ------------- | -------------------------------------------------------------------------------- |
| `N`       | 18            | Bytes of a hash value (144 bits): every chain value, tree node and secret        |
| `LAYERS`  | 5, 5, 18      | Heights of the trees of the three layers, bottom layer first; 28 in all          |
| `K`       | 16            | FORS: number of trees                                                            |
| `A`       | 10            | FORS: height of each tree, so 2^10 secrets per tree                              |
| `V`       | 36            | WOTS+C: number of chains, one per digit                                          |
| `W`       | 16            | WOTS+C: positions per chain, so digits are 4 bits and a chain is 15 hash steps   |
| `T`       | 340           | WOTS+C: the required sum of the 36 digits                                        |
| `MSG_LEN` | 36            | Bytes of a message; other lengths are rejected                                   |
| `b`       | 10 or 18      | Profile: the signer keeps the first `2^b` leaves of the top tree                 |
| `ATTEMPTS`| 2^32          | Each search of the signer gives up after this many attempts; signing then fails  |

The layers are numbered 0 (bottom) to 2 (top). Elsewhere in the repository the heights are sometimes written top
first, as 18+5+5.

### 2.2 Profiles

| Profile   | `b` | Kept top leaves | Usable FORS keys | Expected randomizer attempts | Signature limit |
| --------- | --- | --------------- | ---------------- | ---------------------------- | --------------- |
| standard  | 10  | 2^10            | 2^20             | 2^8                          | 340,000         |
| automated | 18  | 2^18 (all)      | 2^28             | 1                            | 32,610,000      |

Usable FORS keys are `2^(b + 5 + 5)`. The limit is the number of signatures for which the security theorem is proved
([§8](#8-signature-limits-and-security)); the signer does not count signatures and nothing enforces it.

### 2.3 Derived quantities

| Quantity                           | Value                  | From                                              |
| ---------------------------------- | ---------------------- | ------------------------------------------------- |
| Secret seed                        | 32 bytes               | fixed                                             |
| Public key                         | 36 bytes               | `P ‖ root`, `2·N`                                 |
| Randomizer `R`                     | 18 bytes               | `N`                                               |
| FORS signature                     | 3,168 bytes            | `K·(A+1)·N`: per tree, a secret and `A` siblings  |
| WOTS+C signature                   | 652 bytes              | `4 + V·N`: the counter and one value per chain    |
| Layer signature (bottom, middle)   | 742 bytes each         | WOTS+C signature and 5 siblings                   |
| Layer signature (top)              | 976 bytes              | WOTS+C signature and 18 siblings                  |
| **Signature**                      | **5,646 bytes**        | `R`, FORS, three layer signatures                 |
| Digest bits used                   | 160 + 28               | `K·A` for FORS, the sum of `LAYERS` for the index |
| Mean digit sum                     | 270                    | `V·(W−1)/2`; `T` = 340 is above it                |
| Expected counters per WOTS+C signature | ≈ 1,719            | 1 / Pr[36 uniform digits sum to 340]              |
| Verifier chain steps per layer     | 200                    | `V·(W−1) − T`                                     |
| Signer chain steps per layer       | 340                    | `T`                                               |
| Verification                       | 812 hash calls         | 829 Keccak-f permutations                         |

The top-layer path always has 18 siblings: `b` from the kept subtree, then `18 − b` surrogates.

> **TBD**: generate or check these tables from `scripts/scheme.py` (`scripts/check.py`), so they cannot drift.

### 2.4 Constants of the encoding

| Name      | Value                                                  | Meaning                                         |
| --------- | ------------------------------------------------------ | ----------------------------------------------- |
| `TAG`     | `"leanSPHINCS"`                                        | Prefix of the key derivation                    |
| `CONTEXT` | `"leanSPHINCS:n18:h5.5.18:k16a10w16v36T340"` (40 bytes) | Names the parameter set; hashed with a message  |
| `FRAME`   | `0x00 ‖ 0x28 ‖ CONTEXT` (42 bytes)                     | What precedes the message in the digest         |

Address types, the one-byte tag that separates the uses of the hash:

| Type | Name         | Used for                                    |
| ---- | ------------ | ------------------------------------------- |
| 0    | `CHAIN`      | A step of a WOTS+C chain                    |
| 1    | `WOTS_PK`    | Chain ends to a one-time public key         |
| 2    | `TREE`       | A node of a hypertree tree                  |
| 3    | `FORS_TREE`  | A leaf or node of a FORS tree               |
| 4    | `FORS_ROOTS` | The `K` FORS roots to the FORS public key   |
| 5    | `WOTS_PRF`   | Deriving the chain starts of a one-time key |
| 6    | `FORS_PRF`   | Deriving the secrets of a FORS tree         |
| 7    | `ENCODING`   | The WOTS+C digits, from message and counter |
| 8    | `SURROGATE`  | Deriving the surrogates of the top tree     |
| 9    | `KEYS`       | Deriving `P` and the randomizer secret      |

## 3. Conventions and hashes

> **TBD.** To cover:
> - Byte strings, big-endian integers, bit order of digits and indices.
> - Keccak-256 and SHAKE256 (rate 136 bytes), and the convention that one Keccak-f call is the unit of cost.
> - The 22-byte address: layer (1), tree (8), type (1), key pair (4), two words (4 each).
> - The tweaked hash `th(P, address, x)` = first `N` bytes of `Keccak-256(P ‖ address ‖ x)`.
> - Secret derivation: `count` secrets from one call `SHAKE256(P ‖ address ‖ S)`, read to `count·N` bytes.
> - Merkle trees: node numbering, building a tree, computing a root from a leaf and a path.

## 4. WOTS+C

> **TBD.** To cover:
> - The digits: the first `4·V` = 144 bits of `Keccak-256(P ‖ address(ENCODING) ‖ M ‖ counter)`, most significant
>   digit first.
> - The chain step and its address (chain index, position).
> - Public key from the seed; signing (counter search from 0 upward, then the chains); public key from a signature
>   (reject if the sum is not `T`).
> - Byte layout: 4-byte counter, then `V` values.

## 5. FORS

> **TBD.** To cover:
> - The `K` trees under a bottom leaf `(tree, leaf)`; how the secrets of a tree are derived; leaf and node addresses,
>   including the numbering of nodes across the `K` trees.
> - Signing: per tree, the selected secret and its path. The FORS public key: the hash of the `K` roots.
> - Public key from a signature.
> - Byte layout: `K` blocks of `(A+1)·N` bytes.

## 6. The hypertree and pruning

> **TBD.** To cover:
> - How the 28-bit index splits into `(tree, leaf)` at each layer.
> - Lower layers: the tree is rebuilt in full for each signature.
> - Top layer: the kept subtree of `2^b` leaves, the `18 − b` surrogates above it, how the root is formed, and why the
>   public key depends on `b`.
> - What a layer's signature contains and its byte layout.

## 7. Key generation, signing, verification

> **TBD.** To cover:
> - Key generation: `P` (18 bytes) and the randomizer secret (32 bytes) from one SHAKE256 call over the seed and `b`;
>   the kept subtree; the surrogates; the root. What the secret key holds.
> - The message digest `Keccak-256(R ‖ P ‖ root ‖ FRAME ‖ m)`: which bytes give the FORS indices and which the index.
> - Signing: the starting randomizer, the randomizer search (increment until the top-layer leaf is below `2^b`), FORS,
>   the three layers. When signing fails.
> - Verification: the length checks, then recomputing the root and comparing.
> - Byte layout of the public key and the signature.
> - Test vectors: where they are and how to reproduce them.

## 8. Signature limits and security

> **TBD.** To cover, as pointers to [formal/Statements/](formal/Statements):
> - 143-bit strong unforgeability in the random permutation model, and what is counted as the adversary's work.
> - The signature limit of each profile and what exceeding it means.
> - Correctness: signing fails only if a search exhausts `ATTEMPTS`.
> - Costs of key generation, signing and verification.

## 9. Rationale

> **TBD.** One entry per choice. Open entries, none of which is answered by the files this draft was written from:
> - Why `N` = 18, and why 143 and not 144 bits.
> - Why the heights 5, 5, 18, and why prune only the top tree.
> - Why `K` = 16 and `A` = 10.
> - Why `W` = 16, and why `T` = 340 (above the mean: more work for the signer, fewer chain steps for the verifier).
> - Why WOTS+C but plain FORS.
> - Why messages are exactly 36 bytes.
> - Why two profiles, and why these values of `b`.
> - Why Keccak-256 for hashing and SHAKE256 for secrets.
> - Why the context string and the FIPS 205 framing.

## A. Names in FIPS 205

| Here            | FIPS 205         |
| --------------- | ---------------- |
| `N`             | `n`              |
| `K`, `A`        | `k`, `a`         |
| sum of `LAYERS` | `h` (28)         |
| number of layers| `d` (3)          |
| `V`             | `len`            |
| `W`             | `w`              |
| `P`             | `PK.seed`        |
| `S`             | `SK.seed`        |
| randomizer secret | `SK.prf`       |
| `th`            | `F`, `H`, `T_l`  |
| digest          | `H_msg`          |

FIPS 205 has one tree height `h'` for all layers; here the heights differ. `T`, `b` and `ATTEMPTS` have no
counterpart.

## B. Differences from SLH-DSA

> **TBD**, if this appendix is kept.
