# Security model

How the security theorems of `Statements/Security.lean` are stated: the game of `Model/SufCma.lean`, what counts
as the adversary's work, and the theorems for one and for many users. The theorems for a quantum adversary
are for one user. See [Quantum adversaries](#quantum-adversaries) for individual queries and
[Parallel-depth QROM](#parallel-depth-qrom) for simultaneous queries.

## The game

`Model/SufCma.lean` defines strong unforgeability (SUF-CMA) with several users, without corruption. With
`numUsers` users, the game samples a seed for each user and generates that user's key pair from it. The adversary
gets every public key. It can call the random permutation (`π` and `π⁻¹`, one permutation shared by all users) and
a signing oracle that takes a user and a message and answers with a signature of the message under that user's
secret key, or with nothing if the signer gives up. At the end it outputs a user, a message and a signature. It wins
if the signature verifies under that user's public key and the signing oracle never returned this signature for this
user and message. The game counts the work of a run by kind (`QueryKind`): the signing requests (`sign`), the
signing requests for the user of the forgery (`signTarget`, written `q_Target`), the adversary's own calls of `π` and `π⁻¹`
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
either. The one-user theorems `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` are the case
`maxUsers = 1`.

`signTarget` counts every signing request for the user of the forgery, including repeated requests and requests
that return no signature. It does not count distinct messages or returned signatures. The reference signer and
verifier do not enforce the signing limits. The theorems of `Statements/Security.lean` are for a classical
adversary in the random permutation model. The quantum theorems are separate. None of these idealized models
gives a bound for Keccak-f[1600] itself.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition follows their *Definition 5*, with the bounds on the work and on the signing requests as part of the
event: it bounds, for every adversary, the probability of winning within the bounds. For an adversary that stays
within the bounds on every run, this is the probability that it wins.

Our one-user SUF-CMA theorems use their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the
random permutation oracle (`π` and `π⁻¹`), and also the 829 calls to `π` that are needed to verify the forgery (see
`QueryKind`). In their most conservative mode, `{q_H}`, our bound becomes `(q + 829) / 2^143`.

## The multi-user theorems

`multiUserUnforgeabilityStandardUsers k` and `multiUserUnforgeabilityAutomatedUsers k` (`Statements/Security.lean`)
give `143 − k` bits for up to `2^k` users, in the counting mode `{direct, keygen, signer, verifier}`: `q` counts the
adversary's calls of `π` and `π⁻¹`, and the calls of `π` of key generation (of all users), of the signer (for all
users) and of the verification of the forgery.

The loss of `k` bits is not tight. `multiUserUnforgeabilityStandardSignMode` and
`multiUserUnforgeabilityAutomatedSignMode` (`Statements/Security.lean`) come from a direct proof for many users
instead, which follows the random-oracle analysis of
[`b-wagn/sphincs-multi-user-fv`](https://github.com/b-wagn/sphincs-multi-user-fv) (`Proof/MultiUser/`). They give
138, 134, 130 and 126 bits (standard) and 139, 136, 133 and 130 bits (automated) for up to `2^10`, `2^20`, `2^30`
and `2^40` users. Their counting mode is `{direct, sign, verifier}`: `q` counts the adversary's calls of `π` and
`π⁻¹`, its signing requests for all users (one unit each, not the signer's calls) and the calls of `π` of the
verification of the forgery. The signing requests have to be charged: the transfer from the random permutation to
two random oracles (Keccak-256 and SHAKE256) loses `Q² / 2^509` for `Q` calls of `π` and `π⁻¹` in all, including
those of key generation and of the signer, so the number of signatures must be bounded by the work. As before,
only the requests for the user of the forgery are limited (340,000 or 32,610,000); the other users sign as often
as the adversary asks.

In the random-oracle model, for `N` users and `qH` hash calls (the adversary's own and the 812 of verification),
the forgery probability is at most (`MultiUser.muRomBound`, `Reduction/ForgeryBound.lean`)

    qH · (coverMax + 6 / 2^144 + 2N / 2^256) + N (N − 1) / 2 · (1 / 2^256 + (2 · hashes + 1 + 4 qH) / 2^288),

where `hashes ≤ 2^60 + 2^56` counts the hashes of a key and `coverMax` is the expected largest fraction, over the
`N` users, of the digests that are covered by the FORS openings of that user's own signatures, at most 340,000 or
32,610,000 each. The kernel checks an upper bound on `coverMax` for each number of users from a table of moments
of the FORS cover (`Proof/MultiUser/Parameters/`). The terms `6 / 2^144` (collisions and guesses of 144-bit
hashes) cap the bits at about 141 even for few users, so for one user the one-user theorems with 143 bits remain
the stronger ones. For many users the direct proof loses much less than the guessing reduction: at `2^20` users
134 or 136 bits instead of 123, at `2^40` users 126 or 130 instead of 103.

## One profile for all users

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

## Quantum adversaries

`Statements/QuantumSecurity.lean` states strong unforgeability for one user and a quantum adversary in three
models of the primitive: the quantum random oracle model (QROM), the quantum random permutation model (QRPM) and
the random permutation model with measured queries (RPM). Each has a theorem for `standard` and for `automated`.

### The game

`Model/Quantum/SufCma.lean` defines the game. A world is sampled once, uniformly (`uniform`, `sampledWin`): the
primitive and the 32-byte seed of the key. Key generation, the signer, the verifier of the forgery and the
adversary all use this one primitive. The adversary (`Adversary`) gets the public key and runs a quantum program
with arbitrary finite workspace, local unitaries and measurements, and two kinds of calls (`Port`):

* `direct i`: a quantum call of port `i` of the primitive on the register `R i` of query input and response. The
  call is not logged and, except in the measured RPM, not measured; the rest of the adversary's state may be
  entangled with the register.
* `sign m`: a classical signing request for a message `m` of 36 bytes, answered with `some` signature bytes or
  with `none` if the signer gives up. The reference signer is deterministic, so a repeated request gets the same
  answer.

The adversary outputs a message and arbitrary signature bytes. It wins (`wins`) if the reference verifier accepts
them and the forgery is fresh (`fresh`): the log of signing requests and answers has no entry of this message
answered with `some` of exactly these bytes. So a different signature of a signed message wins, and a request
answered with `none` blocks no forgery. The winning probability is the mass of the winning outputs in the
distribution of the run (`winOf`).

`Bounded a q s` says that for every public key, every path of the program makes at most `q` direct calls, on all
ports together, and at most `s` signing requests, repeated requests and those answered with `none` included. The
calls of key generation, the signer and the verifier are not charged. `Secure μ O h limit bound` says: every
adversary with `Bounded a q limit` wins with probability at most `bound q`. Unlike the classical definition, the
budgets bound every path, not only the winning runs, and `q` does not include the 829 calls of verification. All
theorems use the signing limit of the profile (`Profile.limit`): 340,000 for `standard`, 32,610,000 for
`automated`.

### The three models

The worlds and oracles are in `Proof/Quantum/Games/Instances.lean`; all oracle calls add the answer into the
response register, `|x, y⟩ ↦ |x, y + f x⟩`, with XOR on bits.

* **QROM** (`quantumHashes`, theorems `qromUnforgeabilityStandard` and `qromUnforgeabilityAutomated`). The world
  is two independent uniform functions `H : D → 256 bits` and `X : D → 147,456 bits`, and the seed. Port `false`
  is `H`, port `true` is `X`. The honest algorithms (`hashHonest enc`, `romHashes`) compute Keccak-256 of `m` as
  the bytes of `H (enc m)` and SHAKE256 of `m` with `l` output bytes as the first `l` of the 18,432 bytes of
  `X (enc m)`; the adversary gets the full answer of `X`. The theorems hold for every finite input type `D` and
  every encoding `enc : Bytes → D` that is injective on strings of at most 688 bytes, the longest input of the
  signer and of the verifier; longer strings may share points with others. `Model/Quantum/Encoding.lean` gives one
  such encoding, `address` (the length and the bytes padded with zeros to 688), used by `romWin`.
* **QRPM** (`quantumPermutation`, theorems `qrpmUnforgeabilityStandard` and `qrpmUnforgeabilityAutomated`). The
  world is a uniform permutation `π` of the Keccak state and the seed. The register is the state as 1,088 rate and
  512 capacity bits (`X × Z`, `keccakStateEquiv`); port `false` adds `π x`, port `true` adds `π⁻¹ x`. The honest
  algorithms (`permHonest`) run the scheme with the same `π` as Keccak-f.
* **Measured RPM** (`classicalPermutation`, theorems `rpmMeasuredUnforgeabilityStandard` and
  `rpmMeasuredUnforgeabilityAutomated`). The world, registers and honest algorithms are those of the QRPM, but each
  direct call first measures its query input and then adds the answer. The outcome is not given to the
  adversary, whose other quantum state is unchanged. Such an adversary is no better than a deterministic classical
  query strategy within the same budgets (`Reverse.derandomize`), so the classical one-user theorems in the mode
  `{direct, verifier}` bound its winning probability by `(q + 829) / 2^143`.

### Coherent choice of port

The ports of `Port` are classical labels. An adversary that chooses the QROM port or the QRPM direction in
superposition calls a single port on a register with the choice: `Bool × (X × Z)` for the QRPM (`Choice.rpmChoiceReg`,
`false` is `π`), the typed sum of the digest and expansion registers for the QROM (`Choice.romChoiceReg`). A
compiler routes the register by controlled swaps to the chosen port and a dummy `|x₀⟩ ⊗ |+⟩`, which every oracle
fixes, to the other, calls both ports once and undoes the routing. It does not measure the choice and makes no
setup call. The game is the same (`Choice.rpmChoiceWin_eq`, `Choice.romChoiceAt_eq`) at `2q` direct calls, so
`leanSphincs.romChoiceWin_le` (with `address`) and `leanSphincs.rpmChoiceWin_le` bound it by the curve at `2q`;
`QuantumGame.Qrom.romChoiceAt_le` holds for every encoding `enc` as above.

### The bounds

The QROM and QRPM bounds are the curves `Curves.Qrom.curve p q` and `Curves.Qrpm.curve p q`
(`Proof/Quantum/Curves/Budget.lean`): `(√total + loss)²`, where `total` sums the costs of the proof at `q` direct
calls and `loss` is the decoupling of SHAKE256 and the randomizer PRF, capped at 1 above `q = 2^65`.
`curve_le_half` proves `curve p q ≤ 1/2` for `q ≤ 2^65`, so through `2^64` coherent-choice calls. The curves are
not linear in `q`, and they do not vanish at `q = 0`: the constant terms (static bad keys, the scan of the
signer, verification) give the floor.

The kernel checks the following upper bounds (`Proof/Quantum/Curves/TablesQrom.lean`, `TablesQrpm.lean`, for
example `Qrom.standard_direct_30 : curve .standard (2 ^ 30) ≤ 870 / 2 ^ 52` and
`Qrom.standard_coherent_30 : curve .standard (2 * 2 ^ 30) ≤ 870 / 2 ^ 52`). Direct is the curve at `q` direct
calls, coherent the curve at `2q` for `q` coherent-choice calls; at `q = 0` both are the same value. Decimals are
rounded up.

| Model, profile, calls | `q = 0` | `2^30` | `2^40` | `2^50` | `2^60` | `2^64` |
|---|---|---|---|---|---|---|
| QROM standard, direct | 869/2^52 ≈ 1.93e-13 | 870/2^52 ≈ 1.94e-13 | 890/2^52 ≈ 1.98e-13 | 850/2^46 ≈ 1.21e-11 | 837/2^28 ≈ 3.12e-6 | 797/2^20 ≈ 7.61e-4 |
| QROM standard, coherent | 869/2^52 ≈ 1.93e-13 | 870/2^52 ≈ 1.94e-13 | 910/2^52 ≈ 2.03e-13 | 603/2^44 ≈ 3.43e-11 | 821/2^26 ≈ 1.23e-5 | 794/2^18 ≈ 3.03e-3 |
| QROM automated, direct | 1001/2^56 ≈ 1.39e-14 | 1001/2^56 ≈ 1.39e-14 | 522/2^55 ≈ 1.45e-14 | 650/2^47 ≈ 4.62e-12 | 798/2^28 ≈ 2.98e-6 | 788/2^20 ≈ 7.52e-4 |
| QROM automated, coherent | 1001/2^56 ≈ 1.39e-14 | 1001/2^56 ≈ 1.39e-14 | 544/2^55 ≈ 1.51e-14 | 565/2^45 ≈ 1.61e-11 | 794/2^26 ≈ 1.19e-5 | 787/2^18 ≈ 3.01e-3 |
| QRPM standard, direct | 988/2^48 ≈ 3.52e-12 | 988/2^48 ≈ 3.52e-12 | 524/2^47 ≈ 3.73e-12 | 840/2^40 ≈ 7.64e-10 | 538/2^21 ≈ 2.57e-4 | 519/2^13 ≈ 6.34e-2 |
| QRPM standard, coherent | 988/2^48 ≈ 3.52e-12 | 988/2^48 ≈ 3.52e-12 | 554/2^47 ≈ 3.94e-12 | 630/2^38 ≈ 2.30e-9 | 531/2^19 ≈ 1.02e-3 | 517/2^11 ≈ 0.253 |
| QRPM automated, direct | 778/2^51 ≈ 3.46e-13 | 778/2^51 ≈ 3.46e-13 | 850/2^51 ≈ 3.78e-13 | 864/2^41 ≈ 3.93e-10 | 603/2^21 ≈ 2.88e-4 | 597/2^13 ≈ 7.29e-2 |
| QRPM automated, coherent | 778/2^51 ≈ 3.46e-13 | 778/2^51 ≈ 3.46e-13 | 925/2^51 ≈ 4.11e-13 | 777/2^39 ≈ 1.42e-9 | 601/2^19 ≈ 1.15e-3 | 597/2^11 ≈ 0.292 |

The measured RPM bound is `(q + 829) / 2^143` for both profiles: `829/2^143 ≈ 2^-133.3` at `q = 0`, about `2^-113`,
`2^-103`, `2^-93`, `2^-83` and `2^-79` at `q = 2^30`, `2^40`, `2^50`, `2^60` and `2^64`. It covers only adversaries
whose direct calls are measured; for queries in superposition the QRPM curve applies.

The quantum theorems are for one user and one profile; they give no multi-user bound and no bits of security in
the sense of the classical theorems.

## Parallel-depth QROM

`Statements/QuantumParallelSecurity.lean` bounds the one-user forgery probability when the adversary
can make `P` simultaneous oracle calls per round. The depth `q` counts sequential rounds, not individual
queries. The work budget `W = P · q` counts available oracle slots, not gates, time, signing requests or
calls internal to the honest algorithms. For example, **at depth at most `2^40`, both profiles have
forgery probability at most `1/2` for work at most `2^97`**, even with coherent port choice
(`parallelRom_depth40_half`, `parallelRomChoice_depth40_half`).

### One round

`Model/Quantum/Parallel/SufCma.lean` uses the same `QuantumGame.Secure` game with a wider direct
register. In a direct round the adversary selects a classical vector of `P` ports. Slot `j` carries an
input and response of the type for its own port. `Parallel.act` applies the selected XOR oracle to each
slot simultaneously. The slots share the **same** sampled `H` and `X` throughout the game. Inputs can
repeat: two slots querying the same port at the same input receive the same function value.

All slots and the rest of the workspace may be entangled. Between rounds the adversary may communicate
and compute jointly without restriction. It cannot use one slot's response to choose another input in
the same round. `Parallel.choiceHashes` instead lets each slot carry its own coherent choice of `H` or
`X` in the sum of the two register types. The tag is not measured. Both games use the finite input type
`D` and the encoding `enc` injective on inputs of at most 688 bytes described above.

`Parallel.Bounded` charges one unit of depth for a direct round, regardless of its port vector.
Classical signing requests may be made adaptively between rounds, including before the first and after
the last. They cost no depth but count separately on every path: at most 340,000 requests for `standard`
or 32,610,000 for `automated`, including repetitions and `none`. Acceptance and byte-for-byte freshness
are unchanged. At `P = 1` the game is equivalent to the scalar game (`parallelSecure_one`,
`parallelRomAt_one`, `parallelRomChoiceAt_one`). At `P = 0` the direct register has one basis state;
signing requests and a final forgery remain possible.

### Bounds for arbitrary width and depth

`qromParallelUnforgeability` and `qromParallelChoiceUnforgeability` give the same upper bound
`Parallel.curve p P q` for every natural `P` and `q`. This does not require simulating coherent choice
by two rounds. The comparison with private expansion and randomizer functions is made on the whole
controlled layer. Once the expansion table is independent of the honest expansion material, its public
queries can be answered locally, leaving at most one layer of digest queries per round.

The curve in `Proof/Qrom/Parallel/Curve.lean` is

    min(1, (q · √P · alpha(p) + √(P · q · L / 2^144) + floorAmp(p))²).

Here `L` is the randomizer search cutoff (`2^17` for `standard`, `1` for `automated`). The scan term
accounts for prior queries to the search window, including rejected predecessors. `alpha` combines
the fresh-target and hidden-input costs of a layer. `floorAmp` covers costs independent of the public
queries, including verification. For repeated inputs, subtracting the representative response from
the other responses reduces a layer to one lookup per distinct address without measuring the address
pattern. The squared leading term therefore scales as `P · q²`, not `(P · q)²`.

The following simpler bounds hold for either port interface (`parallelRom_standard_closed`,
`parallelRom_automated_closed` and their `parallelRomChoice` counterparts):

| Profile | Upper bound on the winning probability |
|---|---|
| standard | `(79 · P · q² + 3 · P · q · 2^17) / 2^144 + 2^-84` |
| automated | `(99 · P · q² + 3 · P · q) / 2^144 + 2^-78` |

### MAXDEPTH and total work

The tables use the sharper curve, not the simplified bounds. For each depth cap `Q` the kernel checks
that the curve at width `P₀` and depth `Q` is at most `1/2`, and at `P₀ + 1` it exceeds `1/2`
(`parallelWidth_boundary`). This is a boundary of the **bound**, not an attack. For any `q ≤ Q`,
`parallelRom_work_half` and `parallelRomChoice_work_half` allow `P · q ≤ W₀ = P₀ · Q`, even when
`P > P₀`. The integer widths are exact; the base-two logarithms of work are rounded to three decimals.

| MAXDEPTH `Q` | Standard `P₀` | log₂ `W₀` | Automated `P₀` | log₂ `W₀` |
|---|---:|---:|---:|---:|
| `2^20` | 338,809,395,761,360,330,144,493,162,203 | 118.096 | 307,432,711,658,161,319,015,700,021,022 | 117.956 |
| `2^30` | 367,713,028,550,299,244,514,530 | 108.283 | 293,287,292,780,071,791,167,918 | 107.957 |
| `2^40` | 352,146,811,582,041,086 | 98.289 | 279,703,438,437,946,948 | 97.957 |
| `2^50` | 335,877,271,395 | 88.289 | 266,746,071,279 | 87.957 |
| `2^60` | 320,318 | 78.289 | 254,388 | 77.957 |
| `2^64` | 1,251 | 74.289 | 993 | 73.956 |

For the fixed-width grid, each entry bounds the probability for **all** widths and depths up to its
column and row, respectively (`parallelRom_grid`, `parallelRomChoice_grid`). A `1` gives only the
probability cap. `Proof/Qrom/Parallel/Tables/Data.lean` defines the entries and widths;
`Tables/Work.lean` proves the inequalities.

| Profile | Depth | `P = 1` | `2^10` | `2^20` | `2^30` | `2^40` | `2^50` | `2^60` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| standard | `2^20` | `533/2^95` | `935/2^95` | `572/2^88` | `964/2^79` | `958/2^69` | `958/2^59` | `958/2^49` |
| standard | `2^30` | `1016/2^89` | `847/2^79` | `842/2^69` | `842/2^59` | `842/2^49` | `842/2^39` | `842/2^29` |
| standard | `2^40` | `839/2^69` | `839/2^59` | `839/2^49` | `839/2^39` | `839/2^29` | `839/2^19` | 1 |
| standard | `2^50` | `839/2^49` | `839/2^39` | `839/2^29` | `839/2^19` | 1 | 1 | 1 |
| standard | `2^60` | `839/2^29` | `839/2^19` | 1 | 1 | 1 | 1 | 1 |
| standard | `2^64` | `839/2^21` | `839/2^11` | 1 | 1 | 1 | 1 | 1 |
| automated | `2^20` | `599/2^89` | `648/2^89` | `810/2^87` | `553/2^78` | `529/2^68` | `528/2^58` | `528/2^48` |
| automated | `2^30` | `810/2^87` | `553/2^78` | `529/2^68` | `528/2^58` | `528/2^48` | `528/2^38` | `528/2^28` |
| automated | `2^40` | `529/2^68` | `528/2^58` | `528/2^48` | `528/2^38` | `528/2^28` | `528/2^18` | 1 |
| automated | `2^50` | `528/2^48` | `528/2^38` | `528/2^28` | `528/2^18` | 1 | 1 | 1 |
| automated | `2^60` | `528/2^28` | `528/2^18` | 1 | 1 | 1 | 1 | 1 |
| automated | `2^64` | `528/2^20` | `528/2^10` | 1 | 1 | 1 | 1 | 1 |

## Parallel-depth QRPM

[The parallel QRPM theorems](Statements/QuantumParallelRpmSecurity.lean) bound the probability of a
strong forgery against one key with access to a uniform random permutation and its inverse. At depth
at most `2^40`, **both profiles have winning probability at most `1/2` for up to `2^92` direct queries
or `2^91` coherent-direction queries** (`parallelPermutationWin_depth40_half` and
`parallelRpmChoiceWin_depth40_half`).

### Permutation access

`Parallel.permutationWin` samples one permutation of the 25 Keccak lanes. The honest scheme and every
adversary slot use that same permutation throughout the game. `parallelRpmWin_eq` identifies this game
with `Parallel.rpmWin` via `keccakStateEquiv`, which splits a state into its rate and capacity. The
assumption is an ideal permutation, not a claim about the fixed Keccak permutation.

Each of at most `q` rounds has `P` simultaneous slots. A slot leaves its input `x` unchanged and XORs
`π(x)` or `π⁻¹(x)` into its response. Inputs can repeat and directions can differ in one round. All
slots may be entangled with each other and with the workspace. Joint computation and communication are
unrestricted between rounds, but a slot cannot depend on another response from the same round.

* `Parallel.permutations` takes a classical direction vector per round.
* `Parallel.choicePermutations` gives each slot its own coherent direction bit. The simulation uses
  one forward and one inverse slot per logical slot in the same round. The unused query acts on a
  uniform superposition of responses, which XOR leaves invariant. The direction is not measured.
  The bound therefore uses twice the width, not twice the depth.

`Parallel.Bounded` separately caps classical signing requests on every path at 340,000 for `standard`
and 32,610,000 for `automated`. Requests can be interleaved with rounds, cost no permutation depth,
and count even if repeated or unsuccessful. A forgery must verify and its exact message and signature
bytes must not have been returned together by the signer. Width one recovers the corresponding scalar
games (`parallelQrpmSecure_one`, `parallelQrpmChoiceSecure_one`). Width zero still permits signing
requests and a forgery attempt.

### Bounds for arbitrary width and depth

`parallelQrpmUnforgeability` and `parallelQrpmChoiceUnforgeability` use the same
[probability bound](Proof/Qrpm/Parallel/Curve.lean) for all natural `P` and `q`. Write `B = P` for
direct access and `B = 2P` for coherent direction choice. The bound is

    min(1, (c · q · √B / 2^72 + 17 · √(B · q · L) / 2^72 + 2^(-f))²).

`L` is the stopped randomizer search window, not the signing budget. The search term charges a joint
layer rather than `B` sequential queries. The window term accounts for prior exposure, including
rejected trials. The last term covers costs independent of the adversary's permutation queries.
The following simpler bounds hold for the same `B`, so the leading probability term grows as
`P · q²`, not `(P · q)²`.

| Profile | `c` | `L` | `f` | Polynomial upper bound |
|---|---:|---:|---:|---|
| standard | 31 | `2^17` | 26 | `(2883 · B · q² + 867 · B · q · 2^17) / 2^144 + 3 / 2^52` |
| automated | 35 | 1 | 23 | `(3675 · B · q² + 867 · B · q) / 2^144 + 3 / 2^46` |

### MAXDEPTH and logical work

For each depth cap `Q`, the table gives the largest logical width `P₀` for which the sharper bound
at depth `Q` is at most `1/2`. `parallelRpmWidth_boundary` also proves the bound exceeds `1/2` at
`P₀ + 1`; this is a boundary of the estimate, not an attack. For any `q ≤ Q`, the work theorems
`parallelPermutationWin_work_half` and `parallelRpmChoiceWin_work_half` allow `P · q ≤ P₀ · Q`,
even when `P > P₀`. Work counts logical oracle slots, not the extra slots in the coherent simulation.

| `Q` | Standard direct | Standard coherent | Automated direct | Automated coherent |
|---|---:|---:|---:|---:|
| `2^20` | 7,403,580,417,263,344,626,331,276,992 | 3,701,790,208,631,672,313,165,638,496 | 8,270,683,807,166,434,950,769,459,421 | 4,135,341,903,583,217,475,384,729,710 |
| `2^30` | 9,943,045,753,285,439,759,564 | 4,971,522,876,642,719,879,782 | 7,894,789,050,878,693,562,853 | 3,947,394,525,439,346,781,426 |
| `2^40` | 9,594,047,798,358,749 | 4,797,023,899,179,374 | 7,529,273,781,387,155 | 3,764,636,890,693,577 |
| `2^50` | 9,152,953,758 | 4,576,476,879 | 7,180,481,470 | 3,590,240,735 |
| `2^60` | 8,729 | 4,364 | 6,847 | 3,423 |
| `2^64` | 34 | 17 | 26 | 13 |

For fixed width caps `1, 2^10, 2^20, 2^30, 2^40, 2^50, 2^60`, `parallelPermutationWin_grid` and
`parallelRpmChoiceWin_grid` bound all widths and depths up to the selected column and row. The
[168 kernel-checked entries](Proof/Qrpm/Parallel/Tables/Data.lean) use `(n, e)` for `n / 2^e`;
`(1, 0)` gives only the probability cap.

## Multi-user parallel-depth QROM

In the [multi-user game](Model/Quantum/Multi/SufCma.lean), the adversary receives all `n` public
keys and chooses which user to forge for when it returns its forgery. The keys use independent
uniform 256-bit seeds. All users and the adversary share **one** pair of independent uniform
random functions: `H` returns 256 bits and `X` returns 18,432 bytes. Each oracle XORs its output
into the response register. The [security theorems](Statements/QuantumMultiUserSecurity.lean)
allow any finite address type and any encoding injective on byte strings of length at most 688.

One round permits `P` simultaneous queries, including duplicate addresses, with arbitrary
entanglement and communication between rounds. `Multi.hashes` takes a classical vector of port
choices; `Multi.choiceHashes` allows a coherent choice of `H` or `X` in each slot. Both have the
same bound at width `P` and depth `q`. Work `P · q` counts oracle slots, not signing requests.

### Signing budgets and freshness

Every classical signing request specifies a user and a message. On every execution path it costs
one unit of the total budget `B` and one unit of that user's budget `s`, even for a repeated
request or a failed signature. It costs no oracle depth. The profile sets `s` to 340,000 for
`standard` and 32,610,000 for `automated`. The effective total cap is `min(B, n · s)`.

* `shared` sets `B = s` across all users.
* `perUser` sets `B = n · s`, allowing each user the full `s` requests.

A forgery wins if it verifies for the selected user and the log contains no successful reply
with that exact user, message and signature byte string. A reply for another user does not
exclude a forgery. For `n = 1`, the game is the single-key parallel game with cap `min(B, s)`;
at width one this also recovers the scalar game (`multiSecure_one`, `multiSecure_one_one`).

### Advantage and work bounds

`qromMultiUnforgeability` and `qromMultiChoiceUnforgeability` bound the winning probability by
`Multi.curve p n B P q` for every positive population and all natural `B`, `P` and `q`.
The [curve](Proof/Qrom/Multi/Curve.lean) accounts for collisions of seeds and public fields.
For distinct public fields, an addressed hash input identifies at most one user. Thus the proof
can bound a fresh query using the largest coverage fraction, rather than summing the fractions
over all users. The [forecast](Proof/Qrom/Multi/Price.lean) takes the smaller of two bounds:
coverage from pooling the allowed requests, and expected maximum coverage from separate
full-budget streams. `multiRomAt_forecast` and `multiRomChoiceAt_forecast` use this minimum
directly; the numerical tables use the certified upper bound `Multi.certPrice`.

For either port model, `multiRom_closed` and `multiRomChoice_closed` give the simpler bound

    min(1, (C · P · q² + 3 · P · q · L) / 2^144 + 2^(-f)).

Here `L` is the randomizer search window: `2^17` for `standard` and 1 for `automated`. Choose a
population cap `N ≥ n`. The table gives `C` by policy and `f` for both policies.

| Profile | `N` | `C` shared | `C` per user | `f` |
|---|---:|---:|---:|---:|
| standard | `2^10` | 79 | 789 | 76 |
| standard | `2^20` | 79 | 17,758 | 66 |
| standard | `2^30` | 79 | 253,581 | 56 |
| standard | `2^40` | 79 | 2,469,280 | 46 |
| automated | `2^10` | 99 | 321 | 68 |
| automated | `2^20` | 99 | 3,426 | 58 |
| automated | `2^30` | 99 | 37,737 | 48 |
| automated | `2^40` | 99 | 278,521 | 38 |

For **`n ≤ 2^40` and `q ≤ 2^40`**, both profiles and both port models have success probability
at most `1/2` for work up to **`2^97` shared** or **`2^83` per user**. These are total oracle
work limits, not work per key (`multiRom_depth40_half`, `multiRomChoice_depth40_half`).

The [tables](Proof/Qrom/Multi/Tables/Data.lean) use depth caps `Q = 2^i` for
`i = 20, 30, 40, 50, 60, 64`. At each population cap `N` and depth cap `Q`, `multiWidth_boundary`
proves that the unclipped certified bound is at most `1/2` at `P₀ = Multi.lastWidth` and exceeds
`1/2` at `P₀ + 1`. This is a boundary of the estimate, not an attack. The work theorems
`multiRom_work_half` and `multiRomChoice_work_half` allow any `q ≤ Q` with `P · q ≤ P₀ · Q`,
even if `P > P₀`. The 672 dyadic grid bounds also cover every smaller width and depth up to
the chosen caps, with width caps `1, 2^10, 2^20, 2^30, 2^40, 2^50, 2^60`.

## Multi-user parallel-depth QRPM

[The security theorems](Statements/QuantumMultiUserRpmSecurity.lean) use `Spec.scheme` with one
uniform random permutation of the 1,600-bit Keccak state, shared by all `n` independently seeded
keys. The adversary sees all public keys and chooses the target user in its forgery. The exact
message and signature pair must verify and must not have been returned for that user. Reusing a
message with a different valid signature counts as a forgery.

Each classical signing request, including a repeat or a failure, counts against both the total
cap `B` and the requested user's limit `s` (340,000 standard, 32,610,000 automated). The general
bound accepts any `B`. The tables use `B = s` (shared) or `B = n · s` (per user).

In each of `q` rounds the adversary can query `P` slots simultaneously, with arbitrary entanglement
and communication between rounds. Each slot uses the permutation or its inverse. A classical vector
of directions uses width `m = P` in `Multi.Qrpm.curve`; a coherent direction choice in each slot
uses `m = 2P` at the same depth. In both cases work is `P · q`, counted across all users.

For **`1 ≤ n ≤ 2^40` and `q ≤ 2^40`**, either profile has forgery probability at most `1/2`
under the following sufficient total work limits (`multiPermutationWin_depth40_half` and
`multiRpmChoiceWin_depth40_half`):

| Signing budget | Classical directions | Coherent directions |
| --- | ---: | ---: |
| Shared | `2^92` | `2^91` |
| Per user | `2^78` | `2^77` |

For a population cap `N = 2^10, 2^20, 2^30, 2^40`, the closed bounds for `1 ≤ n ≤ N` are
`min(1, (c₁ · P · q² + c₂ · P · q · L) / 2^144 + 2^(-b))`. Here `Multi.Qrpm.c1` selects the
coefficient by profile, budget, population cap and direction mode; `c₂` is 1,587 for classical
and 3,174 for coherent directions. `L` is `2^17` for standard and `1` for automated. The respective
values of `b` are 44, 34, 24 and 14.

The [certified tables](Proof/Qrpm/Multi/Tables/Data.lean) give finer bounds for depth caps
`Q = 2^20, 2^30, 2^40, 2^50, 2^60, 2^64`. At `n = N` and `q = Q`, `multiRpmWidth_boundary`
places the certified curve at or below `1/2` at `P₀ = Multi.Qrpm.lastWidth` and above `1/2`
at `P₀ + 1`. This is a boundary of the estimate, not an attack. The work theorems cover any
`q ≤ Q` and `P · q ≤ P₀ · Q`, even when `P > P₀`.
