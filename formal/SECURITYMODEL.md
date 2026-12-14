# Security model

How the security theorems of `Statements/Security.lean` are stated: the game of `Model/SufCma.lean`, what counts
as the adversary's work, and the theorems for one and for many users.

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
security theorems have `bounds = [({signTarget}, limit)]`, with the signing limit of the profile (130,687 for
`standard`, 33,981,680 for `automated`): the signing limit applies only to the user of the forgery. Signing requests
for the other users are not limited, and in a mode that counts neither `sign` nor `signer` they are not charged
either. The one-user theorems `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` are the case
`maxUsers = 1`.

`signTarget` counts every signing request for the user of the forgery, including repeated requests and requests
that return no signature. It does not count distinct messages or returned signatures. The reference signer and
verifier do not enforce the signing limits. The theorems are for a classical adversary in the random permutation
model: they give no bound for a quantum adversary or for Keccak-f[1600] itself.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition follows their *Definition 5*, with the bounds on the work and on the signing requests as part of the
event: it bounds, for every adversary, the probability of winning within the bounds. For an adversary that stays
within the bounds on every run, this is the probability that it wins.

Our one-user SUF-CMA theorems use their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the
random permutation oracle (`π` and `π⁻¹`), and also the 920 calls to `π` that are needed to verify the forgery (see
`QueryKind`). In their most conservative mode, `{q_H}`, our bound becomes `(q + 920) / 2^159`.

## The multi-user theorems

`multiUserUnforgeabilityStandardUsers k` and `multiUserUnforgeabilityAutomatedUsers k` (`Statements/Security.lean`)
give `159 − k` bits for up to `2^k` users, in the counting mode `{direct, keygen, signer, verifier}`: `q` counts the
adversary's calls of `π` and `π⁻¹`, and the calls of `π` of key generation (of all users), of the signer (for all
users) and of the verification of the forgery.

The loss of `k` bits is not tight. `multiUserUnforgeabilityStandardSignMode` and
`multiUserUnforgeabilityAutomatedSignMode` (`Statements/Security.lean`) come from a direct proof for many users
instead, which follows the random-oracle analysis of
[`b-wagn/sphincs-multi-user-fv`](https://github.com/b-wagn/sphincs-multi-user-fv) (`Proof/MultiUser/`). They give
154, 148, 144 and 140 bits (standard) and 155, 151, 147 and 144 bits (automated) for up to `2^10`, `2^20`, `2^30`
and `2^40` users. Their counting mode is `{direct, sign, verifier}`: `q` counts the adversary's calls of `π` and
`π⁻¹`, its signing requests for all users (one unit each, not the signer's calls) and the calls of `π` of the
verification of the forgery. The signing requests have to be charged: the transfer from the random permutation to
two random oracles (Keccak-256 and SHAKE256) loses `Q² / 2^509` for `Q` calls of `π` and `π⁻¹` in all, including
those of key generation and of the signer, so the number of signatures must be bounded by the work. As before,
only the requests for the user of the forgery are limited (130,687 or 33,981,680); the other users sign as often
as the adversary asks.

In the random-oracle model, for `N` users and `qH` hash calls (the adversary's own and the 900 of verification),
the forgery probability is at most (`MultiUser.muRomBound`, `Reduction/ForgeryBound.lean`)

    qH · (coverMax + 6 / 2^160 + 2N / 2^256) + N (N − 1) / 2 · (1 / 2^256 + (2 · hashes + 1 + 4 qH) / 2^320),

where `hashes ≤ 2^62 + 2^58` counts the hashes of a key and `coverMax` is the expected largest fraction, over the
`N` users, of the digests that are covered by the FORS openings of that user's own signatures, at most 130,687 or
33,981,680 each. The kernel checks an upper bound on `coverMax` for each number of users from a table of moments
of the FORS cover (`Proof/MultiUser/Parameters/`). The terms `6 / 2^160` (collisions and guesses of 160-bit
hashes) cap the bits at about 157 even for few users, so for one user the one-user theorems with 159 bits remain
the stronger ones. For many users the direct proof loses much less than the guessing reduction: at `2^20` users
148 or 151 bits instead of 139, at `2^40` users 140 or 144 instead of 119.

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
limit (130,687 for `standard`, 33,981,680 for `automated`), and each reduction is held to the limit of its profile.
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

## BUFF properties not covered
We define and prove strong unforgeability but none of the [BUFF properties](https://eprint.iacr.org/2020/1525).
We do not make any claims about security of the scheme with respect to such properties. For instance, an attacker can
use a collision search to break MBS (one of the BUFF properties) with effort significantly below `2^100`. Applications
that need such properties must get them in another way, e.g., by applying the paper's BUFF transform.

## Quantum adversaries

[The seven security theorems](Statements/QuantumSecurity.lean) cover one key. For each profile they
bound strong forgery in three experiments: two ideal random functions (QROM), a random permutation
and its inverse (QRPM), and the same permutation with measured queries (RPM). The seventh theorem,
`parallelSecure_one`, identifies one slot per round with sequential access to a sampled unitary oracle.

[The security predicates](Model/Quantum/Security.lean) specify which adversaries each bound covers.
`QromSecure` covers both ways of choosing a hash oracle. `QrpmDirectSecure` and `QrpmCoherentSecure`
distinguish classical and coherent choice of direction. `MeasuredRpmSecure` counts individual measured
calls. All four test budgets on the winning run.

### The game

[`Model/Quantum/SufCma.lean`](Model/Quantum/SufCma.lean) defines the game. A world is sampled once, uniformly: the
primitive and the 32-byte seed of the key. Key generation, the signer, the verifier of the forgery and the
adversary all use this one primitive. The adversary (`Adversary`) gets the public key and runs a quantum program
with arbitrary finite workspace, local unitaries and measurements, and two kinds of calls (`Port`):

* `direct i`: a quantum call of port `i` of the primitive on the register `R i` of query input and response. The
  call is not logged and, except in the measured RPM, not measured; the rest of the adversary's state may be
  entangled with the register.
* `sign m`: a classical signing request for a message `m` of 40 bytes, answered with `some` signature bytes or
  with `none` if the signer gives up. The reference signer is deterministic, so a repeated request gets the same
  answer.

The adversary outputs a message and arbitrary signature bytes. `winsWithin h q s` checks three conditions
on the same run:

1. The verifier accepts a fresh forgery. The log has no entry for this message answered with `some` of
   exactly these signature bytes. A different valid signature on a signed message is fresh.
2. `directCount ≤ q`, across all ports together.
3. `signCount ≤ s`. This count is the length of the signing log. Repeated requests and `none` answers
   each cost one request; `none` does not block a forgery.

[`countBy`](Model/Quantum/SufCma.lean) counts calls without measuring the query registers.
`winWithin` is the probability mass of the joint event at a fixed world. `sampledWinWithin` averages it
over worlds. `Secure μ O h limit bound` requires this mass to be at most `bound q` for **every** adversary
and every `q`, with `s = limit` (130,687 for `standard`, 33,981,680 for `automated`). An over-budget
run contributes zero; it neither disqualifies the adversary nor changes the weight of other runs. There is
no conditioning on staying within budget. Calls internal to key generation, signing and verification do
not count toward `q`.

### The three models

The [sampled worlds](Model/Quantum/Security.lean) fix the primitive and key seed. The
[oracle actions](Model/Quantum/Oracles.lean) add the answer into the response register,
`|x, y⟩ ↦ |x, y + f x⟩`, with XOR on bits.

* **QROM** (`quantumHashes`, theorems `qromUnforgeabilityStandard` and `qromUnforgeabilityAutomated`). The world
  is two independent uniform functions `H : D → 256 bits` and `X : D → 163,840 bits`, and the seed. Port `false`
  is `H`, port `true` is `X`. The [honest algorithms](Model/Quantum/HashScheme.lean) compute Keccak-256 of `m` as
  the bytes of `H (enc m)` and SHAKE256 of `m` with `l` output bytes as the first `l` of the 20,480 bytes of
  `X (enc m)`; the adversary gets the full answer of `X`. The theorems hold for every finite input type `D` and
  every encoding `enc : Bytes → D` that is injective on strings of at most 842 bytes, the longest input of the
  signer and of the verifier. This maximum is the 20-byte parameter, 22-byte address and
  40 chain endpoints of 20 bytes each. Longer strings may share points with others.
  `romWinWithin` uses the [concrete encoding](Proof/Quantum/Games/Encoding.lean) `address`: the length
  and the bytes padded with zeros to 842.
* **QRPM** (`quantumPermutation`, theorems `qrpmUnforgeabilityStandard` and `qrpmUnforgeabilityAutomated`). The
  world is a uniform permutation `π` of the Keccak state and the seed. The register is the state as 1,088 rate and
  512 capacity bits (`X × Z`, `keccakStateEquiv`); port `false` adds `π x`, port `true` adds `π⁻¹ x`. The honest
  algorithms ([`permHonest`](Model/Quantum/Security.lean) via [`schemeAt`](Model/Quantum/Oracles.lean))
  run [`Spec.scheme`](Scheme/Spec.lean) with the same `π` as Keccak-f.
  [`Oracles.lean`](Model/Quantum/Oracles.lean) defines the change of register encoding.
* **Measured RPM** (`classicalPermutation`, theorems `rpmMeasuredUnforgeabilityStandard` and
  `rpmMeasuredUnforgeabilityAutomated`). The world, registers and honest algorithms are those of the QRPM, but each
  direct call first measures its query input and then adds the answer. The outcome is not given to the
  adversary. Stopping before the first excess call preserves the in-budget winning mass. The resulting
  strategy is no better than a deterministic classical query strategy within the same budgets. The classical
  `{direct, verifier}` bound is `(q + 920) / 2^159`: the extra 920 pays for final verification in that
  bound, not additional queries available to the adversary.

Names of supplementary results below are relative to `leanSphincs.QuantumEstimates` in the
[scalar](Proof/Quantum/Results/Scalar.lean), [parallel QROM](Proof/Quantum/Results/ParallelQrom.lean)
and [parallel QRPM](Proof/Quantum/Results/ParallelQrpm.lean) proof modules. The headline theorems do not
depend on these estimates in their statements.

### Coherent choice of port

The ports of `Port` are classical labels. For [coherent choice](Model/Quantum/Security.lean) the adversary
calls a single port on a register carrying the choice: `Bool × ((X × Z) × (X × Z))` for QRPM (`Choice.rpmChoiceReg`,
`false` is `π`), the typed sum of the digest and expansion registers for the QROM (`Choice.romChoiceReg`). A
compiler routes the register by controlled swaps to the chosen port and a dummy `|x₀⟩ ⊗ |+⟩`, which every oracle
fixes, to the other, calls both ports once and undoes the routing. It does not measure the choice and makes no
setup call. The winning event counts `q` coherent calls. The scalar bounds `romChoiceWin_le` and
`rpmChoiceWin_le` evaluate the direct curve at `2q` to pay for the simulation.

### Width one

`parallelSecure_one` identifies the single-slot and sequential games. The parallel bounds below
apply at width one even beyond the `2^65` direct-query cutoff of the separate
[scalar estimates](Proof/Quantum/Bounds/Scalar.lean). With `q ≤ 2^72`, even the largest quadratic
term in the four parallel bounds is at most `7776/2^16`; adding the linear term and the floor
still gives less than `1/8`. These are one-key bounds. The `2^160` denominator comes from the
20-byte hash width, not a claim of 160 bits of security against a quantum adversary.

## Parallel-depth QROM

A width `P` adversary can issue `P` simultaneous queries per round. `q` counts sequential rounds,
and `P · q` counts available oracle slots, not gates, signing requests or honest calls. At depth
at most `2^40`, forgery probability is at most `1/2` for up to **`2^114` slots for standard** or
**`2^113` for automated**, including coherent port choice.

### One round

[`Parallel.Secure`](Model/Quantum/SufCma.lean) uses the same `QuantumGame.Secure` game with a wider direct
register. In a direct round the adversary selects a classical vector of `P` ports. Slot `j` carries an
input and response of the type for its own port. `Parallel.act` applies the selected XOR oracle to each
slot simultaneously. The slots share the **same** sampled `H` and `X` throughout the game. Inputs can
repeat: two slots querying the same port at the same input receive the same function value.

All slots and the rest of the workspace may be entangled. Between rounds the adversary may communicate
and compute jointly without restriction. It cannot use one slot's response to choose another input in
the same round. `Parallel.choiceHashes` instead lets each slot carry its own coherent choice of `H` or
`X` in the sum of the two register types. The tag is not measured. Both games use the finite input type
`D` and the encoding `enc` injective on inputs of at most 842 bytes described above.

In the [parallel games](Model/Quantum/Security.lean) each direct round costs one unit of depth,
regardless of its port vector. Signing requests may be made adaptively before, between or after rounds.
They cost no depth. Only runs within both the depth and signing limits contribute to the bound, with the
same acceptance and exact-byte freshness tests. At `P = 1` the
[register conversion](Proof/Quantum/Parallel/OneDef.lean)
preserves this event for every pair of budgets (`parallelSecure_one`, `parallelRomAt_one`,
`parallelRomChoiceAt_one`). At `P = 0` the direct register has one basis state; a direct command still
costs one round. Signing requests and a final forgery remain possible at depth zero.

### Bounds for arbitrary width and depth

`qromParallelUnforgeability` and `qromParallelChoiceUnforgeability` give the same upper bound
`Parallel.curve p P q` for every natural `P` and `q`. This does not require simulating coherent choice
by two rounds. The comparison with private expansion and randomizer functions is made on the whole
controlled layer. Once the expansion table is independent of the honest expansion material, its public
queries can be answered locally, leaving at most one layer of digest queries per round.

The curve in [`Proof/Quantum/Bounds/Parallel.lean`](Proof/Quantum/Bounds/Parallel.lean) is

    min(1, (q · √P · alpha(p) + √(P · q · L / 2^160) + floorAmp(p))²).

Here `L` is the randomizer search cutoff (`2^20` for `standard`, `1` for `automated`). The scan term
accounts for prior queries to the search window, including rejected predecessors. `alpha` combines
the fresh-target and hidden-input costs of a layer. `floorAmp` covers costs independent of the public
queries, including verification. For repeated inputs, subtracting the representative response from
the other responses reduces a layer to one lookup per distinct address without measuring the address
pattern. The squared leading term therefore scales as `P · q²`, not `(P · q)²`.

The following simpler bounds hold for either port interface (`parallelRom_standard_closed`,
`parallelRom_automated_closed` and their `parallelRomChoice` counterparts):

| Profile | Upper bound on the winning probability |
|---|---|
| standard | `(73 · P · q² + 3 · P · q · 2^20) / 2^160 + 2^-84` |
| automated | `(106 · P · q² + 3 · P · q) / 2^160 + 2^-84` |

### MAXDEPTH and total work

The [grid](Proof/Quantum/Bounds/Grid.lean) and [QROM tables](Proof/Quantum/Bounds/QromTables.lean)
use the sharper curve. For any `q ≤ Q`, `parallelRom_work_half` and `parallelRomChoice_work_half`
allow `P · q ≤ P₀ · Q`, even when `P > P₀`. `parallelWidth_boundary` proves that at depth `Q`
the curve is at most `1/2` for width `P₀` but greater than `1/2` for `P₀ + 1`. This describes the
bound, not an attack. `parallelRom_grid` and `parallelRomChoice_grid` bound all widths and depths
up to each selected grid column and row. The first six rows use those indexed results; the
`2^72` row uses `Parallel.boundary72`, `Parallel.work_half72` and `Parallel.curve_grid72`.
The [width-one corollaries](Proof/Quantum/Results/WidthOne.lean) apply that row directly to
sequential adversaries, including those with coherent port choice.

| MAXDEPTH `Q` | Standard `P₀` | Automated `P₀` |
|---|---:|---:|
| `2^20` | 18,943,234,588,306,882,827,259,680,295,154,411 | 18,929,525,504,284,501,941,084,308,654,271,045 |
| `2^30` | 25,821,152,313,115,710,202,325,545,550 | 18,058,368,243,043,639,736,985,298,870 |
| `2^40` | 24,928,684,079,549,277,789,357 | 17,221,973,870,681,635,632,715 |
| `2^50` | 23,782,983,328,917,544 | 16,424,159,280,783,646 |
| `2^60` | 22,681,492,770 | 15,663,299,027 |
| `2^64` | 88,599,606 | 61,184,761 |
| `2^72` | 1,351 | 933 |

## Parallel-depth QRPM

For `q ≤ 2^40`, `parallelPermutationWin_depth40_half` gives a forgery probability of at most
`1/2` through **`2^109` direct slots for standard** or **`2^108` for automated**. With coherent
direction choice `parallelRpmChoiceWin_depth40_half` gives the same guarantee through `2^108`
and `2^107` logical slots respectively. These work bounds use the sharper curve below.

### Permutation access

`Parallel.permutationWinWithin` samples one permutation of the 25 Keccak lanes. The honest scheme and every
adversary slot use that same permutation throughout the game. `parallelRpmWin_eq` identifies this game
with `Parallel.rpmWinWithin` via `keccakStateEquiv`, which splits a state into its rate and capacity. The
assumption is an ideal permutation, not a claim about the fixed Keccak permutation.

Each round has `P` simultaneous slots. A slot leaves its input `x` unchanged and XORs
`π(x)` or `π⁻¹(x)` into its response. Inputs can repeat and directions can differ in one round. All
slots may be entangled with each other and with the workspace. Joint computation and communication are
unrestricted between rounds, but a slot cannot depend on another response from the same round.

* `Parallel.permutations` takes a classical direction vector per round.
* `Parallel.choicePermutations` gives each slot its own coherent direction bit. The simulation uses
  one forward and one inverse slot per logical slot in the same round. The unused query acts on a
  uniform superposition of responses, which XOR leaves invariant. The direction is not measured.
  The bound therefore uses twice the width, not twice the depth.

A win requires at most `q` logical rounds and at most 130,687 signing requests for `standard`
or 33,981,680 for `automated`. Requests can be interleaved with rounds, cost no permutation depth,
and count even if repeated or unsuccessful. A forgery must verify and its exact message and signature
bytes must not have been returned together by the signer. Width one recovers the corresponding scalar
games (`parallelQrpmSecure_one`, `parallelQrpmChoiceSecure_one`). Width zero still permits signing
requests and a forgery attempt.

### Bounds for arbitrary width and depth

`parallelQrpmUnforgeability` and `parallelQrpmChoiceUnforgeability` use the same
[probability bound](Proof/Quantum/Bounds/Parallel.lean) for all natural `P` and `q`. Write `B = P` for
direct access and `B = 2P` for coherent direction choice. The bound is

    min(1, (c · q · √B / 2^80 + 24 · √(B · q · L) / 2^80 + 2^(-f))²).

`L` is the proof cutoff for the stopped randomizer search, not the signing budget. The actual
signer allows `2^32` attempts. The standard profile keeps `2^20` of the `2^30` leaves, so a
uniform message digest lands with probability `2^-10`; the automated profile keeps all leaves. The search term charges a joint
layer rather than `B` sequential queries. The window term accounts for prior exposure, including
rejected trials. The last term covers costs independent of the adversary's permutation queries.
The following simpler bounds hold for the same `B`, so the leading probability term grows as
`P · q²`, not `(P · q)²`.

| Profile | `c` | `L` | `f` | Polynomial upper bound |
|---|---:|---:|---:|---|
| standard | 30 | `2^20` | 28 | `(2700 · B · q² + 1728 · B · q · 2^20) / 2^160 + 3 / 2^56` |
| automated | 36 | 1 | 28 | `(3888 · B · q² + 1728 · B · q) / 2^160 + 3 / 2^56` |

### MAXDEPTH and logical work

For each depth cap `Q`, the table gives the largest logical width `P₀` for which the sharper bound
at depth `Q` is at most `1/2`. `parallelRpmWidth_boundary` also proves the bound exceeds `1/2` at
`P₀ + 1`; this is a boundary of the estimate, not an attack. For any `q ≤ Q`, the work theorems
`parallelPermutationWin_work_half` and `parallelRpmChoiceWin_work_half` allow `P · q ≤ P₀ · Q`,
even when `P > P₀`. Work counts logical oracle slots, not the extra slots in the coherent simulation.
For `Q = 2^72`, `Parallel.Qrpm.width_boundary72`, `Parallel.Qrpm.work_half72` and
`Parallel.Qrpm.curve_grid72` extend the six indexed rows to the final depth.

| `Q` | Standard direct | Standard coherent | Automated direct | Automated coherent |
|---|---:|---:|---:|---:|
| `2^20` | 227,919,749,962,143,889,934,972,604,255,223 | 113,959,874,981,071,944,967,486,302,127,611 | 512,152,355,290,407,222,425,051,942,346,896 | 256,076,177,645,203,611,212,525,971,173,448 |
| `2^30` | 670,315,598,847,966,149,006,705,695 | 335,157,799,423,983,074,503,352,847 | 489,042,827,010,421,564,980,907,792 | 244,521,413,505,210,782,490,453,896 |
| `2^40` | 670,577,262,004,974,176,812 | 335,288,631,002,487,088,406 | 466,405,968,228,910,210,517 | 233,202,984,114,455,105,258 |
| `2^50` | 640,480,666,403,118 | 320,240,333,201,559 | 444,799,940,835,595 | 222,399,970,417,797 |
| `2^60` | 610,838,854 | 305,419,427 | 424,194,295 | 212,097,147 |
| `2^64` | 2,386,092 | 1,193,046 | 1,657,008 | 828,504 |
| `2^72` | 36 | 18 | 25 | 12 |

For fixed width caps `1, 2^10, 2^20, 2^30, 2^40, 2^50, 2^60`, `parallelPermutationWin_grid` and
`parallelRpmChoiceWin_grid` bound all widths and depths up to the selected column and row. The
[196 kernel-checked entries](Proof/Quantum/Bounds/QrpmTables.lean) use `(n, e)` for `n / 2^e`;
`(1, 0)` gives only the probability cap.

## Multi-user parallel-depth QROM

The [multi-user game](Model/Quantum/MultiSufCma.lean) gives the adversary all `n` public keys
and lets it select the user on each signing request and on the final forgery. The
[QROM experiment](Model/Quantum/MultiSecurity.lean) draws independent key seeds but only one
pair of random functions. All users, the adversary and the verifier use that pair. A round has
`P` simultaneous XOR queries. Slots can repeat an address, be entangled and select the digest
or expansion oracle separately, by a classical port vector or coherently. Both choices have
the same bound. The input encoding must be injective through 842 bytes. Expansion requests
read prefixes of a single 20,480-byte response at the encoded input.

The [headline bounds](Statements/QuantumMultiUserSecurity.lean) apply to every adversary.
A run counts if the selected user verifies the forgery, the exact user, message and signature
bytes were never returned by a successful signing request, and the run used at most:

* `q` direct rounds,
* `B` signing requests in total, and
* `s` signing requests for **each** user, even one not selected for the forgery.

Failed and repeated requests count. Over-budget runs contribute zero, without renormalizing
the remaining probability. With one user the signing cap is `min(B,s)`; at width one this
also recovers the sequential unitary game.

### Signing budgets and multi-user bounds

The standard profile has `s = 130,687` and search window `L = 2^20`; the automated profile has
`s = 33,981,680` and `L = 1`. The shared policy sets `B = s`; the per-user policy sets `B = n·s`.
For other caps the [general estimates](Proof/Quantum/Results/MultiQrom.lean) use
`t = min(B,n·s)`. The [price](Proof/Qrom/Multi/Price.lean) bounds the expected largest covered
fraction of the full digest space. It includes the landing probability. The [curve](Proof/Qrom/Multi/Curve.lean)
uses zero for no requests. For `0 < t ≤ s` the price is bounded by `4,242 / (10,000·2^160)`
for standard and `15,668 / (10,000·2^160)` for automated. For `t > s`, use the first population
row covering `n`, with price at most `v / (1,000·2^e)`. Above `2^40` users the general estimate
retains the minimum of the pooled and separate forecasts instead of extrapolating the table.

| Users up to | Standard `(v,e)` | Automated `(v,e)` |
|---:|---:|---:|
| `2^10` | (728,154) | (680,155) |
| `2^20` | (622,148) | (710,151) |
| `2^30` | (719,144) | (595,147) |
| `2^40` | (564,140) | (807,144) |

For any positive population up to the indicated cap, the winning probability is at most
`min(1, (C·P·q² + 3·P·q·L) / 2^160 + 2^(-g))`. The column `W` gives a separate half-success
guarantee: if `q ≤ 2^40` and `P·q ≤ W`, the probability is at most `1/2`. This uses the sharper
curve, not the polynomial. Work counts query slots, not gates or signing requests.

| Profile | Budget | Users up to | C | g | W |
|---|---|---:|---:|---:|---:|
| Standard | Shared | `2^10` | 73 | 85 | `2^114` |
| Standard | Shared | `2^20` | 73 | 80 | `2^114` |
| Standard | Shared | `2^30` | 73 | 70 | `2^114` |
| Standard | Shared | `2^40` | 73 | 60 | `2^114` |
| Standard | Per user | `2^10` | 1,072 | 85 | `2^110` |
| Standard | Per user | `2^20` | 47,373 | 80 | `2^105` |
| Standard | Per user | `2^30` | 854,578 | 70 | `2^100` |
| Standard | Per user | `2^40` | 10,667,779 | 60 | `2^97` |
| Automated | Shared | `2^10` | 106 | 80 | `2^113` |
| Automated | Shared | `2^20` | 106 | 70 | `2^113` |
| Automated | Shared | `2^30` | 106 | 60 | `2^113` |
| Automated | Shared | `2^40` | 106 | 50 | `2^113` |
| Automated | Per user | `2^10` | 562 | 80 | `2^111` |
| Automated | Per user | `2^20` | 7,135 | 70 | `2^107` |
| Automated | Per user | `2^30` | 89,819 | 60 | `2^104` |
| Automated | Per user | `2^40` | 958,766 | 50 | `2^100` |

### Width limits for multiple users

The [numerical tables](Proof/Qrom/Multi/Tables/Data.lean) give seven depth caps and seven
width caps for each of the 16 rows above. The 784 grid entries cover all smaller widths and
depths. For each depth cap `Q`, `lastWidth` is the largest integer `w` for which the unclipped
curve at the population endpoint and depth `Q` is at most `1/2`; `w+1` exceeds `1/2`.
This is a boundary of the estimate, not an attack. For `q ≤ Q`, the work guarantee is
`P·q ≤ w·Q`. The table below gives **widths** at the largest population, `n = 2^40`.

| Q | Standard shared | Standard per user | Automated shared | Automated per user |
|---:|---:|---:|---:|---:|
| `2^20` | 18,943,234,515,267,842,340,562,801,620,715,966 | 186,705,138,193,112,433,048,605,177,949 | 18,929,524,646,073,329,138,747,777,405,293,236 | 2,079,585,053,799,137,369,962,248,553,673 |
| `2^30` | 25,821,152,200,856,200,548,741,050,841 | 178,238,884,484,915,690,972,700 | 18,058,367,424,321,022,545,244,051,049 | 1,983,253,492,376,288,746,571,564 |
| `2^40` | 24,928,683,970,708,900,111,683 | 169,987,304,162,889,753 | 17,221,973,089,878,894,524,472 | 1,891,378,116,424,207,821 |
| `2^50` | 23,782,983,225,065,546 | 162,112,688,755 | 16,424,158,536,151,887 | 1,803,758,738,142 |
| `2^60` | 22,681,492,671 | 154,602 | 15,663,298,317 | 1,720,198 |
| `2^64` | 88,599,606 | 603 | 61,184,759 | 6,719 |
| `2^72` | 1,351 | 0 | 933 | 0 |

## Multi-user parallel-depth QRPM

The [multi-user game](Model/Quantum/MultiSufCma.lean) samples one uniform permutation of the
1,600-bit Keccak state and an independent signing seed for each of `n` keys. The
[permutation experiments](Model/Quantum/MultiRpmSecurity.lean) use this same permutation for
key generation, signing, verification and the adversary's forward and inverse queries.
The adversary sees all public keys and chooses the user to attack. A valid signature must be
fresh for that user: the same message and signature returned for a different user do not
constitute a replay. Failed and repeated signing requests count against both caps. Only runs
within the depth, total signing and per-user signing budgets contribute to success.

Each of `q` rounds allows `P` simultaneous queries with an arbitrary shared quantum workspace.
In the direct experiment the adversary supplies a classical vector of directions. In the
coherent experiment each slot may select its direction in superposition. A coherent round is
simulated with `2P` direct slots at the same depth. Work below counts the adversary's `Pq`
slots, not the simulation's slots.

The [security theorems](Statements/QuantumMultiUserRpmSecurity.lean) apply for `1 ≤ n ≤ 2^40`.
With a per-key cap `s`, the shared policy allows `s` signing requests in total, and the
per-user policy allows `n·s` in total. The [general bounds](Proof/Quantum/Results/MultiQrpm.lean)
also accept any total cap `B` and charge at most `min(B, n·s)` requests. At depth `q ≤ 2^40`,
success is at most `1/2` under these sufficient work limits:

| Profile | Requests per key | Policy | Direct work | Coherent work |
|---|---:|---|---:|---:|
| Standard | 130,687 | Shared | `2^108` | `2^107` |
| Standard | 130,687 | Per user | `2^92` | `2^91` |
| Automated | 33,981,680 | Shared | `2^108` | `2^107` |
| Automated | 33,981,680 | Per user | `2^95` | `2^94` |

For `n = 2^40`, the table gives the largest **direct width** `w` certified at each depth `Q`.
The coherent width is `⌊w/2⌋`. For any `q ≤ Q` the same half-success guarantee holds if `Pq`
is at most `wQ` (direct) or `⌊w/2⌋Q` (coherent). Zero certifies only zero work at that depth.
These are boundaries of the bound, not attack costs. The [certificate data](Proof/Qrpm/Multi/Tables/Data.lean)
also cover `2^10`, `2^20` and `2^30` users.

| Q | Standard shared | Standard per user | Automated shared | Automated per user |
|---:|---:|---:|---:|---:|
| `2^20` | 16,995,914,439,976,348,011,701,849,748,202 | 4,931,886,939,574,134,083,585,800,438 | 391,988,204,825,295,400,580,436,312,648,450 | 56,325,620,940,558,503,946,816,021,000 |
| `2^30` | 395,410,133,133,274,032,403,378,730 | 4,833,865,320,546,244,230,264 | 376,641,369,129,989,869,341,435,965 | 53,721,115,263,443,034,351,220 |
| `2^40` | 490,394,930,435,603,345,433 | 4,613,904,025,236,446 | 359,277,500,016,057,781,928 | 51,232,591,449,651,063 |
| `2^50` | 471,807,448,721,852 | 4,400,280,185 | 342,636,237,013,223 | 48,859,210,907 |
| `2^60` | 450,074,581 | 4,196 | 326,763,453 | 46,595 |
| `2^64` | 1,758,115 | 16 | 1,276,419 | 182 |
| `2^72` | 26 | 0 | 19 | 0 |
