# leanSPHINCS against quantum attackers: an overview

This is the short version of `qrpm-design.md`, written to be read before it. It says what the proof
is meant to show, how it gets there, where the cost in the bound comes from, and how far the Lean
development is. Lean names appear only in §0 and in the map in §6. `PROOF-STRATEGY.md` is the
next level of detail: how the costly step works, with the development's vocabulary (coins,
fibres, labels, sources, heads, …) explained and a glossary. The dated history of what was
written, found and decided is in `qrpm-log.md`.

The route follows an earlier quantum proof written for an exploratory leanSPHINCS parameter set
(leanVM pull request 760, "PR 760" below). Its constants guided the expected values given here;
nothing of it is copied into this development.

**Status in one line** (as of 2026-12-13). Nothing is proved about forging yet: the Lean development
(about 87k lines on `experimental-qrom-security`) builds the machinery, and no theorem yet bounds a
forging probability for either pruning profile. The bound in §1 and the constants in §3 are what the
proof is designed to reach, not what it has established; whether the bound can be reached at the
intended size depends on §5, item 2.

## 0. Parameters and pruning profiles

The proof is written for one parameter set, but the scheme's parameters are moving, so this
overview names them by letters rather than by value.

The scheme comes in two **pruning profiles**, standard and automated (the specification's
`Profile`): they differ only in how much of the top tree the signer keeps (`b` below) and in the
signing limit, and the claim is made for each of them. The signer keeps the first `2^b` leaves of
the top tree; the `h_top - b` sibling nodes above that subtree are replaced by **surrogates**,
values derived from the secret seed and published in every signature, which no tree hashes to.
Lean's instances of the parameter class for the two profiles are named `standardUsersKey` and
`automatedUsersKey`; this overview does not call them keys.

| symbol | meaning | this branch and `main` | `sphincs-160` |
|---|---|---|---|
| `λ` | length of a hash value in bits (`8 ·` the specification's `N` bytes); the classical security level is about `λ - 1` bits | `144` (`N = 18`) | `160` (`N = 20`) |
| `h_top` | height of the top tree of the hypertree | `18` (hypertree 18 + 5 + 5) | `20` (20 + 5 + 5) |
| `b` | height of the part of the top tree the signer keeps, per pruning profile (standard, automated) | `10`, `18` | `10`, `20` |
| `v`, `T` | WOTS+C: number of chains, and the sum the digits must reach | `36`, `340` | `40`, `375` |
| `ρ` | the coverage rate of a pruning profile at its signing limit (§2) | certified: `0.62`, `1.33` | to be recomputed |

The intended level is moving from `λ = 144` to `λ = 160`. The quantum proof, the design note and
every number in it were written for `λ = 144`; adapting them is expected to be mostly a matter of
changing numbers and redoing the numerical certificates (§5, item 4). Where this overview gives a
number, it is the `λ = 144` value and says so.

## 1. What is claimed

**The model.** Keccak-256 and SHAKE256 are sponges over one permutation, Keccak-f[1600]. The model
replaces that permutation by a uniformly random permutation `π` of the 1600-bit state and keeps
everything else real: the padding, the absorption of blocks, the reading of the output. The attacker
may evaluate `π` and `π⁻¹` on quantum superpositions, and may run many evaluations side by side in
one time step. The signer, the key generator and the verifier evaluate the same `π`, classically.
Signing requests are classical, at most the signing limit of the pruning profile in use: the signer
is a real device that signs one message at a time, so the attacker cannot ask for a signature on a
superposition of messages (a different and stronger model, not considered here).

**The attacker's resources.** `queries`, the number of evaluations of `π` or `π⁻¹`; `depth`, the
number of sequential time steps they are arranged in. The honest parties' evaluations are not
counted against the attacker.

**Why the permutation, and how this relates to the classical proof.** Keccak-256 and SHAKE256 are
built from a public permutation that anyone, a quantum computer included, can evaluate forwards
and backwards. Modelling the hash functions themselves as random functions (the quantum
random-oracle model) would hide that structure; modelling the permutation keeps it, and is the
model the classical proof in this repository already uses. The random-oracle version would be a
cheaper proof with a smaller constant, and is left as a possible follow-up. The quantum game
contains the classical one as the special case of an attacker that only makes classical queries
(this is proved), so a quantum bound also bounds classical attackers. That bound is much weaker
than the classical proof's own: for a classical attacker it gives roughly `queries² / 2^λ`, where
the classical proof gives about `queries / 2^λ`. So the two proofs are kept side by side. The
quantum proof reuses the classical proof's case analysis of a forgery (§2).

**The claim**, for each of the two pruning profiles (standard and automated; §0): the probability
of a forgery, a message and signature that verify and that the signer never returned, is at most

```
( ( C_grover · √(queries · depth) + C_encoding · √queries + C_floor ) / 2^(λ/2)
  + capacity term )²
```

with explicit constants. Read it as: the square root of the forging probability grows like the
attacker's work times `2^(-λ/2)`, which is how Grover search behaves against a `λ`-bit hash value.
The four terms:

* `C_grover · √(queries · depth)`, the main term: the attacker searching for a hash input that hits
  one of the values it was never shown (the events of §2). The `√(queries · depth)` form says that
  parallel machines help only as the square root of their number, as for Grover.
* `C_encoding · √queries`: the attacker searching for a message whose WOTS+C encoding collides with
  one the signer revealed. The constant is carried over from PR 760; why this term scales as
  `√queries` and not `√(queries · depth)` is not yet worked out in the design note, and it is to be
  checked when the event bounds are written.
* `C_floor`: a constant, independent of the attacker. It is what the signer's own searches (the
  randomizer walk and the WOTS+C counter, §2) cost the proof, because they read cells the attacker
  may also have touched. If it is large, the bound has a floor that holds even for an attacker that
  makes a single query (§5, item 3).
* the capacity term: collisions inside the sponge's 512-bit inner state, which does not change with
  `λ`. It is negligible next to the main term at any realistic budget (at `λ = 144` it is
  `C_capacity · queries^(7/4) / 2^163`).

**How good that is.** The best known attack is Grover search for a second preimage of one revealed
hash value, with success probability about `queries · depth / 2^λ`. With the expected
`C_grover ≈ 50`, the bound allows about `50² ≈ 2^11` times that attack's success probability,
whatever `λ` is. Measured in queries (with `depth = queries`, so that the success probability grows
as `queries²`), the guaranteed security is about `log2(50) ≈ 5.6` bits below what the best known
attack achieves. Most of that gap is a cost of the proof (step G3 → G4 below), not a known attack.

## 2. The idea of the proof

A forgery must make some hash call land on a value whose preimage the attacker was never given: a
chain value it has seen but not the one below it, a tree node whose children it was never shown, the
public root. In an idealized world the values it lacks are uniformly random `λ`-bit strings, and a
quantum attacker finds one only at the Grover rate. The proof's job is to get from the real game to
that idealized world while keeping track of what the passage costs.

It does so through a chain of games. Each game behaves exactly like the previous one, or differs
from it by an amount that is bounded and becomes a term of the final bound.

```
G0  the real game: attacker, signer, verifier, all over a random permutation
 |  (exact)        honest table: for any one π the honest side is deterministic
G1  every honest hash value computed once, up front; signing reads them
 |  (exact)        decomposition: π rewritten with three random tables
G2  every round of an honest hash call reads three cells of those tables
 |  (exact)        hardwiring: every cell an honest round reads is hardwired;
 |                 the signer's searches become reads, charged later as C_floor
G3  attacker against compressed oracles for the tables, honest cells hardwired
 |  (COSTS)        hiding: no cell hardwired up front; a cell is programmed
 |                 only when a signature makes its input public
G4  values not yet public are fresh random values the attacker has to hit
 |  (COSTS)        classify the win and count the events
    forging ⇒ one of four events, each hit only at the Grover rate
```

**G0 → G1, the honest table.** For any one choice of `π` and of the secret seed, key generation,
signing and verification are deterministic. So all honest hash values can be computed once, up
front, into a table. Signing reads from it, except for its two searches, which keep evaluating
until they succeed: the randomizer walk (retry until the message lands in the part of the top tree
the signer keeps, expected `2^(h_top - b)` attempts) and the WOTS+C counter (retry until the `v`
digits sum to `T`). A repeated message gets the same signature, so it discloses nothing new.

**G1 → G2, the decomposition, and what a cell is.** The sponge state is a pair `(x, z)`: the rate
`x` (1088 bits, the part that absorbs input and yields output) and the capacity `z` (512 bits, never
exposed). Alagic, Carolan, Majenz and Tokat (2025) show that a uniformly random permutation of the
state has the same distribution as

```
(x, z) ↦ ω_h ∘ σ_k' ∘ π' ∘ σ_k (x, z),      σ_k (x, z) = (x, z + k(x)),   ω_h (x, z) = (x + h(z), z),
```

where `π'` is again a uniform permutation and `k`, `k'` (from rates to capacities) and `h` (from
capacities to rates) are three independent, uniformly random **tables**. A **cell** is one entry of
one of these tables: a table together with an index, the index being a rate for `k` and `k'` and a
capacity for `h`. Evaluating the permutation once on `(x, z)` reads exactly three cells: `k` at the
rate `x` that enters, `k'` at the rate `x'` that `π'` returns, and `h` at the capacity reached after
adding `k'(x')`. So every round of a hash call, one block absorbed or one block squeezed, reads three
cells, and which cells is determined by the state entering the round. The values that matter in the
proof sit in these cells: the `h` cell of a hash call's last round is added to its output rate, so
if that cell is uniformly random, so is the hash value. "The cells of this hash call" is a
well-defined set of places that the attacker's quantum queries do or do not touch. This step is
independent of the scheme, and it is exact: nothing is lost.

**G2 → G3, hardwiring.** The attacker's evaluations of the permutation become evaluations of the
three tables and of `π'`, and each table is run as Zhandry's compressed oracle, which records the
cells the attacker has touched. Every cell that some honest round reads is **hardwired**: its value
is set, before the attacker starts, to the value it takes in the honest table, so the honest table
and the attacker's view are consistent. The attacker's queries go to the compressed oracles on all
other cells. The signer's searches become classical reads of cells. These reads are what `C_floor`
pays for: a read can disturb a cell the attacker has touched, and the bound on the total weight of
these reads (the read-mass bound) is not yet written (§6).

**G3 → G4, hiding what is not yet public: the step that costs.** In G3 every cell an honest round
reads is hardwired, including the cells of values the attacker has not seen: the secrets derived
from the seed, but also chain values below the revealed positions and tree and FORS nodes no
signature has opened. G4 hardwires nothing up front. It **programs** a cell, setting it to its
honest value, only at the moment a signature makes the cell's input computable from public data,
that is, when the attacker could evaluate that hash call itself. A cell that is never programmed
stays an ordinary random cell of the compressed oracle; the challenger takes its own value for it
from separate randomness (§4). Both kinds of hidden value matter: a forger who learned a secret
could sign by itself, and a forger who found a value not yet revealed could complete a signature the
signer never made. In G4 both are random values the attacker has not seen: they are the targets a
forger must hit (the events below). The two games differ only where the attacker's quantum state
touches a cell that G3 hardwires and G4 has not programmed, and where a program call sets a cell the
attacker had already touched. A standard hybrid argument bounds the difference by the square root of
the attacker's mass on those cells. This is the `39` in `C_grover ≈ 50`, the largest single loss in
the bound. Cells whose input contains the 256-bit secret seed are never programmed: hitting them
means guessing the seed, `2^-256` per query.

**G4: classifying a win.** In G4 an accepted forgery must cause one of four events, each with a
small probability per query and per cell:

| event | what the forger did | probability per query and cell |
|---|---|---|
| hidden target hit | hashed onto a target value at its address: a value not yet revealed (a chain value below the revealed position, an unrevealed tree or FORS node, the FORS key), or a public value whose preimage it lacks (the root, a surrogate) | `2^-λ` |
| coverage hit | a new message's digest landed on a FORS instance whose selected leaves earlier signatures already opened | `ρ · 2^-λ`, with the pruning profile's coverage rate `ρ` (§0) certified in Lean |
| revealed codeword hit | a different message's WOTS+C encoding collides with a revealed one at the same address | `2^-λ` |
| capacity events | inner collisions of the sponge, through its 512-bit capacity | far below `2^-λ` per query |

Deciding which event happened is a deterministic statement about hash values, and the classical
proof in this repository already makes it. The plan is to reuse its classification, not redo it
(currently blocked, §5 item 1). A general quantum lemma, already proved, then says each event
accumulates at most at the Grover rate. Its parallel form gives the `√(queries · depth)`.

**Assembly.** The square roots of the terms add up (hiding cost, events, the honest searches' reads,
capacity). The sum is squared and the numbers for each pruning profile are plugged in.

## 3. Where the constants come from

The constants are the proof's losses: how many times each kind of event or hybrid step is charged.
So most of them do not depend on `λ`; the ones that do are marked. The expected values are those
of the `λ = 144` parameters.

| term | made of | depends on | expected at `λ = 144` |
|---|---|---|---|
| `C_grover` | hidden targets (`4.9`) + hiding hybrid (`39`) + coverage (`√(24 ρ)`: `3.9` standard, `5.7` automated) | `ρ`, through coverage | `≈ 48`, `≈ 50` |
| `C_encoding` | the WOTS+C counter search | `v`, `T` | `≈ 640`, to be redone for 4-bit digits |
| `C_floor` | what the signer's own searches cost the proof, independent of the attacker | `h_top - b`, the search limit `2^32` | charged by the expected number of attempts: small. Charged by the worst case of `2^32` attempts per search: a floor that holds even for a one-query attacker (PR 760 had `2^-56`). Open: §5 item 3. |
| `C_capacity` | the sponge's capacity events | the 512-bit capacity only | `231` |

## 4. The hard part: why G3 → G4 takes most of the lines

To bound the attacker's mass on hidden cells, one has to show that a hidden value still looks
uniformly random given everything the attacker has seen: the public key, the signatures, and the
cells programmed so far. The honest table makes this awkward, because its values are computed from
one another: a tree node is a hash of its children, a chain value a hash of the previous one.

The development's answer is to **re-express the honest table as independent coins**. A coin is a
fresh random value for one cell an honest round reads; each round has three, one per table (§2),
indexed by the call's address in the hypertree, the round number and, for a WOTS+C encoding call,
its counter (`0` for every other call). The honest values are then read directly off the coins, and
a value not yet public is simply a coin the attacker has not seen. This is exact as long as the
honest computation never runs into itself, above all as long as two different honest rounds never
read the same cell. Coins for which that holds are called *clean*. The hiding argument needs a few
further side conditions of the same kind, all saying that the honest computation does not
accidentally run into itself or into public data. Each failure is a bad event, and its fraction of
all coins is counted and added to the bound.

Most of the coin, label, exchange, source and fraction modules are this argument. The side
conditions are delicate: the first definition of "clean" could never hold, because the honest signer
repeats some queries (fixed; design note §7, item 8).

## 5. Open decisions and risks

`OPEN-DECISIONS.md` explains the open decisions in more detail.

1. **How to state the idealized win** (design note §7.7 (e)). In G4 the hidden honest values are
   coins the attacker's database does not determine, so the classical classification cannot be
   applied to the database alone. **Decided (2026-12-14):** apply it to the database combined with
   the coins, and split off the event that the verifier's trace touches an undisclosed value, that
   is, that verifying the forgery evaluates a hash whose input contains a value the attacker was
   never shown; the event bound is applied at the coin value of a hidden target. It needs one new
   general lemma (lazy sampling for the game's final outcome), and the split-off event adds a term
   of the order of the floor of item 2. How the verifier's own reads enter the final view is settled
   too: it is wording, not a choice, and `f` is taken after them. The split-off event is stated and
   bounded at `2^-117` per coin assignment (`Quantum/HiddenTrace.lean`); the classification of a
   win without it is next.
2. **The bound on honest rounds and the floor it causes** (§7.7 (c); worked out in
   `OPEN-DECISIONS.md` §1). Every bad fraction is counted against a bound `R` on the number of
   honest hash rounds, so it is about `R · 2^-λ`. It appears additively, as a floor on the forging
   probability that holds for every attacker. Until 2026-12-14 it also appeared once for every
   oracle call of the game, inside the hybrid's square root, where it contributed about `calls ·
   2^-27` in amplitude at `λ = 144`. That charge was an artifact and is removed: the hybrid now sums
   the head weights only over coins satisfying the non-head condition, and its per-call term is the
   expected Grover-type `≈ 6.3 · calls · 2^(-λ/2)` (`calls` being the total number of oracle calls,
   which grows like `queries`). What remains is the floor. Lean's `R` at the two pruning profiles is
   `2^54.4` and `2^62.4` (`Quantum/ProfileRounds.lean`; it charges the counter search's limit of
   `2^32` attempts and the top tree's path at every landed index), a floor of about `2^-86` and
   `2^-78` with every bad fraction counted, the "not clean" one included. **Decided (2026-12-14):** the floor is a modelling issue, not a security one, and is
   absorbed by stating the headline bound for budgets with `queries · depth ≥ W_min`, about `2^47`
   (standard) and `2^55` (automated) with the estimated `C_grover` (`BoundShape.W_min`,
   `Quantum/Statement.lean`). That excludes no attacker, since the budgets are upper bounds and a
   smaller attacker fits rounded-up ones; like the cap on non-target queries in `main`'s statement,
   it does not enter the bits of security. It is in the statement, with the proof that it excludes
   no attacker; what is left is to fix `W_min` from the proved constants, and to recompute the
   numbers (`quantum-security/analysis/rounds.py`) when the parameters change. A tighter statement
   (smaller `W_min`) would need a sharper count of `R` (cap the counter search at `2^18`, count the
   top tree once: a floor of about `2^-103` and `2^-95`); that is deferred.
3. **Worst-case versus expected search cost** (`C_floor`). This decides whether the bound has a floor
   for attackers that make few queries. (A floor from `C_floor` could be absorbed by the same lower bound as
   in item 2, at a larger `W_min`.)
4. **Moving to `λ = 160`.** The Lean development is not written for a general `λ`: the parameter
   class fixes the hash length at 18 bytes, and about 40 of the quantum modules use the `λ = 144`
   numbers (`2^-144`, the bound `2^88` on honest rounds, the coverage certificates, the bad
   fractions "at Keccak's sizes"). The proofs' structure should carry over; the numeric lemmas and
   the two coverage certificates (with new rates `ρ` for the new signing limits) have to be redone,
   and the design note's numbers with them.
5. **The branch is behind `main`** (by 35 commits as of the date above), and `λ = 160` lives on
   `sphincs-160`, not yet on `main`. Merging is separate work. `main`'s statements changed in the
   meantime (several users, budgets inside the event, seed recovery); `MAIN-COMPARISON.md`
   compares them with the quantum statement and lists options for unifying the two.

## 6. Map: proof steps to Lean modules

All modules are in `formal/Quantum/`. Slice names are the design note's (§5).

| step | slice | modules (main ones) | status |
|---|---|---|---|
| statement, game, budgets | M1 | `Statement`, `Game`, `ParallelGame` | done; proves no bound |
| decomposition | T1 | `Decomposition` | done |
| compressed oracle, databases | T2 | `SpongeOracle`, `SpongeDatabase`, `SpongeCombinatorics`, `PermutationGoodness` | done |
| hardwired runtime, one-call event bound | T3 | `SpongeCompressed`, `SpongeEvent`, `Hardwired*`, `CapacityEvents` | done; read-mass bound missing |
| parallel rounds | T4 | `Parallel*`, `Lockstep*` | done except the lockstep mass |
| Keccak view, slot parser | S1 | `KeccakSponge`, `KeccakSlots`, `KeccakBounds` | done |
| honest table | S2 | `HonestTable`, `HonestValues`, `HonestDisclosure` | done |
| hiding hybrid (G3 → G4) | S3 | `HiddenHybrid`, `GameHybrid`, `Coin*`, `IdealCoins`, `SqueezeHybrid`, `AdmissibleHybrid`, `HybridAverage`, `*Fraction` | bad set counted completely; the ideal laws (G4) remain, see S4 |
| classifying a win | S4 | `OneOracle`, `UnionView`, `TraceEvents`, `VerifierReads`, `FinalView`, `FinalAgreement`, `HiddenTrace`, `IdealSplit`, `TraceCoverage`, `ReadAgreement`, `IdealValues`, `TraceAnswers`, `WinView`, `CoinRoot`, `WinClassification`, `WinOutcome`, `CoinTargets`, `AnswerLabels`, `WinHits`, `WinCases`, `CoinLabels`, `PoolTargets`, `LogHits`, `TailTargets`, `IntermediateHits`, `IntermediateFraction`, `OffPathTails`, `OffPathBound`, `OffPathMass`, `LogHitSplit`, `ReadErrorGame` | begun; §5 item 1 decided, final view lemma and lazy sampling of the game's final states proved (`FinalView`, `FinalAgreement`), the event `H` stated and bounded at `2^-117` (`HiddenTrace`), the ideal law split at `H` (`IdealSplit`), outside `H` the trace's honest inputs programmed (`TraceCoverage`), the verifier's read log agreeing with the hardwired cells (`ReadAgreement`), the hardwired values the coin records' (`IdealValues`), the union view answering the trace's pool inputs with the coin hash (`TraceAnswers`), the classification of `win ∧ ¬H` applied at the coin view (`WinView`, `CoinRoot`, `WinClassification`), `winFreeMass` bounded by the law of the classified outcomes (`WinOutcome`), honest values at the coins (`CoinTargets`), the cases split into target hits, the canonical opening and paired WOTS+C cases (`AnswerLabels`, `WinHits`, `WinCases`), the targets at the pool positions fixed by the coins (`CoinLabels`, `PoolTargets`), the hit read off the read log (`LogHits`), the per-tail target with whole ideal tails exempt and a hit along the ideal path as its event (`TailTargets`), the intermediate collisions the program cost needs counted at `R · 2^-144` and peeled off the ideal laws (`IntermediateHits`, `IntermediateFraction`); a hit on a whole honest tail off the ideal path split off as `OffPath` (`OffPathTails`) and bounded at `2^-719` by lazy sampling (`OffPathBound`, `OffPathMass`), the mass of a win outside `H` split into a bad read log, `OffPath` and the other cases (`LogHitSplit`), a bad read log bounded by the event weight of `TargetBad` of the final hardwired union plus the read error `3 · verifyRoundBound · 2^-511` (`ReadErrorGame`); next the event bound of `TargetBad` (S5, `OPEN-DECISIONS.md` §2) |
| event probabilities, coverage | S5 | `CoverageCertificate`, `CoverageCount`, `WalkLanding`, `Digest*`, `UnionTargetEvent`, `ReadCommutator`, `ProgramFlip`, `LeavingWeights`, `PairedGameAgreement`, `PathFlip`, `HeadCharge`, `TargetBadGame`, `HeadWeight`, `HeadSourceLabel`, `CallsWithinAt`, `HeadInvariant`, `HeadSourceBound`, `FlipCount`, `FlipSources`, `FlipRateKey`, `FlipGrade`, `FlipKappa`, `FlipAssembly`, `FlipGoodFraction`, `FlipNumbers`, `IdealAssembly` | coverage certified; `TargetBad` of the hardwired union capped at the classical calls as an event of the hardwired register (`UnionTargetEvent`), the reads charged like queries at `√(8 ε)` each (`ReadCommutator`), the mass of a bad read log bounded by its graded event bound with the flip costs of the program calls plus the read error (`TargetBadGame`), a program call's cost the weight of its flip set, a fresh cell of the union view (`ProgramFlip`), the game lazily sampled at the head program ports for label-keyed weights (`LeavingWeights`, `PairedGameAgreement`), the flips of a signing path charged at its head call (`PathFlip`, `HeadCharge`), the concrete head charge (`HeadWeight`) at undisclosed states (`HeadSourceLabel`, `CallsWithinAt`, `HeadInvariant`) averaged over capacity sources (`HeadSourceBound`), the count `κ` of a flip per cell kind (`FlipCount`, `FlipSources`, `FlipRateKey`, `FlipKappa`) at databases of grade at most the calls (`FlipGrade`), and the mass of a bad read log summed over the coins bounded by its masses outside the good coins plus the read and sponge terms with `√(3 · maxRounds · n · flipRate)` for the program flips (`FlipAssembly`, `sum_logBadMass_le`), its bad coins peeled off the ideal laws at the cells rate (`FlipGoodFraction`), at Keccak sizes `(queryCalls / 2^70 + 2^(2k) / 2^207)² + 2^-495` per coin assignment (`FlipNumbers`), and the average hybrid bounded up to the average mass of the other cases of a win (`IdealAssembly`, `rpow_inv_two_avg_gameLaw_le_otherCase`); the other cases (canonical opening, paired WOTS+C) open |
| assembly and the sequential headline theorem (the first milestone) | S6 | `HardwiredGame`, `FixedKeys*` (game-level start) | not started beyond the game |
| the depth-aware headline theorem, on top of S6 | S7 | none yet | not started |
