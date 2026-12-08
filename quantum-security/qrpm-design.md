# leanSphincs against quantum adversaries in the random-permutation model: design

**Scope.** A Lean 4 proof, in this repository's `formal/`, that leanSphincs as specified (`Params.hyper18`, the two keys of `Statements/Security.lean`) is strongly unforgeable against a quantum adversary that evaluates Keccak-f[1600] and its inverse on superpositions of inputs, possibly many evaluations at once, with the bound stated in the number of those evaluations, in their sequential depth, and in the number of signatures the adversary obtains. The proof is written from scratch on the quantum oracle programs of VCVio at the revision `formal/` pins. leanVM PR 760's quantum proofs, written for an earlier, exploratory parameter set of leanSphincs, are the route map; nothing is copied from them. This is a design note: no Lean is written yet. [INFERENCE] marks a claim that has not been checked against the code.

**Naming.** The note names the bound's constants `C_grover`, `C_encoding`, `C_floor`, `C_capacity` and the adversary's resources `queries`, `attacker_depth`, `attacker_parallelism`, `num_signatures`, so that they cannot be confused with the scheme's own parameters (the hypertree's layers, the FORS shape `k` trees of height `a`, the sponge's capacity `c`, the randomizer walk's step `s`), which keep leanSphincs's letters. The intended Lean names are the same. Variables are named in words (`walk_step`, `kept_height`, `LazyTable`, `coverage_rate`), not by single letters, except for the permutation `π` and inside a formula where a letter is bound locally; where the specification's own symbol is shorter (`R_0`, `s`, `b`, `S`, `P`), the note says once which word names it.

## 0. Target

**The model, in one paragraph.** The quantum random-permutation model (QRPM) idealizes the permutation Keccak-f[1600] as a uniformly random permutation `π` of its 1600-bit state. The adversary may evaluate `π` and `π⁻¹` on superpositions of states, which is what a quantum computer running Keccak on a superposition does; everything else about Keccak-256 and SHAKE256, namely the padding, the absorption of input blocks and the reading of the output, is the real sponge construction evaluated over `π`. The honest parties (key generation, the signer, the verifier) evaluate the same `π` on classical inputs. The adversary's cost is the number of its evaluations of `π` or `π⁻¹`, called `queries`, and how they are arranged in time: `attacker_depth` sequential rounds, each round any number of evaluations on disjoint registers at once, at most `attacker_parallelism` per round. Signing requests are classical and at most `num_signatures ≤ signatureLimit` of them are answered.

**Statement.** `QuantumStronglyUnforgeableRpm P shape`, for `P` each of `hardwareWalletKey` and `botsKey`: every quantum adversary within the budgets `(queries, attacker_depth, num_signatures)` wins the SUF-CMA game (it outputs a message and a signature that verify and that the signer never returned) with probability at most

```
Pr[forge] ≤ ( ( C_grover · √(queries · effective_depth)
              + C_encoding · √queries
              + C_floor ) / 2^72
            + C_capacity · queries^(7/4) / 2^163 )²,

effective_depth = min(attacker_depth, queries)
```

for explicit constants `shape = (C_grover, C_encoding, C_floor, C_capacity)`. The exponent `72` is half the hash length `144`: in amplitude (the square root of the probability) each term is a count of adversary operations times `2^-72`, which is the Grover scaling for a 144-bit target. Since `queries ≤ attacker_parallelism · attacker_depth`, the leading term in processors and depth reads `C_grover · attacker_depth · √attacker_parallelism`: running `attacker_parallelism` machines in parallel gains only the square root of their number, as it does for Grover search. The sequential statement is the case `attacker_depth = queries`. The honest parties' evaluations of `π` are not counted in `queries`; their cost enters the bound only through `C_floor`.

**Expected constants.** From the anatomy of PR 760's proof evaluated at the hash length 144, the one-call digest and the coverage rates certified in the local analysis (the computation will be checked into `quantum-security/analysis/`): `C_grover ≈ 50` for the bots' key, made of `4.9` for the hidden 144-bit targets, `39` for the hiding hybrid (§3.4) and `√(24 · 1.38) = 5.8` for FORS coverage; `46` for the hardware wallet. `C_encoding ≈ 640`, to be redone for the 4-bit code (§4). `C_floor`, the honest parties' reads, far below PR 760's `57 · 2^30` (§3.6). `C_capacity = 231`, the sponge's capacity term, unchanged. The best known attack is Grover search for a second preimage of one revealed 144-bit value, which succeeds with probability about `queries · effective_depth / 2^144`; the bound above would then be `2 · log2(50) ≈ 11` bits above it in forging probability, or `5.4` bits in `queries`, the hiding hybrid being the dominant loss.

**Not in scope**, each a possible follow-up (§7): the same theorem in the quantum random-oracle model, security with many keys, and the translation to quantum gate counts.

## 1. Where it lives and on what

* **Lean.** `formal/leanSphincs/Quantum/`, a module tree of its own inside the `leanSphincs` library, with the root `leanSphincs/Quantum.lean`, pinned to Lean's three axioms in `AxiomsCheck.lean` and its headline statements fixed in `StatementsCheck.lean`, so that `python3 scripts/check.py` covers it. The conventions are those of the rest of `formal/`: the module system, `warningAsError`, no `sorry`, no `native_decide`, no raising of `maxHeartbeats` to make a slow proof pass.
* **Notes and scripts.** `quantum-security/` at the repository root: this note, and later the closed-form computations and the generator of the coverage certificates.
* **Dependencies.** `formal/` already pins VCVio `f1e63c7` (2026-11-18). Its `VCVio.Quantum` (about 34k lines) provides quantum oracle programs (`QuantumComp`, `QuantumComp₂`: programs that interleave local quantum operations with calls to oracles), their runtimes (what an oracle call does to the state), the compressed oracle (a representation of a random function or permutation as a quantum register holding a lazily sampled table, so that "which inputs the adversary has queried" is a measurable property), classical read ports (a classical party reading one cell of that table), hybrids (bounds on how much the adversary's final state changes when the oracle is altered) and query bounds. PR 760 built on the pin `5f9baf1` (2026-11-09); 52 files of `VCVio/Quantum` changed between the two pins, so even the scheme-independent parts of PR 760's chain are a port against a moved API, not a copy. No new dependency is needed.
* **The state type.** The model's permutation acts on `KeccakState` (`Vector UInt64 25`, `Model/Keccak.lean`). The quantum oracle needs the state to be a finite additive group, since a query is `|x, y⟩ ↦ |x, y ⊕ π(x)⟩`: an equivalence `KeccakState ≃ BitVec 1600 ≃ RateBits × CapacityBits`, with `RateBits` the 1088 rate bits (the part of the state an input block is XORed into and the output is read from) and `CapacityBits` the 512 capacity bits (the part the input never touches), with XOR as the group operation (`SpongeState`, `keccakStateEquiv` in `formal/leanSphincs/Quantum/SpongeState.lean`). The sponge's absorb and squeeze then are XOR on `RateBits` and a projection to `RateBits`; `keccak256With` and `shake256With` are already generic in the monad that evaluates the permutation, so the same definitions run in the quantum model.

## 2. The model and the statement (slice M1)

**Oracle specification.** `qrpmSpec`: two ports, `forward` and `inverse`, acting as `|x, y⟩ ↦ |x, y ⊕ π(x)⟩` and `|x, y⟩ ↦ |x, y ⊕ π⁻¹(x)⟩` on `RateBits × CapacityBits`, with `π` sampled uniformly among all permutations (`permutationRuntime`). The classical model's `PermutationQuery` (`Model/RandomPermutation.lean`) is the restriction of this oracle to basis states. `Model/GameRpm.lean` samples `π` lazily, edge by edge; the quantum model samples it whole. The two agree on classical programs (PR 760 proved the analogous `qrpmEvalDistMap_toQuantumAt_qrpmImpl`). That agreement is the bridge by which the quantum theorem implies the classical statement's form for classical adversaries, a sanity check worth keeping in the development.

**Parallel rounds.** A round port `permPar width direction` applies `width` oracle unitaries on `width` disjoint query registers at once. Its semantics is defined as the product of the `width` single calls in order, which is the standard parallel-query model (Zalka 1999; Chung, Fehr, Huang, Liao 2021) and introduces no new oracle semantics: for a fixed permutation the single calls act on disjoint registers and commute. The sequential proof then applies to the adversary with its rounds serialized, and only the counting of rounds is new (§3.7). The budgets are worst-case over all computation paths: `CallsAtMost` (the widths of all rounds add up to at most `queries`), `DepthAtMost` (at most `attacker_depth` rounds), `WidthAtMost` (every round has width at most `attacker_parallelism`), `SigningRequestsAtMost` (at most `num_signatures` requests).

**Game.** The challenger is classical. It samples the seed (`sampleSeed`), runs `generateKeys`, answers signing requests with `sign` (deterministic given the seed and `π`: the randomizer walk's and the WOTS+C counter's searches run inside it), and verifies the forgery with `verify`, all as basis-state calls of the same `π`; these are the algorithms of `Scheme/OverPermutation.lean`'s `rpmScheme`, unchanged. The signing port is classical: a quantum adversary that wants a signature measures its request. The winning condition is `Scheme.winningCondition` of `rpmScheme`: strong unforgeability on the logged transcript, with `num_signatures ≤ signatureLimit` a condition of the game as in `StronglyUnforgeableRpm`. `winProb` is the probability that the final bit is `true`; `QuantumStronglyUnforgeableRpm P shape` is the bound of §0.

**Two sponges, one permutation.** Keccak-256 and SHAKE256 are both `absorbWith` over `π`, with different first padding bytes (`0x01` and `0x1F`) and output lengths (32 and 126 bytes). In this model they are two classical programs over the one oracle, and the proof never treats them as two oracles. (The classical proof's two-hash form, `Model/TwoHashes.lean`, is a device of its random-oracle steps and is not used here.)

## 3. The proof route

The route is PR 760's direct QRPM chain (its `xmss-qrpm-design.md` §2 and `sphincs-qrpm-design.md`), redone for leanSphincs as specified in this repository; PR 760 proved it for an earlier, exploratory parameter set. Each step below says what it does and where leanSphincs needs it done differently. The chain is a sequence of games `G0` (the statement) to `G4`, each either equal in distribution to the previous one or at a bounded distance from it, ending in a game where a win is a measurable event of the oracle's table whose probability can be counted.

### 3.1 G1: the honest table

For a fixed permutation the challenger is deterministic. So key generation can compute, once, the whole *honest table*: the public parameter `P` and the secret `SK.prf` from the key-derivation cell; every WOTS+C chain start and every FORS secret (SHAKE256 cells, seven values each); every chain value, every one-time public key, every tree node of the kept part of the hypertree, every FORS leaf, node and key of the kept instances; the surrogate nodes of the pruned top tree; and, per message, the randomizer walk's start `R_0` and step `walk_step` (the specification's `R_0` and `s`: the first 18 bytes of `PRF_msg`'s output, and its other 14 bytes with the lowest bit set). Signing then reads from the table, except for the two searches, which stay in the game as reads of further cells: the randomizer walk evaluates the digest at `R_i = R_0 + i · walk_step` for `i = 0, 1, …` until the index lands in the kept subtree (expected `2^(22 - kept_height)` attempts, where `kept_height` is the height of the key's kept subtree of the top layer, the specification's `b` and Lean's `Params.subtreeHeight`: `2^13` attempts for the hardware wallet with `kept_height = 9`, one for the bots with `kept_height = 22`), and the WOTS+C encoding is evaluated at successive counters until the 36 digits sum to 340 (expected about 70 attempts per layer [INFERENCE: `1 / Pr[sum = 340]` for 36 uniform 4-bit digits]). A repeated message repeats its signature, since the walk and the counters are functions of the table; this is G1's cache, and it is why a request on a message already signed discloses nothing new.

### 3.2 G2: the sponge decomposition

A uniform permutation of `RateBits × CapacityBits` can be written as `ω_h ∘ σ_k' ∘ π' ∘ σ_k` with `h`, `k`, `k'` uniformly random tables and `π'` again uniform (Alagic, Carolan, Majenz, Tokat, ePrint 2025/731 §5; PR 760's `Decomposition.lean`). The point of the decomposition is that an honest hash evaluation, block by block, becomes a sequence of classical reads of cells of `k`, `k'` and `h`, one cell per absorbed block and one for the output, so that "the cell of this hash call" is a well-defined position that the adversary's superposition queries may or may not touch. The adversary's calls become calls of the decomposed oracle. This step is independent of the scheme and is the first piece of the toolkit (§5, slice T1).

### 3.3 G3: the hardwired runtime

The honest table's cells and values form a classical table `LazyTable`, sampled lazily. Conditioned on `LazyTable`, the oracle is uniform on the cells outside `LazyTable`'s domain and fixed (*hardwired*) on its domain; the adversary runs against the compressed oracle on the non-hardwired cells, where the database register records which cells it has queried. The searches of §3.1 are *classical read ports*: a projective measurement of one cell in the decompressed basis, whose outcome is returned to the challenger and whose cell stays in the database. What is read is where leanSphincs's searches differ from the earlier parameter set's. The walk reads digest cells whose inputs `R_i ‖ P ‖ root ‖ M'` do not contain the seed, so the adversary could in principle query them; but `R_i = R - (i_land - i) · walk_step` for the published `R`, the landing attempt `i_land` (the signature's `R` is `R_{i_land}`) and the secret step `walk_step` (14 bytes of `PRF_msg`'s output), so the cells of the non-landing attempts are reachable only by guessing `walk_step`. They are charged like PR 760's counter trials (the read mass bound of its `HwRead` port), at a far smaller count (§3.6).

### 3.4 G4: hiding the secrets

In the final game only the *public* cells are hardwired, and adaptively: when a signature discloses a value, the challenger issues a *program call* for every table cell whose input has become computable from public data, which fixes that cell to its table value (the chain values up to the revealed position, the hashes of the opened FORS secrets and the nodes on their paths, the tree nodes on the hypertree paths, the WOTS+C encoding at the published counter). Every other cell of the honest table stays an ordinary random cell that the challenger reads as coins. Two kinds of cells are never public, because their input contains the 256-bit secret seed `S`: the key-derivation cell, every SHAKE secret cell, and every surrogate `Th(P, ADRS_11, S)`. The adversary can hit such a cell only by guessing `S`, with probability `2^-256` per call, negligible against `2^-144`. This settles two questions leanSphincs raises:

* a SHAKE cell carries seven secrets; disclosing one FORS secret discloses 18 of its 126 output bytes. Since the cell is never programmed, this partial disclosure costs nothing: the disclosed secret is a coin, and the cell it was read from stays hidden;
* a surrogate is a public value with a hidden preimage. A forgery whose top-tree path crosses a surrogate must present two children hashing to it, which is a hit on a 144-bit target at a tree-node cell, the same event class as every other node.

G3 and G4 differ in two places: adversary calls that touch a hidden table cell, and program calls whose cell the database had already recorded. VCVio's square-root hybrid bounds the distance between the two games' outcomes by the sum, over these places, of the square roots of the corresponding Kraus weights (the probability mass the adversary's state has on the affected cells). This sum is the ancestor of the `39 · √(queries · effective_depth)` part of `C_grover`. Whether `39` can be brought down is the one open question of consequence for the constants (§7).

### 3.5 Events and the classification of a win

In G4 a win puts the measured database, together with the hardwired table and the challenger's memory, into one of finitely many events, each with a per-cell probability that the adversary's queries can only accumulate at the Grover rate:

| event | what the forgery did | probability per (query, cell) |
|---|---|---|
| `HiddenTargetHit` | a hit on a hidden 144-bit target at its address: a chain value below the revealed position, a hidden tree or FORS node, a surrogate, the FORS key, the public root | `2^-144` |
| `CoverageHit` | the digest of a pair `(R, M)` that was never signed hits an instance already covered by the earlier signatures: it lands in the kept subtree on a FORS instance all 18 of whose selected leaves those signatures have opened | `coverage_rate · 2^-144`, with `coverage_rate` the certified rate (`1.3837` for the bots, `0.2116` for the hardware wallet) |
| `RevealedCodewordHit` | the WOTS+C encoding of a message other than the signed one, at the revealed counter, hits a collision with the revealed codeword at the same address (target-sum codewords dominate only themselves, so a different codeword cannot be signed with the revealed chain values) | `2^-144` |
| capacity events | the sponge's inner collisions and recorded jumps, which the decomposition's analysis bounds through the 512-bit capacity | at most `2^-200` per call, the `C_capacity` term |

The one-call digest removes PR 760's `Half` event: the index and the 18 leaf selectors come from one cell, so coverage is paid at `ρ · 2^-144` with no union over the index bits of a second call. (That union was the `2^16` inside PR 760's coverage coefficient `1522` for the earlier parameter set; its absence is why `C_grover` is expected at `50` rather than four digits.) The randomizer walk adds no event: the verifier does not check how `R` was produced, so a forger's `R` is free, as it is in the attacks.

The deterministic core of this step, "an accepted forgery that the signer did not return causes one of the events", is where the classical proof should be reused rather than redone: `Proof/Classification/` walks an accepted signature down the layers (at each layer a tree hit, or a WOTS+C exception, or the canonical message, down to the FORS key at the bottom), and `Proof/GraphView/` holds the canonical graph with the surrogates. PR 760 instantiated leanVM's classical classification at the union view of the database (the table one gets by combining the hardwired cells with the database's recorded cells); the same should work here [INFERENCE: the classification is stated over a hash-table abstraction that the union view can instantiate; this is to be checked first, since it decides the size of slice S4].

### 3.6 Costs and `C_floor`

`C_floor` collects what the honest parties' own reads of the oracle cost the proof: the mass of the two searches' trial reads over the whole run, the `num_signatures²` pairs of randomizers that might collide, and the error of reading a cell. PR 760 charged the earlier parameter set's worst case, `9 · 2^32` reads per signature (three counter searches of up to `2^32` attempts each), which made its floor `57 · 2^30` in amplitude units of `2^-64`, a forging probability of at least `2^-56` for every adversary, even one making a single query. leanSphincs's counters are 4 bytes too, so its worst case is the same, but its expected trial count is about `3 · 70` counter attempts plus `2^(22 - kept_height)` walk attempts per signature. The design question is whether the hybrid's read charge can be the expected mass rather than the worst case, as the classical proof's budget routes do [INFERENCE]. If so, `C_floor ≈ 9 · √(num_signatures · 2^13.3) ≈ 2^26` for the hardware wallet and `2^25` for the bots, a floor near `2^-92`, that is, no floor at any budget that matters. `Statements/Costs.lean` already states the worst-case costs and is the reference either way.

### 3.7 Parallel rounds

A round of `width` calls of the permutation is simulated as rounds of calls of the decomposed oracle in lockstep (PR 760's `Par.LockstepRounds`: two rounds of `h` and eight of `k`, `k'` per permutation round, because the hardwired cells also carry the digest), with the parallel transition lemma: one round of width `width` raises the square root of an event's weight by at most `√(6 · width · ε)`, where `ε` is the event's per-cell probability, against `width · √(6 ε)` for the same calls made one after another. Summed over rounds with the Cauchy-Schwarz inequality, `Σ_rounds √(6 · width_r · ε) ≤ √(6 · ε · attacker_depth · queries)`. This is what turns the sequential bound's `queries²` into `queries · effective_depth`. The lemma is generic and belongs to the toolkit (slice T4); the lockstep schedule depends on the slot layout and belongs to the scheme layer.

### 3.8 Assembly and closed forms

The event bound, the hybrid's distance, the read charges and the capacity terms add up in amplitude. The coverage rates enter through kernel-checked certificates: the rate is a binomial mean (the load of one FORS instance is binomial in `num_signatures`), cut at a load beyond which a geometric tail bounds the rest, with the factor `(1 - p)^(num_signatures - cut)` bounded by a partial expansion; the rates, cuts and expansion lengths for both keys are already computed in the local analysis (loads below 40, 24 expansion terms). The closed form is proved for `queries ≤ 2^88`, as PR 760's, and the two headline theorems instantiate it at the two keys.

## 4. What is new against PR 760, feature by feature

| leanSphincs feature | consequence for the proof |
|---|---|
| hash values of 18 bytes (`n = 144`) | every fiber count changes (the 32-byte Keccak output read to 18 bytes, the 126-byte SHAKE output read in 18-byte pieces, the fibers of the output map inside the rate); every `2^-128` becomes `2^-144` |
| one-call digest, FIPS 205's field order | no `Half` event; the slot parser reads the index and the leaf selectors from one cell |
| WOTS+C of 36 chains, 4-bit digits, target sum 340 | the target-sum codeword lemmas (incomparability, "a codeword dominates only itself") restated for digits in `0 .. 15`; `C_encoding` redone from the code's density |
| hypertree 22 + 6 + 6, pruned top tree, surrogates | the honest table has a kept subtree and surrogate cells; `HiddenTargetHit` includes surrogate hits; the FORS instances are the kept ones |
| randomizer walk | search reads of digest cells (§3.3); no new event |
| SHAKE256 secrets, seven per cell; the key-derivation cell | hidden cells with multi-value outputs (§3.4); the slot parser distinguishes the two paddings |
| two lifetimes, two keys | two coverage certificates, two instantiations of one closed form |
| leanSphincs's own classical proof | the classification and the canonical graph to reuse (§3.5); the cost statements (§3.6) |

## 5. Slices

Line counts are estimates from PR 760's corresponding files, which are the guide for every slice marked "port"; "new" means designed here.

| slice | content | guide | size |
|---|---|---|---|
| M1 | the QRPM oracle on `RateBits × CapacityBits`, the parallel ports, the game, the budgets, `winProb`, the headline statement shape; the classical-adversary bridge | PR 760 `Model`, `Par/Spec`, `SufCma/Game`, `SufCma/GamePar` (port) | 2k |
| T1 | the sponge decomposition and its uniformity | `Decomposition.lean` (port) | 0.5k |
| T2 | the compressed-oracle database over `h`, `k`, `k'`: tails, intermediate pairs, good databases, the combinatorial counts | `Sponge/Database`, `Sponge/Combinatorics`, `Sponge/PermTail` (port) | 8k |
| T3 | the hardwired runtime, the read and program ports, the one-cell transition bound, the sponge's capacity events | `Sponge/Oracle/*`, `Sponge/Target` (port) | 10k |
| T4 | parallel rounds: the lockstep simulation and the `√(6 · width · ε)` round bound | `Par/*`, `EventPar`, `EventSplit` (port) | 4k |
| S1 | the Keccak view at 144 bits and the slot parser for leanSphincs's inputs (both paddings; the input lengths 68, 72, 86, 82, 374, 698, 99, 103) | `Sphincs/Keccak.lean` (new, same shape) | 3k |
| S2 | the honest table: derivation, secrets, chains, trees, kept subtree and surrogates, FORS, walk and counters; the predicates `Known`, `Public`, the disclosures | `Sphincs/HonestTable.lean` (new) | 8k |
| S3 | the hiding hybrid at leanSphincs's hidden set and disclosure schedule | `Xmss/Hybrid`, `Sphincs/Hybrid` (port of the generic part, new instance) | 10k |
| S4 | the deterministic core: a win implies an event, via `Proof/Classification` and `Proof/GraphView` | `Sphincs/Classify.lean` (new; small if the classical classification instantiates, large otherwise) | 3k to 15k |
| S5 | the event probabilities: `HiddenTargetHit`, `RevealedCodewordHit`, `CoverageHit` with the coverage certificates for both keys | `Sphincs/Coverage`, `Sphincs/Events` (new) | 6k |
| S6 | assembly: the sequential closed form, the costs, the headline theorems | `Sphincs/Assembly/*` (port of the shape) | 5k |
| S7 | the depth-aware chain on top of S6 | `Sphincs/Assembly/Depth/*` (port) | 8k |
| C | root files, the axiom and statement checks, `scripts/check.py`, README | repository conventions | 0.5k |

**Status (2026-12-08).** M1 is in `formal/leanSphincs/Quantum/` (about 3.1k lines). It defines the headline proposition `QuantumStronglyUnforgeableRpm P shape` and proves that the games cover each other (parallel over sequential over classical adversaries); it proves no bound on any forging probability, and the proposition is proved for no key and no constants. The constants of §0 remain expectations. T1 is in `Quantum/Decomposition.lean` (the decomposition and its exactness, `qrpmEvalDistMap_eq_spongePerm`). Every later slice is still to be written; the quantum security level of the specification is not formally established at this stage, and a reviewer should treat the Lean development as a statement of intent until a theorem concludes `QuantumStronglyUnforgeableRpm` for the two keys with explicit constants.

**Order.** M1 first; then the toolkit T1 to T3, which can be built and exercised on a toy scheme before leanSphincs's slots exist; S1 and S2 in parallel with T3; then S3 to S6, the sequential theorem being the first milestone; then T4 and S7 for the parallel theorem. Each slice is a reviewable unit with its own file and a docstring that cites this note's section.

**Scale.** About 70k to 85k lines, against PR 760's 68k scheme layer plus the 27k of toolkit it shares with leanXMSS, and this repository's own 82k-line classical proof. The guide saves the search for the route and the constants; it does not save the lines, because every scheme-level lemma quantifies over leanSphincs's definitions and every toolkit lemma is re-proved against the current VCVio.

## 6. Checks along the way

* The constants of §0 are a prediction. Each slice that fixes one (the event bound's `6`, the hybrid's charge, the coverage certificate, the read mass) should be compared against it when proved, and this note updated.
* The classical-adversary bridge of M1 is the test that the quantum game is the statement's game: the classical theorems `hardwareWallet_rpm` and `bots_rpm` must become instances of the quantum ones.
* Numerics: the closed form's coefficients and crossovers, the attack formulas and the certificate inputs are computed by a script in `quantum-security/analysis/` from the parameters in `Scheme/Definitions.lean`, never by hand.

## 7. Open questions

1. **The hiding hybrid's constant.** `39` of the expected `C_grover ≈ 50` comes from charging the adversary's calls at hidden cells and the program calls' Kraus weights by a Cauchy-Schwarz inequality over the disclosure events. A graded hybrid that charges the bad fraction once (PR 760 did this for part of it) or a tighter disclosure schedule could bring it toward the hidden targets' `4.9`; this is the only place where a better proof would move the bound by more than a bit.
2. **Expected versus worst-case read charges** (§3.6). Decides whether the bound has a floor at all.
3. **Reuse of the classical classification** (§3.5). Decides the size of slice S4; to be checked first.
4. **Coverage certificates.** Direct binomial certificates, as already computed, or this repository's `ForsPotential` rates, which are survival-weighted and serve a different route.
5. **Follow-ups.** The quantum random-oracle form (the same chain with each hash as one cell: a cheaper proof with `C_grover ≈ 6`); many keys (the worst user's coverage rate, and a term `0.51 · num_users² / 2^144` for two keys sharing a public parameter); gate and depth costs against NIST's categories.
