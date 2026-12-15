# Open decisions in the quantum proof

A companion to `OVERVIEW.md` (read that first; this file uses its notation: `λ`, cells,
hardwired and programmed, coins, the games G0 to G4) and to `qrpm-design.md` §7. Each section
states the problem, what the Lean development has today, the options, and what the choice
affects. Status as of 2026-12-14, on `experimental-qrom-security`.

Claims about the Lean statements below were checked against the code; estimates are marked as
such.

## 1. The bound on honest rounds (design note §7.7 (c))

This is the most consequential item: as the bound stands today, it is far weaker than the target
of `OVERVIEW.md` §1. Most of the gap came from one step that gave away more than it had to; that
step is fixed (2026-12-14, §1.3). The remainder is a floor that should become small once the honest
rounds are counted at the actual parameters; that is not done yet.

### 1.1 Where the round count enters

The hiding step (G3 → G4) re-expresses the honest table as coins (`OVERVIEW.md` §4). The
re-expression is exact only on *good* coins: the honest computation must not run into itself or
into public data. Each way of failing is an event over the coins, and its probability is bounded
by a union bound over the honest hash rounds. A typical one is the **non-head event**: some block
of an honest hash input other than its first happens to carry the public parameter `P` in the
place where a first block carries it. One block does so with probability `2^-λ`, so with `R`
honest rounds the event has probability at most `R · 2^-λ`. The separation condition is bounded
the same way, and is dominated by the same `R · 2^-λ` term.

`R` is the number of honest hash rounds: every round of every hash call that key generation and
the signer make, for every index the randomizer walk can land on (the honest table is built for
all of them, since which ones are used depends on the messages). In Lean, `R` is the expression
`honestRoundBound`, and it is bounded only through the limits that the parameter class allows
(heights up to 34, six layers, `2^34` landed indices), which gives `R ≤ 2^88`. At `λ = 144` the
event then has probability up to `2^88 · 2^-144 = 2^-56`.

### 1.2 What the bound looks like

The hiding step's bound, as proved (`rpow_inv_two_avg_gameLaw_le_counted`,
`Quantum/AdmissibleFraction.lean`), reads in amplitude (square roots of probabilities), since 2026-12-14:

```
√Pr[win in G3]  ≤  √( Pr[win in G4] + Pr[coins not clean] + ε_bad )
                    + 2 · √( N² · ( (K+1) · 2^-422 + 10 · 2^-144 + 2^-256 ) )
```

with, at `λ = 144`, `ε_bad = 2^-55 + 2^-548 + 2^-56` (separation, fibre condition, non-head
condition; the fibre term is the one at `K = 2`), `K` a parameter of the fibre condition, and `N`
the total number of oracle calls in the game: the attacker's (six table calls per evaluation of
the permutation), the signer's reads and the program calls. `N` grows like `queries`.
`Pr[coins not clean]` is counted since 2026-12-14 (§1.4, "The clean coins counted"): it adds a
second fibre term and the cells rate, `(K+1) · 2^-336 + 2^-55` under the admits, to `ε_bad`
(`rpow_inv_two_avg_gameLaw_le_ideal_counted`).

Before the fix, `R · 2^-λ` appeared in two places, and they matter very differently.

**(a) The additive bad fraction `ε_bad`.** It sits under the first square root, once, not
multiplied by anything. It is a floor on the forging probability: the bound can never go below
`ε_bad`, whatever the attacker does. This is the right shape. Only its size is a problem:
`2^-55` with the crude `R`.

**(b) The per-call term inside `N²` (fixed).** It was `2^-55`, the sum of two things charged for
every one of the `N` calls: the *head rate* `10 · 2^-λ` (the chance that one call lands on a hidden
value that a first block carries, the genuine Grover-type term) and the non-head fraction
`R · 2^-λ ≤ 2^-56`. The second dominates. Through `2 · √(N² · x) = 2 · N · √x`, it contributes
about `N · √(R · 2^-λ)` in amplitude, `N · 2^-27` at `λ = 144`. The bound's target scale is
`N · 2^(-λ/2) = N · 2^-72`. This term made the bound useless at any interesting `N`. It is now
only the head rate `10 · 2^-λ`.

### 1.3 Why (b) was an artifact, and the fix

The per-call term charged the non-head fraction once per call because the hybrid's head
weights were bounded by summing over **all** coins, and a coin failing the non-head condition was
charged its maximum weight, `1`, at every call (`sum_sum_headWeight_le`,
`Quantum/HeadSources.lean`).

But the hybrid only needs the head weights at **admissible** coins: the sum in
`Quantum/TableHeads.lean` starts as a sum over admissible coins and dropped that restriction when it
applied `sum_headWeight_le` (the `split_ifs … zero_le` step of
`sum_headWeight_decomposedTable_le`). Since 2026-12-12 admissibility includes the non-head
condition, and the non-head condition does not depend on the seed, the restriction could be kept
through the seed average. Then no coin failing the non-head condition is charged per call. The
non-head fraction appears only once, in `ε_bad` (where `Quantum/AdmissibleFraction.lean`
peels it off additively).

**Done (2026-12-14).** `Quantum/HeadAssembly.lean` now keeps the restriction: `sum_headWeight_admissible_le`
and `sum_freeHeadWeight_nodup_le` sum over the coins with distinct indices **and** the non-head
condition, so the bound `freeHeadWeight_le_sourced` is used only where its non-head penalty is
zero. `sum_headWeight_decomposedTable_le_headRate` then reads
`|MasterSeed| · (headRate · |Coins|) + |Coins|` per call, with no count of non-head coins, and
`headRate_add_nonHead_le` (`Quantum/HeadNumbers.lean`) is gone. The per-call term is
`(K+1) · 2^-422 + 10 · 2^-144 + 2^-256`, and the hybrid contributes about
`2 · N · √10 · 2^(-λ/2) ≈ 6.3 · N · 2^(-λ/2)`. That is the expected shape: with `N` about six
times `queries`, it is the origin of the `39` in `C_grover` (`OVERVIEW.md` §3). The order of the
averaging was no obstacle, because the non-head condition does not depend on the seed and
distinct indices hold at every seed or at none (`indicesNodup_seed`).

### 1.4 The floor that remains: counting `R` at the actual parameters

With (b) fixed, `ε_bad` still contains `R · 2^-λ`, a floor on the forging probability that holds
for every attacker, including one that makes no query. With `R ≤ 2^88` the floor is `2^-56` at
`λ = 144` (`2^-72` at `λ = 160`), far above everything else in the bound for small attackers.

**The count (2026-12-14, `Quantum/ProfileRounds.lean`).** Lean's `honestRoundBound`, evaluated
at the two pruning profiles by the kernel:

| | landed indices | `R = honestRoundBound` | non-head | not separated | floor `ε_bad` |
|---|---|---|---|---|---|
| standard | `2^20` | `24212220221762839 ≈ 2^54.43` | `≤ 2^-89` | `≤ 2^-88` | `≈ 2^-87.4` |
| automated | `2^28` | `6198328376771215631 ≈ 2^62.43` | `≤ 2^-81` | `≤ 2^-80` | `≈ 2^-79.4` |

(the fibre term, about `2^-548`, does not matter). An earlier estimate here, `R ≈ 2^36` and `2^44`,
was wrong: it counted the typical work per landed index, while `honestRoundBound` counts two worst
cases at every landed index (`R ≈ 2^34.43` per index):

* every layer's counter search at its limit of `2^32` encoding calls (`otsSignCost`), where the
  expected number is about `1719` (`1 / Pr[sum = 340]` for 36 uniform 4-bit digits,
  `Pr ≈ 2^-10.75`);
* every layer's tree path as if it were the top layer's, recomputed at every index
  (`treePathBound = derivationBlocks + h_top · 2^h_top · (leafCost + 1) ≈ 2^31.6`), although the
  top tree is the same for all indices and the lower layers have height 5.

**Is the floor acceptable?** Not as a clean `λ/2`-bit statement. In amplitude the floor is
`√ε_bad ≈ 2^-43.7` (standard) and `2^-39.7` (automated). The hybrid's per-call term
`6.3 · N · 2^-72` reaches it only at `N ≈ 2^26` and `2^30` oracle calls. So for every attacker
below that size the theorem can certify no forging probability below `2^-87` (standard) or `2^-79`
(automated), whatever the attacker does. That is negligible in absolute terms, and an attacker
with more calls is dominated by the Grover term anyway. But it is the same kind of floor as PR
760's `2^-56` from worst-case searches (§3), and much larger than the `2^-144`-scale floor the
headline shape suggests. It is also only part of the floor: the `¬ (Clean ∧ IndicesNodup)`
fraction is a union over honest rounds too and carries `R` as well (counted below).

**The clean coins counted (2026-12-14, `Quantum/CleanCoins.lean`, `Quantum/HonestStructure.lean`,
`Quantum/CleanFraction.lean`).**
Coins with distinct indices, sequential occurrences and an ideal history with distinct cells are
clean (`clean_of_cellsNodup`). So `¬ (Clean ∧ IndicesNodup)` lies in the coins failing the two
structural conditions, the fibre condition again, and the coins whose ideal history repeats a cell
(`fraction_not_cellsNodup_le`, the cells rate `cellsRate`:
`R²(K+1) / 2^512 + (2R² + R + R · 2^944) / 2^1088`, dominated by `R / 2^144`)
(`rpow_inv_two_avg_gameLaw_le_of_cells`). The structural conditions, `IndicesNodup` and
`OccurrencesSequential` (the encoding counters of an address are tried in the order `0, 1, 2, …`),
are deterministic properties of the honest calls, not probabilistic events, and they hold under
every choice of coins (`indicesNodup`, `occurrencesSequential`). Distinct indices: every honest
query is a slot input, a counter-search trial or the SHAKE256 derivation of a domain at its fixed
read (`PoolShape`), and the address fields with the occurrence (the counter, for a trial) name the
query. Sequential occurrences: the counter search tries `0, 1, 2, …`, and nothing else in the
honest calls makes an encoding query (`trialOrdered_honestCallsOf`). So the bound
`rpow_inv_two_avg_gameLaw_le_ideal` has no law term left except the ideal one. At
the profiles the cells rate is at most `(K+1) 2^-402 + 2^-88` and `(K+1) 2^-386 + 2^-80`
(`cellsRate_le_…`), and the floor at `K = 2`, now with every bad fraction counted, is at most
`2^-86` and `2^-78` (`countedFloor_le_standardUsersKey`, `countedFloor_le_automatedUsersKey`):
one bit more than before.


**What a sharper count gives** (estimates, from the same formulas):

| | `R` as in Lean | counter search capped at `2^18` | and the top tree counted once |
|---|---|---|---|
| standard | `2^54.4` | `2^51.7` | `2^40.1` (floor `≈ 2^-103`) |
| automated | `2^62.4` | `2^59.7` | `2^48.1` (floor `≈ 2^-95`) |

Capping the search costs little: a search runs past `2^18` attempts with probability
`(1 - 2^-10.75)^(2^18) ≈ 2^-220`, so over the at most `3 · 2^28` searches of the honest table the
cap fails with probability below `2^-190`, a new bad event. Counting the top tree once needs the
bad fractions to be unions over distinct honest cells (the honest slots are already a set,
`honestSlots`) rather than over the rounds of every landed index's computation. Both change the
round count, not the hybrid. With both, the floor is far below anything else in the bound for any
attacker that matters, as the earlier estimate assumed.

**The chosen treatment: a lower bound on the budget (decided and written into the statement
2026-12-14).** The floor is a
modelling issue, not a security one: a real attacker makes far more than the few calls at which
the floor matters. So the headline statement is stated for budgets with
`queries · effective_depth ≥ W_min`, and the floor is absorbed into the Grover term there:
`√ε_bad ≤ C_grover · √W_min / 2^72`. This excludes no attacker. The budgets are upper bounds
(`CallsAtMost`, `DepthAtMost` are monotone in the budget), so an attacker with smaller budgets also
satisfies rounded-up budgets with `queries · effective_depth = W_min`, and the bound at those budgets
holds for it. In effect the bound is evaluated at `max(queries · effective_depth, W_min)`. This is
the counterpart of the extra bound in `main`'s formalization (its cap on the queries that are not
on the target, inside the event): a side condition of the statement that does not enter the bits
of security, which are read off the bound at large budgets. Unlike that cap, a lower bound excludes
no attacker at all.

In Lean (`Quantum/Statement.lean`): `W_min` is a field of `BoundShape`, and
`QuantumStronglyUnforgeableRpm` has the hypothesis `W_min ≤ queries * effectiveDepth queries
attacker_depth`. That it excludes no attacker is proved: `winProb_le_of_quantumStronglyUnforgeableRpm`
bounds every attacker by the bound at its budgets rounded up to `workRoot W_min = ⌊√W_min⌋ + 1`,
and the classical corollaries are stated at the rounded-up budget. `floor_absorbed` is the
absorption step: a floor `ε` with `ε · 2^144 ≤ C_grover² · W_min` is at most the `C_grover`
term at work `W_min`, in amplitude. The hiding step's bound at each profile is
`rpow_inv_two_avg_gameLaw_le_standardUsersKey` and `…_automatedUsersKey`
(`Quantum/ProfileRounds.lean`), with the floor at `K = 2` at most `2^-87` and `2^-79`
(`floor_le_standardUsersKey`, `floor_le_automatedUsersKey`); with the clean coins counted
(`rpow_inv_two_avg_gameLaw_le_ideal_…`) the floor is at most `2^-86` and `2^-78`
(`countedFloor_le_…`). So the condition is `C_grover² · W_min ≥ 2^58`
(standard) and `2^66` (automated).

The lower bound has to be on `queries · effective_depth`, not on `queries` alone: the main term is
`√(queries · effective_depth)`, so a one-round attacker would otherwise need `queries ≈ W_min`. With
`C_grover ≈ 50` (the design note's estimate, not proved) and the floor of the table above:

| | floor (`K = 2`) | `C_grover² · W_min` | `W_min` | a sequential attacker (`depth = queries`) |
|---|---|---|---|---|
| standard | `≤ 2^-86` | `≥ 2^58` | `≈ 2^46.7` | `queries ≳ 2^23.4` |
| automated | `≤ 2^-78` | `≥ 2^66` | `≈ 2^54.7` | `queries ≳ 2^27.4` |

**When the parameters change, these numbers have to be recomputed.**
`quantum-security/analysis/rounds.py` mirrors `honestRoundBound` and prints `R`, the rates, the
floor and the needed `C_grover² · W_min` per profile; the kernel evaluations of
`Quantum/ProfileRounds.lean` fail until its exponents are updated to match. For `λ = 160` the
formulas of the rates change too (they are written for 18-byte hash values).

The final `W_min` follows from the proved constants; the `¬ (Clean ∧ IndicesNodup)` fraction is
now counted and is of the same order `R · 2^-144`. If a tighter statement is wanted later (a smaller `W_min`, or none),
the sharper count above is the route; it is not needed for this one.

### 1.5 The decision

* **Fix (b) by keeping the admissibility restriction in the head term** (§1.3). Done
  2026-12-14. Without it, no count of `R` would have closed the gap (at `R = 2^44`, (b) would
  still have been `N · 2^-50` at `λ = 144`).
* **Count `R` at the actual parameters, not through the parameter class's limits** (§1.4). Done
  (`Quantum/ProfileRounds.lean`, 2026-12-14): `R` counts worst cases (`2^54.4` and `2^62.4`), a
  floor of about `2^-87` and `2^-79`, and `2^-86` and `2^-78` with the clean coins counted.
* **Absorb the floor by a lower bound on the budget** (§1.4). Decided and done 2026-12-14: the
  headline statement holds for `queries · effective_depth ≥ W_min`, which provably excludes no
  attacker; it needs `C_grover² · W_min ≥ 2^58` (standard) and `2^66` (automated), `W_min ≈ 2^47`
  and `2^55` with the estimated `C_grover`. This replaces the earlier idea of stating `ε_bad` as
  its own term of the headline bound.
* **Deferred: sharpen `honestRoundBound`** (cap the counter search at `2^18`, a new bad event of
  probability below `2^-190`; count the top tree's cells once). Only needed for a tighter
  statement with a smaller `W_min`. Since the parameters are moving to `λ = 160` (§4), the numbers
  are best redone with that move.

With (b) fixed and the floor absorbed, the hybrid is sound at the intended size. What is left of
this item is to fix `W_min` from the proved constants. The `¬ (Clean ∧ IndicesNodup)` fraction is
counted (one bit on the floor).

## 2. How to state the win in the idealized game (design note §7.7 (e))

**The problem.** The classical proof's case analysis of a forgery
(`accepted_full_classification`) takes a *total* hash function `f` and concludes that an accepted
forgery either matches an honest value under `f` somewhere (one of the events) or falls into the
canonical case. Its conclusions name honest values such as chain values and one-time secrets as
values of `f` at honest inputs. In G4 those honest values that are not yet public are coins: the
challenger reads them, nothing programs them, and the attacker's database does not contain them.
So the union of the attacker's database with the programmed cells, which is how PR 760 obtained
`f`, does not determine them, and the case analysis cannot be applied to it directly.

**The proposal (2026-12-12; accepted 2026-12-14).** Take `f` as the coin table at every honest input,
hidden ones included, and the attacker's final databases everywhere else. Then:

* the root under `f` is the coins' root, and the honest values in the case analysis are the
  coins';
* `f` agrees with what the verifier saw unless the verifier's computation touches a hidden honest
  input, where the cell it read is a fresh random value independent of the coin;
* so split the win into the event `H` ("verifying the forgery evaluates a hash whose input
  contains a value the attacker was never shown") and `win ∧ ¬H`;
* under `¬H` the case analysis applies at `f`, and its conclusions are the capacity and hit
  events of the toolkit on the attacker's databases, with targets read off the coins;
* `H` is an event about the final outcome at fixed coins: the hidden values are uniformly random
  given what was disclosed, so its probability is about (positions in the verifier's
  computation) × (hidden values) × `2^-λ`.

**What it costs.** One new general lemma: the analogue, for the game's final outcome, of the
lazy-sampling lemma the hiding step already uses for individual calls
(`sum_queryWeight_adaptive_le`). The count of `H` adds another additive floor term, of the same
kind as `ε_bad` in §1 (its size depends on the count of hidden values, so on `R` again).

**The alternatives.** The design note names the two choices inside the proposal: which reading
of a hidden target the event bound is applied at (the coin value, or the honest table's value),
and how the verifier's own reads enter the final view. A different route would avoid the total
function, restating the case analysis for partial functions. It is the same strategy in other
words: its "the verifier reads an undefined input" case is `H`, bounded by the same guessing
argument over the same positions and hidden values, so it gives no better bound; it differs in
boilerplate, and it would not reuse the classical classification as stated
(`accepted_full_classification` takes a total `f`).

**The decision (2026-12-14).** The proposal is accepted: the win in G4 is stated at `f` = the
coin table at every honest input and the attacker's final databases elsewhere, with `H` split off.
**The event bound is applied at the coin value** of a hidden target. How the verifier's own reads
enter the final view is not a choice either (settled 2026-12-14): a cell the verifier reads that
the attacker never recorded holds a fresh value drawn after the forgery is fixed, and whether that
value enters `f` through the databases after the verifier's reads (the toolkit's events at the
verifier's cells) or is left out of `f` (a guessing term next to `H`), the bound is the same
guess over the same reads. The proof takes `f` at the final state after the verifier's reads, as
decided on 2026-12-09 (qrpm-design §3.5), because that reuses `Quantum/VerifierReads.lean` and the
read error of `Quantum/HardwiredReadError.lean`. The lemma itself is proved
(`sum_finalMass_adaptive_le`, `Quantum/FinalView.lean`); the lazy-sampling property of the game's
final states is proved (`Quantum/FinalAgreement.lean`). `H` is stated and bounded
(`Quantum/HiddenTrace.lean`, 2026-12-14): at the purified runtime of the ideal law the outcome's
final states are lazily sampled bit by bit, and `H` holds when some input the verifier queries
carries, at some byte offset, the value of one of its candidate payload positions whose digest
slots are all outside the bit label of the final hardwired cells. Its sources are the digest
slots of the position (a tuple source at rate `2^-digestBits`), so summed over the coins its mass
is at most `traceCount · 2^-144` per coin assignment, and with the verifier's round bound
`traceCount ≤ 2^27`, at most `2^-117` (`sum_hiddenTraceMass_le_numeric`), far below the floor of
§1. The ideal law splits accordingly (`Quantum/IdealSplit.lean`): at the empty cells, the ideal
law of a win is at most the mass of the final states that win outside `H` (`winFreeMass`) plus
the mass of `H`, so summed over the coins at most `∑ winFreeMass + 2^-117 · |Coins|`
(`sum_idealLaw_true_le`). Outside `H` the verifier's trace reaches only programmed honest inputs
(`Quantum/TraceCoverage.lean`, 2026-12-14): the batches program exactly the pool inputs that
become public (the slots whose payload is computable, and the trials of keys whose message is
disclosed), the final states of the game are ideal public states, and at such a state, under the
non-head condition `GoodNonHeads` (already counted, `2^-56`), a pool input of the trace that is not
public carries a position that is not computable whose digest slots lie outside the bit label, so
it is in `H` (`hiddenTrace_of_not_publicInput`, `cells_programmed_of_mem_winFreeSet`). The digest
and randomizer inputs depend on the message, so they are not in the pool and need no candidate.
The verifier's read log agrees with the register (`Quantum/ReadAgreement.lean`, 2026-12-14): a
read of the purified runtime returns the value of its cell at the state, the hardwired value at
a hardwired cell, and reads keep the keys and the hardwired cells; so the outcome ends at ideal
public states at which every logged cell holds that value (`winFreeMass_eq_agree`), and there
the verifier read the hardwired value at every logged cell of the ideal records of a pool input
of its trace (`cell_eq_of_mem_winAgreeSet`); since no read returns the empty outcome, the
verifier ends still reading, so its log determines its trace (`readStates`). The hardwired
values are the coin records' values (`Quantum/IdealValues.lean`, 2026-12-14): every hardwired
cell holds the value of an ideal port of a pool input, and when the ideal history's cells are
distinct (the condition `fraction_not_cellsNodup_le` already counts) two such ports at one cell
are equal, so at the final states every cell of an ideal port of a pool input of the trace holds
the port's value (`cell_eq_value_of_mem_winValuedSet`). There the union view of the read log
answers every pool input of the trace with the coin hash (`Quantum/TraceAnswers.lean`,
`unionKeccak_eq_coinHashes_of_mem_winValuedSet`): a determined absorption at a log agreeing with
the ideal records follows the ideal states. The classification of `win ∧ ¬H` applies
(`Quantum/WinView.lean`, `Quantum/CoinRoot.lean`, `Quantum/WinClassification.lean`, 2026-12-14):
`f` is the coin view (`coinView`: the coin hash on the pool, the union view of the read log
elsewhere); on the verifier's trace it is the union view, so the verification at `f` returns the
verifier's verdict and accepts the forgery; the root at `f`, with the SHAKE256 table of the coin
answers (`coinShakeTable`, which cut to a read is the coins' SHAKE256 answer), is the coins' root,
since the top tree's root queries pool inputs only. So at a final state of a win outside `H`
(non-head condition, distinct cells in the ideal history) the forgery is a canonical opening at
`f`, a tree hit, or a landed index with a WOTS+C or FORS exception
(`classification_of_mem_winValuedSet`). That conclusion is a condition on the outcome (the
forgery and the read log) and the coins alone (`ClassifiedOutcome`), so `winFreeMass` is at most
the law of the classified outcomes (`Quantum/WinOutcome.lean`, `winFreeMass_le_classified`), an
event the purification does not see. The honest values it names are the coins' values whenever
their computation queries only honest calls (`Quantum/CoinTargets.lean`,
`evalWithAnswerFn_coinView_simulateQ`; so far the canonical messages and FORS keys of landed
indices, the roots of the trees of the kept subtree, and the nodes of their kept parts and the
paths of their kept leaves, and the counter and codeword selected for the canonical message of
a layer, through a two-oracle form of the counter search, the chain secrets and the chain
values of kept keys, and the FORS roots of landed indices). What is left: reading the cases as
events of the read log's databases with those targets, and bounding them, which bounds
`winFreeMass`. The route (2026-12-14): the classical refinement already reads the cases as
target hits at any answer function consistent with canonical graph labels
(`Proof/Classification/Accepted.lean`, `WinRefined.lean`: `treeHit_hit`, `forsException_hit`,
`leafOutput_hit`, `encodingMatch_hit`, …, into `targets parameter (fullTable f parameter seed
labels) input`, at most one target per input, keyed by its address and never at the canonical
input), apart from the canonical opening (coverage and the revealed codeword) and the
second-order chain cases. At the coin view the labels and the table are the coins' (the honest
values above), so a hit is a trace input, determined by the read log, whose union-view hash value
is the coins' target at its address: `TargetBad` of the read log's databases with the per-tail
target read off the coins (`mem_targetBad_of_truncateHash_eq`), then the read error and the
event bounds of T3. Begun (2026-12-14): labels consistent with any answer function, with the
surrogates at the boundary, are read off it (`Quantum/AnswerLabels.lean`, `graphLabels`), so the
classical hit lemmas apply there (`Quantum/WinHits.lean`), and a classified outcome is a target
hit in the verifier's trace, the canonical opening, or a landed index with a WOTS+C case that is a
hit only in pairs (encoding match, two linked edges, two contacts, marker with contact;
`Quantum/WinCases.lean`, `classifiedOutcome_cases`). The targets of two answer functions
agreeing on the active canonical inputs agree (`graphTable_graphLabels_congr`: the secrets and
surrogates are SHAKE256 values). Under the labels of the coin hash the canonical input of every
pool-active position (an active position outside FORS, or a FORS position of a landed index) is
the honest slot input of its address, hence in the honest pool (`Quantum/CoinLabels.lean`,
`answerInput_eq_slotInput`). The FORS positions of the other indices are active in the canonical
graph but not computed by the honest calls, so the coin view answers them from the read log. No
single hit uses them (a FORS exception is at a landed index, the other hits are at chain, leaf and
tree positions), so the targets are restricted to the pool-active positions (`poolTargets`).
These are the coins' at the coin view of every read log (`Quantum/PoolTargets.lean`,
`poolTargets_coinView`), and a classified outcome is a hit on them, the canonical opening, or a
paired WOTS+C case (`classifiedOutcome_cases_pool`). On the verifier's trace the coin view is
the union view of the log, and the log determines the trace. So a win outside `H` is a hit read
off the log (an input of the trace, determined by the log, whose union-view hash value is the
coins' target at it), the canonical opening, or a paired WOTS+C case (`Quantum/LogHits.lean`,
`winFreeMass_le_evalDistMap_logCase`). The accepted per-tail target is stated (`Quantum/TailTargets.lean`,
`coinTailTarget`): the coins' restricted target at the address of the tail's head, none on the
honest tails. **Revision (2026-12-14): only the whole ideal tails of the pool inputs are exempt,
not their prefixes.** Exempting the prefixes would exempt the attacker's own evaluations of them:
a one-block input whose padded block is the first block of a multi-block pool input has a prefix
tail, and its output comes from cells the signer need not have programmed. With whole tails
exempt, a hit is no pool input (`not_mem_honestPool_of_mem_targets`: a pool input is the
canonical input of its address or an encoding trial, and no boundary position is a structural
slot), and a determined tail equal to an ideal tail, where the log steps along that ideal path,
comes from the same input (`eq_of_databaseTail_eq_idealTail`). So a log hit puts the read log,
and every database it extends, into `TargetBad` (`mem_targetBad_of_logHit_of_stepsIdeal`). The
price is in S5: an honest path the signer programs reaches its target at a proper prefix only if
an intermediate ideal rate of a pool input truncates to the target at its first block
(`IntermediateHit`, `intermediateHit_of_honestTail`), a collision of a rate coin no answer reads
with the query's hash value. It is counted at `honestRoundBound · 2^-144 ≤ 2^-56` and peeled off
the ideal laws (`Quantum/IntermediateHits.lean`, `Quantum/IntermediateFraction.lean`,
`rpow_inv_two_avg_gameLaw_le_ideal_intermediate_counted`). A hit whose tail is a whole honest
tail while the log leaves that ideal path is split off deterministically
(`Quantum/OffPathTails.lean`, `mem_targetBad_or_offPath_of_logHit`): the hit is not the pool
input, so their blocks differ, and walking the equal tails finds a first round `k` of the pool
input where the log's step is defined but misses the ideal state. That round is not the last,
and the log holds a capacity key in at the ideal rate after round `k` plus the next block
(`OffPath`). That ideal rate is a rate coin no honest answer reads.

**`OffPath` is bounded** (2026-12-14, the method of `H`, no new decision). The lazy-sampling
property of the ideal game's final states is over the coin bits, labelled by the parameter-aware
bit label of the final hardwired cells (`finalLazilySampled_purified_outcomeBitsAt`). At a final
state of a win outside `H` with ideal values and an agreeing read log, under the non-head
condition and distinct cells in the ideal history (`Quantum/OffPathBound.lean`):

1. *The pool input is not public* (`not_publicInput_of_offPath`): every cell of a public pool
   input's ideal records is hardwired with its port's value (`IdealPublic`, `IdealValued`), the
   read log holds those values, and its step would be the ideal one.
2. *Its rate coin at round `k` is undisclosed* (`disjoint_nameBits_rateKey_coinBitsAt`): the base
   coins are no such coin; a programmed cell carrying the parameter is the head block of a public
   pool input, whose own coins are at another index and whose payload bits belong to positions,
   which no bit of the coin does.
3. *The source count* (`Quantum/OffPathMass.lean`). `OffPath` now also records that the named rate
   (the ideal rate plus the next block) is an entry of the hit's tail off the read log, the hit
   being an input of the verifier's trace (its tail is the pool input's ideal tail). So the coin
   is a tail entry of the trace minus the next block of its slot. The tail entries number at most
   `verifyRoundBound ≤ 2^14`, and the next block is read off the base and payload bits, none of
   them a bit of the coin. No bound on the read log's size is needed. With the rate coins of all
   `|CoinSlot| ≤ 2^355` slots as sources, the mass summed over the coins is at most
   `2^355 · 2^14 · 2^-1088 = 2^-719` per coin assignment (`sum_offPathMass_le_numeric`).

The mass of a win outside `H` is split accordingly (`Quantum/LogHitSplit.lean`,
`winFreeMass_le_split`): a bad read log (every database it extends is in `TargetBad`), `OffPath`,
and the canonical opening and paired WOTS+C cases. The read error is proved at the game
(`Quantum/ReadErrorGame.lean`): a bad read log is a law of the outcome, the same in the purified
runtime and in the compressed runtime at the empty cells; there a state holding the read log at
its hardwired union is in `TargetBad`, and the states that do not hold it weigh at most
`3 · verifyRoundBound · 2 / 2^512` (`logBadMass_le_eventWeight`). The event bound applies to
the event capped at `H` hardwired cells per database (`Quantum/UnionTargetEvent.lean`; the
fresh-cell bound of `TargetBad` depends on the sizes of the union, so an uncapped event has no
fresh-cell bound at every classical datum, as the graded bound asks). The hardwired cells grow by
at most one per classical call, so with `H` the classical calls of the game the final states are
below the cap and the mass of a bad read log is at most the graded event bound of the capped
event, with the flip costs of the read and program calls relative to any projectors, plus the
read error (`Quantum/TargetBadGame.lean`, `logBadMass_le_flipCost`).

**How the read calls enter the event bound (found 2026-12-14; option (a) done, see below).** The graded bound charges
the classical calls additively under one square root, `√w ≤ ∑ √(6 ε_n) + √(∑ cost)`. For a read of
a cell that is not hardwired this does not give a small cost. On a block (the other cells
fixed) the event is diagonal, `D` on the cell's register, zero at the empty cell and one on the
values `S` that put the slice into the event (upward closure), `|S| ≤ ε |Value|` by the
fresh-cell bound. The read measures in the decompressed basis `C |u⟩` with `C = 1 - 2 |χ⟩⟨χ|`,
`χ = (|⊥⟩ - |φ₀⟩)/√2` and `φ₀` the uniform superposition of the values, so its flip operator is
`F = ∑ᵤ C Pᵤ C D C Pᵤ C - D = -C · offdiag(C D C) · C`. `C D C - D` has the rank-two part
`-2 |χ⟩⟨Dχ| - 2 |Dχ⟩⟨χ|` with `‖Dχ‖² = ε/2`, whose entries between `|⊥⟩` and a value of `S` are
`√ε`. So `‖F‖ = Θ(√ε)`: a read can raise the weight by `Θ(√ε)` cross terms (from a
superposition of the uniform state and a value of `S`), like a quantum query, and no cost
`O(ε) · tr σ` bounds it. With the flip cost's projector `P` the cross terms land on `P`'s mass:
`P` the states whose cell holds a value of `S` makes `p` the event weight itself, a
multiplicative growth per read; `P` the recorded cells makes `p ≈ 1` at the verifier's reads.

Options. (a) Charge the reads of cells that are not hardwired like sponge calls, `√(c ε)` per read
in amplitude: a commutator certificate for the read instrument (it is the decompressed-basis
measurement, the classical query of the compressed oracle) and a graded bound that sums reads
with the sponge calls. The verifier's `3 · 2^14` reads then cost about
`3 · 2^14 · √(c · 2^-141) ≈ 2^-53` in amplitude, the signer's reads of fresh cells the same per
read, so their worst-case count meets §3. (b) Keep the event bound on the state before the
verifier and handle its reads by the read error alone: the verifier's fresh cells are then not in
the databases the event looks at, and the classification would have to be stated at the union
before the verifier's reads plus its log, which changes S4. (a) is the general fix; (b) avoids
the verifier's reads but not the signer's.

*Done (option (a), `formal/Quantum/ReadCommutator.lean`).* With the commutators
`Yₒ = [D, C Pₒ C]` of one block, `∑ₒ ‖Yₒ‖²_F` counts the squared entries of `C Pₒ C` between
contents of different labels. For each outcome this is `2 A B` with `A + B = 1` (the column of
`C`), and `A` or `B` is small for every outcome. For the empty outcome `A = |S|/|Value|`. For a
value of `S`, `B ≤ 2/|Value|`. For a value outside `S`, `A = |S|/|Value|²`. Altogether the sum is
at most `8 |S| / |Value| ≤ 8 ε` (`sum_readCell_flip_le`). The block Frobenius bound on the
stacked commutators gives `∑ₒ Yₒᴴ Yₒ ≤ 8 ε` on grades below the fresh-cell bound
(`posSemidef_readCell_certificate`). The read Kraus operators are classical on the hardwired
cells and the memory, so for an event that does not depend on the memory the certificate lifts
to the hardwired register (`posSemidef_readKraus_certificate`), and a hardwired cell commutes
with the event. The Minkowski inequality over the outcomes then gives `√w' ≤ √w + √(8 ε tr σ)`
per read (`rpow_inv_two_potential_readPortKraus_le`). The graded bound counts sponge and read
calls together as the quantum calls, at rate `8 ε n`, and charges only the program calls
additively (`eventWeight_spongeHardwiredRuntime_le_reads`). For `TargetBad` of the union this is
`logBadMass_le_programFlipCost` (`Quantum/TargetBadGame.lean`): the reads cost `√(8 ε_n)` like
the sponge calls, and only the program flip costs remain.

The program calls need the count of §3.3 (an honest cell completing an adversarial tail through
an honest state): the programmed value is a coin, so the flip is only small on average over the
coin, which brings the lazy sampling of `H` and `OffPath` into the event bound.

*Progress (2026-12-14, `formal/Quantum/ProgramFlip.lean`).* A program call is classical
(`s ↦ hardwiredProgramMove cell value s`: clear the database cell, hardwire the value), so its flip
operator is diagonal (`sum_programKraus_conj_projector`). With the trivial projector `P = 0` its
flip cost is at most the weight of its *flip set*, the states outside the event that it moves into
the event (`flipCost_programPortKraus_zero_le`). The mass of a bad read log is then at most
`(∑ √(8 ε_n) + √(∑ program flip-set weights))²` plus the read error
(`logBadMass_le_programFlipSet`). For `TargetBad` of the capped union, upward closure discards
the old content of the cell (an adversary's database entry or an earlier hardwired value): with
`V` the union view with the programmed cell cleared, a flip means `V ∉ TargetBad` and
`V[cell := value] ∈ TargetBad` (`mem_programFlipSet_unionTargetEvent`). This is the fresh-cell
event of `V` at the programmed value.

*What remains, in two parts.*

1. *Averaging over the coin.* The flip-set weight is a query weight at the program ports. Its sum
   over the coins is the adaptive view lemma at queries (`sum_queryWeight_adaptive_le`,
   `Quantum/AdaptiveView.lean`). Take as source the slot of the programmed value and
   `F = {v' | V ∉ TB_{coins[slot := v']} ∧ V[cell := v'] ∈ TB_{coins[slot := v']}}`, which
   does not depend on the slot by construction. The bound is then `κ` per call index times the
   traces, with `κ` the count of part 2. The lemma needs the lazy-sampling property at the
   program ports. The proved one, `lazilySampledOn_hardwiredGame_coinData`, charges only the
   sponge and read ports (`isLeft`): a program port carries its value, a coin, so the weights
   per port do not agree between coins that differ there. The program ports need a variant whose
   sets are blind to the port's value (or summed over the ports), with the agreement of the runs
   up to the input of the first port that leaves the label. *Found 2026-12-14:* the label
   `coinLabel` discloses a pool input's coins all at once, when the `capacityKeyIn` cell of its
   head block is hardwired (`cellLabel` names the whole slot of the address). So only the head
   call of a path leaves the label. The program calls of its later cells (`capacityKeyOut`,
   `rateKey`, the later `capacityKeyIn` cells) find their values already disclosed and cannot be
   averaged at their own call. Two ways out. (a) Average the whole path at its head call: the
   signer's program calls of one path follow each other with no adversary call in between, so
   the state at a later cell is the state at the head with the earlier path cells hardwired. The
   flip sets of all cells of the path are then events of the state at the head (a coin-tuple
   event), and the count `κ` covers a fresh cell whose union view already holds the earlier
   cells of the same path. (b) A finer label disclosing coin by coin as the cells are
   hardwired. That needs new agreement proofs for the game (`GameAgreement.lean`) and does not
   remove the earlier cells from the count. (a) reuses the proved agreement. The weight at a head
   call must also be blind to the port's value (its cell is the head block, which the disclosed
   data fix), since the runs of two agreeing coin families make the leaving call with different
   values (`AgreeUntil.leave`). For that `queryWeight_eq_of_agreeUntil` needs a variant whose
   weights at the two leaving calls agree on agreeing inputs instead of vanishing. The one-call
   sum over the coins,
   `∑_coins (a + √T)² ≤ 2 |Coins| a² + 2 ∑_coins T`, costs a factor 2 and needs no new idea.
   *Progress, route (a) (2026-12-14).* The infrastructure is proved. (i) Paired agreement
   (`AgreeUntilPaired`, `Quantum/LeavingWeights.lean`): the runs of two coin families may leave
   at different calls when the two leaving ports are paired; weights that agree at paired
   leaving calls on positive states give equal query weights (`queryWeight_eq_of_agreeUntilPaired`).
   For the game the pairing is two head `capacityKeyIn` ports with the same `cellLabel`
   (`PairedLeave`, `Quantum/PairedGameAgreement.lean`), so the hardwired game and its outcome are
   lazily sampled for every weight that at a head port depends only on the head's label and the
   runtime register (`HeadAdmissible`, `lazilySampledFor_hardwiredGameOutcome_coinData`); the
   adaptive view lemma takes such restricted families (`LazilySampledFor`,
   `sum_queryWeight_adaptive_le_of_admissible`, `Quantum/AdaptiveView.lean`). (ii) Regrouping
   (`Quantum/PathFlip.lean`): a program move pulls a projector's potential back to the preimage
   set (`tsum_potential_programPortKraus`), so the flip weights of a path's calls are potentials
   at its head of the sets pulled back along the earlier cells (`pathSet`); a batch of paths is
   dominated by any head charge covering these sums (`totalWeight_programCalls_flatMap_bind_le`).
   (iii) The game (`Quantum/HeadCharge.lean`): the program-flip weights of the hardwired game and
   of its outcome are at most the total weight of any charge that agrees on the sponge and read
   ports and at each signing path's head dominates the path's pulled-back potentials
   (`totalWeight_hardwiredGameOutcome_le`). (iv) The concrete head charge (2026-12-15): the
   union over the batch inputs with the head's label (`Quantum/HeadWeight.lean`), restricted to
   the states where the label's capacity part is undisclosed (`Quantum/HeadInvariant.lean`) and
   averaged over the bits by the tuple lemma (`Quantum/HeadSourceBound.lean`).
2. *The count `κ`.* For a fixed union view `V` and fixed other coins, the fraction of values
   `v'` of the slot for which `V[cell := v']` enters `TargetBad` while `V` does not, under the
   targets and exemptions of `coinTailTarget` at `coins[slot := v']`. Without the dependence of
   the targets on `v'` this is the fresh-cell bound `preimageRateBound`. The dependence enters
   in two ways. (i) The target at the address of the programmed input is the truncation of a
   rate the call itself fixes, so a tail through the new cell reaching it is the honest tail
   (exempt) or a different tail into the same capacity. (ii) The honest tails, which are
   exempt, contain blocks that are coin values. This is §3.3's "honest cell completing an
   adversarial tail through an honest state". Distinct cells and the intermediate collisions
   (`IntermediateHits`) are the coin conditions it uses. **Proved (2026-12-15)**, per cell
   kind. At position `3 r` (`3 r + 1`) of a pool input's path the source is the round-`r`
   `capacityKeyIn` (`capacityKeyOut`) coin. Changing it shifts the value of that cell and leaves
   the earlier cells, the pool and the targets unchanged (`Quantum/FlipSources.lean`), so the
   count is that of `TargetBad` at a fresh capacity cell of a database of size at most
   `H + M` (`Quantum/FlipCount.lean`), where `M` bounds the database grade by the number of calls
   (`Quantum/FlipGrade.lean`). The `rateKey` cell flips nothing without an intermediate hit
   (`Quantum/FlipRateKey.lean`). Together, `κ = flipCount / 2^512` (`Quantum/FlipKappa.lean`,
   `sum_flipSources_le`), and the mass of a bad read log summed over the coins is at most the
   masses outside the good coins (non-heads, distinct cells, no intermediate hit) plus the read
   and sponge terms with `√(3 · maxRounds · n · κ)` for the program flips
   (`Quantum/FlipAssembly.lean`, `sum_logBadMass_le`). The bad coins are peeled off the ideal
   laws: the average hybrid keeps them only at admissible coins without an intermediate
   collision and with distinct cells, which are good for the flip count
   (`Quantum/FlipGoodFraction.lean`, `rpow_inv_two_avg_gameLaw_le_ideal_flipGood`), and over such
   coins the bound has no bad-coin term (`sum_logBadMass_le_of_flipGood`). *The numbers and the
   chain (2026-12-15).* At Keccak sizes, with `G = 18` and all calls below `2^k`, `k ≤ 120`, each
   sponge or read call costs `2^-70` in amplitude (`ε_n ≤ 2^-144`) and the program flips
   `2^(2k) / 2^207` (`flipCount ≤ 108 (s + 1)³`, `maxRounds ≤ 2^89`), so the mass of a bad read
   log over good coins is at most `(queryCalls / 2^70 + 2^(2k) / 2^207)² + 2^-495` per coin
   assignment (`Quantum/FlipNumbers.lean`, `sum_logBadMass_le_of_flipGood_numeric`). Chained
   through `idealLaw_true_le` and `winFreeMass_le_split`, with `H` and `OffPath` at their
   numbers and the permutations failing `GoodPermutation π 18` peeled off at `2^-771`, the
   average hybrid is bounded up to the average mass of the other cases of a win
   (`Quantum/IdealAssembly.lean`, `rpow_inv_two_avg_gameLaw_le_otherCase`, with the other
   terms in `idealTermRate`). Left: the other cases (the canonical opening and the paired
   WOTS+C cases), and discharging the game's hypotheses (the call counts, the measurability of
   `LogBad`).

**The other cases of a win (open, 2026-12-15).** Everything else in the ideal laws is bounded
(`rpow_inv_two_avg_gameLaw_le_otherCase`, `Quantum/IdealAssembly.lean`); what is left is the
average of `otherCaseMass`, the canonical opening and the paired WOTS+C cases without a log hit.

*The canonical opening is coverage.* At a final state outside `H` every FORS secret the forgery
opens is disclosed (an undisclosed one is a hidden value in the verifier's trace, which is `H`),
and a canonical opening at the randomness and message of a signed pair is that signature
(`canonical_signed_eq`, `Proof/Classification/Win.lean`), so no win. So the case is
`CoverageHit` of the design table: the digest of a pair `(R, M)` that was not signed lands on a
kept instance all of whose selected leaves are disclosed. The obstacle is where the signer's
landings live. In the ideal game the signer's randomizer and walk attempts are *read* cells
(`digestReads`, `Quantum/HardwiredGame.lean`; decided 2026-12-10 so that the digest cells are
not reprogrammed), so the covered set is a function of the signing log and the read results,
not of the coins and not of the register's hardwired cells alone (the bit label records the
disclosed leaves per tree, not which leaves came from which signed digest tail). An event of the
register would have to exempt the signer's own digest tails. Exempting them by the union view's
randomizer cell (`R - R₀(M) < digestAttemptLimit`) is not upward closed (a new randomizer cell
removes a tail from the event) and would also need an event for adversary queries containing
`SK.prf`.

Options:

* **(a) Program the walk's digests.** Make the signer's randomizer and attempt digests coins
  (programmed cells, by signing order, like the pool), so that the landings of all
  `signatureLimit` slots are a function of the coins, `C(coins)`, fixed in advance. The case is
  then `TargetBad` with a target *set* per tail (a digest-shaped tail that is not a programmed
  attempt, landing in `C(coins)`): the fresh-cell rate is `price(C(coins)) · 2^-144`-like
  (`equalFibers_outputLanding`, an output type `Unit ⊕ Rate` turns the set into one target with
  fiber bound `|covered rates|`), the program flips are counted as for `κ`, and Jensen over the
  coins gives the mean price, the certified coverage probability (`mean_price_signerWalks_le`,
  `Quantum/WalkLanding.lean`). Cost: the hop from the read digest cells to programmed ones
  (the per-call hybrid of §3.4 again, at the digest slots) and re-proving the parts of S4 that
  use `digestReads`.
* **(b) Keep the reads, put the signing log in the event.** Carry the signer's landed digest
  tails in the runtime's memory register and state the event on databases, hardwired cells and
  memory. The read certificate (`Quantum/ReadCommutator.lean`) assumes an event that does not
  depend on the memory, and the signer's own fresh digest reads then flip the event (a new
  landing covers earlier adversary tails), which needs a flip count over the read value, a read
  analogue of `κ`.
* **(c) Lazy sampling of the signer's reads.** Bound the outcome event directly, as for `H` and
  `OffPath`, by a lazy-sampling property over the signer's digest read results. This needs those
  results to be coins of the purified runtime, which they are not.

**Decided 2026-12-15: (a).** The plan, with what the reading of the code showed:

1. *The walk coins* (done, `Quantum/DigestCoins.lean`). The digest input `R ‖ P ‖ root ‖ M'` is
   `132` bytes and the randomizer input `128`, so each is one block, one round of the sponge,
   and an attempt's hash output is the first `256` bits of one rate coin. Attempt `j` of the
   `i`-th signature gets the coin slot of address type `255` (no tweakable hash has it), key
   pair `i`, `word2` `j` (`walkSlot`); for at most `2^32` signatures the slots are distinct, and
   the mean price over uniform coins of the walks on their rate coins is at most the coverage
   probability (`mean_price_walkSlotsOf_le`). So `C(coins)`, the landings covered by the walks
   of all `signatureLimit` slots, is fixed by the coins and over-approximates what the signer
   discloses.
2. *The event on the databases alone* (done, `Quantum/CoverageEvent.lean`,
   `Quantum/CoverageNumbers.lean`). `CoverBad`: a database tail of one digest-shaped block
   (the public parameter and root) whose output's landing is in `C(coins)`, i.e. `TargetBad`
   with the output type `Unit ⊕ RateBits` (`inl ()` exactly for a covered landing, fiber
   `price · |RateBits|` by `equalFibers_outputLanding`). Its fresh-cell bound is that of
   `TargetBad`; a program call only clears a database cell, so it flips nothing (upward
   closure), and the signer's own programmed attempts, being hardwired, are never database
   tails, which is the exemption. At Keccak sizes the weight is at most
   `8 q² (price + 2^-143)` (`sum_sqrt_cover_le`); it is linear in the price, so no Jensen step
   is needed, and the mean over the coins is at most `8 q² (coverageProbability + 2^-143)`
   (`mean_ofReal_price_walkCover_le`).
3. *From a canonical opening to `CoverBad`.* Outside `H` the forgery's FORS secrets are
   disclosed, so its landing is covered by the signer's landings, hence in `C(coins)`. The
   verifier read the forgery's digest cells: if they are database cells, the final databases
   are in `CoverBad` up to the read error; if the head cell is hardwired, the block is a
   programmed attempt (then the pair was signed, `canonical_signed_eq`, no win) or a pool block
   (excluded by shape or counted over the coins); a later hardwired cell is a capacity or rate
   coin named by the read log, counted by lazy sampling as `OffPath`.
4. *The game hop.* The signer takes `R₀` from a randomizer coin of its signature slot and
   programs its attempts' cells with the walk coins instead of reading them. The hop from the
   game with reads charges the adversary's weight on the randomizer cells (inputs holding
   `SK.prf`, over the seed) and on the attempt cells before the signature discloses `R₀` (by
   lazy sampling over the randomizer coin), and re-proves the parts of S4 and S5 that use
   `digestReads` (the labels then cover the walk slots).

   *Refinement (2026-12-15, after reading the ideal game).* The hop is best placed between two
   ideal games at the same coins, after the split, rather than at the hardwired game: the ideal
   game with reads (`hardwiredGameOutcome (coinData π seed coins) A`) and a programmed ideal
   game whose signer computes its digests from the walk coins and programs the attempt cells
   (`programmedGameOutcome`, `Quantum/ProgrammedGame.lean`: `R_0` of the `i`-th distinct signed
   message from a rate coin at address type `254`, the walk on the coins' stream, the ideal
   records of every tried attempt programmed; every digest it answers with lands on a landing of
   `walkCover coins`, `covered_walkCover_of_requestDigest`). The parts of S4 and S5 that use
   `digestReads` (H, `OffPath`, the bad read log) stay at the game with reads.

   *Correction (same day).* What crosses the hop must be an event of the classical outcome, not
   of the final register: the two games' final states differ structurally (the programmed game
   hardwires the attempt cells, the game with reads leaves them to the keys), so their distance
   as states is not small, and `otherValuedSet` (which asks for ideal public cells) has mass
   zero in the programmed game for that reason alone. `OtherCase` itself is an event of the
   outcome (`LogCase ∧ ¬LogHit` at the coin view), and its mass is what `IdealAssembly` needs,
   so the hop carries it as it is, and the outside-`H` reasoning is redone in the programmed
   game:

   * *the hop*: the law of `OtherCase` in the game with reads is at most its law in the
     programmed game plus the hop's distance on the outcome;
   * *`H` in the programmed game*: the same event of the final states and the same lazy
     sampling, with the walk and randomizer slots in the base of disclosed coins (the walk ports
     program only those, which are no payload slots), so its bound carries over;
   * *the register invariants of the programmed game*: every hardwired cell holds an ideal port
     of a pool input or of a tried attempt, the pool part being the ideal public cells of the
     transcript, and the read log agrees with the register (as `Quantum/IdealValues.lean`,
     `Quantum/IdealPublic.lean`, `Quantum/ReadAgreement.lean` for the game with reads);
   * *the reduction*: at a final state of `OtherCase` outside `H` with these invariants, the
     canonical opening's FORS secrets are disclosed positions, so FORS leaves of landed digests
     of the transcript, which are programmed walk landings, so the forgery's landing is covered
     by `walkCover coins`; then the forgery's digest cells are database cells (`CoverBad` up to
     the read error) or hardwired (a tried attempt: the signed pair, no win, or a non-landing
     attempt, which contradicts the landing; a pool port: excluded by shape).

**The hop itself (open, 2026-12-15).** The programmed game and its first register invariant are
written (`Quantum/ProgrammedGame.lean`, `Quantum/ProgrammedValues.lean`). The hop from the game
with reads to it is not a hop between runtimes, which is what the square-root hybrid of VCVio
handles (`rpow_inv_two_evalDistMap_tableRuntime_le`), but between two challengers on one
runtime. Two ways:

* **(h1) At the runtime, a composite digest port.** Make each request's digest one port of the
  runtime, implemented once as the reads and once as the programmed walk, and apply the hybrid:
  the cost is the Kraus weight of the difference per request. In the purified runtime the reads
  are diagonal in the keys and commute with the sponge calls, so the difference is the
  dependence of the state on the keys at the request's randomizer and attempt cells; it is
  bounded by the adversary's mass there before the request, small because those cells hang off
  `R_0` (lazy sampling over the randomizer coin) and the randomizer cell off `SK.prf`. New: the
  composite port, the bound on its Kraus difference, and the mass bound.
* **(h2) At the table, before the hardwired game.** The lazy challenger with digest slots
  (`Quantum/LazyDigests.lean`, `Quantum/DigestGoodFraction.lean`) already computes the honest
  signatures from slots on good tables, per transcript, with the bad tables counted. Switching the
  hardwired challenger's signer from `digestReads` to the slots with program calls of the tried
  attempts makes the ideal game the programmed game directly, with no quantum hop; the cost is
  re-proving the parts that use `digestReads` (twelve files of S3 and S4, `GameAgreement`,
  `IdealPublic`, `IdealValues`, `HeadInvariant`, `BitGame` among them) and the reason for the
  decision of 2026-12-10 (the digest cells as hidden cells of the view lemma, message-dependent).

**Decided 2026-12-15: (h1).** The composite digest port, at the runtime.

*Obstacle found while setting up (h1), same day.* VCVio's hybrid
(`rpow_inv_two_outcomeLawWith_le`, `VCVio/Quantum/Comp/Hybrid.lean`) compares two runtimes on
one register whose steps are single Kraus operators per result, operator by operator. At fixed
coins the two games are not close: the game with reads draws its digests from the keys, the
programmed game fixes them by the coins, so only the averages over the walk and randomizer coins
agree. Purifying those coins into a register of the runtime does not help directly: the read
projects the key at the cell, the program moves the coin's value into the hardwired cell and
discards the key, so the two Kraus operators map into different parts of the register and their
difference has weight about `2` even on states the adversary never touched. A working (h1) needs
an isometry that aligns the two (the key at the read cell with the coin register and the
hardwired cell), and that isometry depends on the cell, which depends on the path. So (h1) is a
custom simulation argument at the purified runtime (the read of a key the state does not depend
on, against programming a fresh coin), not an application of the existing hybrid. Not started.

**The custom argument for (h1) (plan, 2026-12-15).** In the purified runtime the key register
`K` starts in the uniform superposition, the sponge and read steps are controlled by (read) the
view `W over K` (diagonal in `K`), and a program step sets `W(c)` and resets `K(c)` to the uniform
superposition (`keyDiscard`, summed over its results: the channel "trace out `K(c)`, prepare
`|+⟩`"). Write `read⁺` for a read of `c` followed by a program of `c` with the value read.

1. *`read⁺` is a read* (exact). After `read⁺` the view at `c` is the value read, as after the
   read alone; from then on `K(c)` is never consulted (the view takes `W(c)`), and a later program
   of `c` resets it in both. So the two runs are related by a map of the register that keeps the
   view and commutes with every step; the outcome laws agree. Lemma: a simulation relation
   between two states with the same view and the same keys off the hardwired cells, kept by every
   step, gives equal laws.
2. *On a state decoupled at `c`, `read⁺` is a program of a fresh coin* (exact). If the state is a
   fixed point of resetting `K(c)` (`K(c)` in `|+⟩` and independent of the rest), measuring `K(c)`
   gives a uniform value independent of the rest, and `read⁺` equals programming `c` with a
   uniform value: a one-cell identity of `keyProjector` and `keyDiscard`.
3. *Decoupling by a table.* Against the purified runtime with a table `T` from the start, `K` is
   never consulted at the cells of `T`, so every state is a fixed point of resetting them (every
   step commutes with the reset at cells of `T`; the start is a fixed point). The distance to the
   purified runtime without the table is the square-root hybrid of VCVio with the Kraus weight of
   the difference, the hidden mass of `Quantum/HiddenHybrid.lean` carried to the purified runtime
   through `tabulateBeside`.
4. *The prefix.* The game splits at a request into a prefix and a continuation; the law of the
   game is `∑_p tr(E_p ρ_p)` over the prefix's leaves, `E_p` the effect of the continuation, so
   the hybrid of 3 applies to the prefix with the contractions `√E_p` as the observable
   (`rpow_inv_two_tsum_trace_conj_run_le`).
5. *One cell at a time.* A request is a sequence of single-cell steps (three per round: the
   randomizer round, then each attempt). Hybrids `H_{k,ℓ}` switch the first `k` distinct messages
   fully and the first `ℓ` cell steps of message `k + 1` from `read⁺` to programming coins (the
   walk ports; `R_0` from the randomizer coin). Adjacent hybrids differ at one cell `c`:
   * when `c` is chosen by the adversary (the `capacityKeyIn` cell of the randomizer block of `M`,
     or of an attempt block of `(M, R_0 + j)`), decouple with `T_M = {c(M)}` for each message and
     combine by Cauchy–Schwarz over `M`: `|∑_M a_M - b_M| ≤ 2 √(∑_M δ_M²)`, with
     `∑_M δ_M² ≤ N ∑_j ∑_M 4 m_j(c(M))`, the hidden mass of the `j`-th call on all `c(M)` at
     once: the cells holding `SK.prf` for the randomizer (small by the hiding of `SK.prf`), the
     attempt blocks with randomness in `[R_0, R_0 + 2^32)` for an attempt, averaged over the fresh
     `R_0` (`2^32 / 2^(8n)` per call);
   * when `c` is chosen by a fresh value (the `capacityKeyOut` and `rateKey` cells, whose
     positions follow from the uniform value of the cell before), decouple with `T_x = {x}` for
     each position and average over the position with the fixed weights of the fresh value:
     `∑_x w_x δ_x ≤ √(∑_x w_x δ_x²)`, with `w_x ≤ G / 2^512` (the fibers of the permutation)
     against a total mass of at most one per call.
   The walk coins of slot `k + 1` are unused before its request, so averaging over them gives the
   fresh value of step 2.
6. *Bad events*: a program port of the pool or of another request at one of the cells (cells of
   distinct inputs at distinct positions, as for the ideal history), and the untried attempts,
   which the programmed signer leaves alone as the reads do.

Lemma list, in order: the one-cell identity (2); the simulation relation (1); the reset
commutation and the decoupled invariant at a table (3); the purified Kraus difference bound (3);
the prefix split and the effect observable (4); the two averaging forms (5); the hybrid chain and
its numbers (5, 6).

Progress (2026-12-15). Done:

* the one-cell identity (`Quantum/KeyReset.lean`);
* the decoupled invariant at a table (`Quantum/ResetInvariant.lean`, `Quantum/TableReset.lean`);
* the prefix split with the effect observable, also against an average of continuations
  (`Quantum/PrefixHop.lean`);
* the purified Kraus difference bound and the hop between two tables (`Quantum/CellHop.lean`);
* the identity through the calls, for a `capacityKeyIn` cell (`Quantum/ReadProgram.lean`). On a
  leaf state that is reset-fixed and has the cell unset, read-then-program of the value read is
  the uniform average of programs of fresh values. The cell stays unset as long as the prefix
  never programs it (`unset_run_branch`, for prefixes calling `KeyFree` ports only).

Steps 2–4 are assembled for one `capacityKeyIn` cell in `Quantum/DigestHop.lean`
(`rpow_inv_two_evalDistMap_read_le_program`): `√P(read⁺) ≤ √(avg_v P(program v)) + 2 ∑ⱼ √(4 μⱼ)`,
where `μⱼ` is the purified hidden mass of the prefix's calls. That file sets the trivial memory
(`Memory := Unit`, as in the game) and passes the continuation explicitly.

Step 1 is done for a `capacityKeyIn` cell (`Quantum/ReadOnce.lean`). After the read, the program
of the value read acts on the leaf state as a family of "known programs": a one-cell operator on
the key beside the classical move setting the cell. Each commutes with the Kraus operators of every
`KeyFree` port, and the family is complete on the projector on the key value and the unset cell.
So a read followed by the program of the value read has the leaf weights of the read alone, when
no later call programs the cell (`leafWeight_run_read_program_eq`). With it, the hop runs from the
read alone (`rpow_inv_two_evalDistMap_read_le_program_of_keyFree`).

The `capacityKeyOut` and `rateKey` cells are done the same way (`Quantum/CellDigestHop.lean`,
on the cell-generic core `Quantum/CellFree.lean`, with `CellFree cell` for the ports that do not
program `cell`): `rpow_inv_two_evalDistMap_read_le_program_of_cellFree_capacityKeyOut` and
`_rateKey`. The `capacityKeyIn` statements use `KeyFree block`, the same ports as
`CellFree (.capacityKeyIn block)`.

Open:

* the averaging over the cells and the hybrid chain (5);
* the bad events (6).

The paired WOTS+C cases (encoding match, two linked edges, two contacts, marker with contact;
`PairedWots`, `Quantum/WinCases.lean`) are hits on disclosed values, the revealed codeword and the
frontier values, which change as the signer discloses them, so they meet the same question of an
event whose targets grow with the disclosures, plus the pairing (the classical proof's
`Proof/SmallBudget/Linear/Potential.lean`, `BadLeaf`). Their design waits on the choice above.

**The per-tail target of the hit (accepted 2026-12-14).** `TargetBad π rateDigest target`
(T3) takes one target per Msponge tail, fixed in advance. The hardwired event bound
(`eventWeight_spongeHardwiredRuntime_le`) wants an event on the register (databases, hardwired
cells, memory) that is upward closed, excludes the start, has a fresh-cell bound, and is charged
per read call and per program call. The log hit's target is keyed by address and exempts the
canonical input. A tail's head is the input's first block, which carries the parameter and the
address, so the target can be read off the head. The point is the exemption. The signing
batches program the honest cells of their requests during the run, and an honest input's output
is the target at its address, so the event must not count the honest tails. Proposal:

* a tail has no target if it is the coins' tail of a pool input (the ideal states fix it);
  otherwise its target is the coins' restricted target at the address in its head (revised
  2026-12-14: only whole ideal tails are exempt, not their prefixes, see below);
* the event is `TargetBad` of the hardwired union `hardwiredView hardwired databases`.

S4 would then show that a log hit puts the final hardwired union into the event. The final union
extends the log except for the read error. The hit input is not a pool input: it is at a
structural address and is not that address's canonical input. Its tail is not a prefix of an
honest tail: by tail injectivity where the log holds the honest path with the coins' values, and
otherwise by excluding coins where an intermediate ideal rate of a pool input truncates to a
target, a coin condition of about `R · 2^-144` like `cellsRate`. S5 would add the program cost:
a programmed honest cell has an exempt tail, but it can also complete an adversarial tail through
an honest state. That is the flip cost of §3.3 and needs its own count.

**What it blocks.** The last part of slice S4 (a win causes an event) and with it the event
probabilities of S5 and the assembly.

## 3. Worst-case versus expected cost of the signer's searches (`C_floor`)

**The problem.** The signer's two searches (the randomizer walk and the WOTS+C counter) read cells
during the game, and each read can disturb a cell the attacker has touched. The proof pays for
the total weight of these reads. The searches stop after at most `2^32` attempts each, but
typically take far fewer: `2^(h_top - b)` walk attempts and about `1719` counter attempts per
layer (`1 / Pr[sum = 340]`, `Pr ≈ 2^-10.75`; an earlier figure of 70 here was wrong).

**The options.** Charge the worst case: simple, and what PR 760 did, but it puts a floor of about
`2^-56` (PR 760's figure) on the forging probability for every attacker. Or charge the expected
number of attempts: the floor drops to around `2^-92` (the design note's estimate for the earlier
parameter set), but the hybrid has to charge an average rather than a per-run maximum, which the
classical proof does in its budget routes and which has not been tried in the quantum hybrid.

**What is written.** Nothing: the read-mass bound is missing from slice T3. The design note's
`C_floor` estimate is for an earlier parameter set.

## 4. Moving to `λ = 160`

**The problem.** The intended level is moving from `λ = 144` to `λ = 160` (branch
`sphincs-160`: `N = 20`, hypertree 20 + 5 + 5, FORS `k = 17`, WOTS+C with 40 chains and sum 375,
new signing limits). The Lean development pins the hash length: the parameter class requires
`hashBytes = 18`, and about 40 quantum modules use `λ = 144` numbers.

**The options.**

* **Re-pin to the new numbers**: change the class constraint and redo every numeric lemma and the
  two coverage certificates at `λ = 160`. Least work now; the same work again at the next change.
* **Make the numeric layer parametric in `λ`**: state the bad fractions and rates as functions of
  `hashBytes` and the parameters, and evaluate them per parameter set in a few certificate
  modules. More work now; it also gives the per-parameter count of `R` that §1.4 needs.

**What it interacts with.** §1 (the count of `R`), the coverage certificates (new rates `ρ`), and
the merge with `main`, which does not have `λ = 160` yet.

## 5. Smaller open points

* **The scaling of the `C_encoding` term.** The bound has `C_encoding · √queries`, not
  `C_encoding · √(queries · depth)`; neither the design note nor the code says why. To be checked
  when the encoding event is bounded.
* **One read length per SHAKE256 input.** The distinct-indices condition needs every SHAKE256
  input of the honest computation to be read at one length only. This is proved for the key
  derivation only; for the other derivations it holds by the way the code is written, but no
  lemma states it. It is needed once a proof relies on distinct indices for all derivations.
