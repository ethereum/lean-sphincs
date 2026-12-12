# `Proof/Rom`: security in the random-oracle model

This folder proves the random-oracle bound behind the SUF-CMA theorems of `Statements/Security.lean`:

```lean
theorem leanSphincs.standardUsers_rom  : SecurityBits standardUsersKey 143 814   -- Security.lean
theorem leanSphincs.automatedUsers_rom : SecurityBits automatedUsersKey 143 814  -- Security.lean
```

In the game of `Game.lean`, an adversary that itself makes at most `q` hash calls, in a game of at most `q + 2^70`
hash calls in all (key generation, the signer and the final verification included), forges with probability at most
`(q + 814)/2^143`: for the standard users' key at 348,900 signatures (instances below `2^20`), and for the automated
users' key at 34,845,500 signatures (all `2^28` instances). `Proof/Rpm` and `Proof/Transfer` carry this bound to the
random-permutation model and the counting modes of the statements.

`Security.lean` instantiates the generic theorems `automated_bits` and `standard_bits` of `Bound.lean`, which hold for
every `Params` with the keys' shape: hypertree height 28, FORS with 16 trees of height 10, 144-bit digests, 812 hash
calls per verification, and the signature limit.

## The argument

1. **Front end** (`FrontEnd/`). The adversary's run is read as a strategy in a Markov decision process: its state is
   the history together with a *hazard state* (`FrontEnd/State.lean`) that records what the adversary has learned
   about the hidden parts of the key, and each step draws the oracle's answer from its posterior given the history
   (`FrontEnd/World.lean`). `frontEnd` (`FrontEnd/Assembly.lean`) builds the `FrontEnd` structure of
   `FrontEnd/Interface.lean`:
   - `reduction`: the forging probability is at most the probability that the hazard state turns bad, plus
     `2(q + 2^70)/2^256` for hash collisions and `epsCtr` for a key whose `2^32` counters all fail. The steps are seed
     elimination, the seed-free game as the strategy's run in an eagerly sampled world (`FrontEnd/SeedFree/`), and
     the fact that a won run passes a bad hazard state (`FrontEnd/Forgery/`: a case analysis of the forgery through
     the hypertree, the WOTS+C chains and encoding, the FORS opening, the digest, and the strong-unforgeability case).
   - `kernel_row`: a step of each class (`StepClass`, `FrontEnd/Rows.lean`) moves the hazard state by at most the
     rates of its row (`KernelRow`). The rows are proved one per class in `FrontEnd/Rows/`, from the cell-swap lemmas
     of `FrontEnd/Swap.lean` and `FrontEnd/Swap/`: a hidden cell that the adversary has not read is uniform on the
     values its queries have not excluded.
2. **Potential** (`Potential/`). The risk-to-go `R(σ, n, k)` (`Potential/Risk.lean`) is a supersolution of the
   process on hazard states: at least one on bad states, and at least the expected risk after any step of any class
   (`supersolutionAuto`, `supersolutionStd`, `Potential/Lift.lean`). On the standard key, where the signer's scan
   selects instances by a `λ`-coin, the potential is `min(1, R + Λ)`: the cap supermartingale `Λ` of
   `Potential/Selection.lean` pays for the landed-pair counter reaching its cap.
3. **Closing** (`Potential/Closing.lean`). The Bellman bound `Mdp.badProb_le` (`Lib/Bellman.lean`), read through the
   projection to hazard states (`FrontEnd.badProb_le`), bounds the bad probability by the risk at the initial state.
   With the initial completion of `Potential/Initial.lean`, this gives `theoremC_auto` and `theoremC_std` from the
   numeric obligation `OBL` of `Potential/Obl.lean`.
4. **Load law** (`LoadLaw/`). `OBL` is a statement about the distribution of the instance loads. `check_sound`
   (`LoadLaw/Sound.lean`) proves it from any certificate that passes `check` (`LoadLaw/Defs.lean`): an exact,
   directed-rounded computation of the load law (`law_sound`), a cell domination of its atoms, and interval checks of
   the closing function. `LoadLaw/Check/` runs `check` on the two certificates in the kernel (`autoCert_ok`,
   `stdCert_ok`, by `decide +kernel` in chunks of the law and blocks of intervals), and `obl_auto`, `obl_std` conclude.

## Modules

| Folder | Lines | Content |
|---|---|---|
| `Game.lean`, `Security.lean`, `Bound.lean` | 183 | The game, the two keys, the generic theorems. |
| `FrontEnd/` (top level) | 2,692 | Hazard states, the posterior world, the strategy, step classes and rows, the assembly. |
| `FrontEnd/Rows/` | 6,909 | One kernel row per step class: hits, the chain rows, encoding, FORS leaf and pair probes, digest, sign. |
| `FrontEnd/Swap/` | 1,874 | Swapping unread outside cells and hidden table cells. |
| `FrontEnd/SeedFree/` | 666 | The seed-free game as the strategy's eager run, within budget. |
| `FrontEnd/Forgery/` | 4,685 | A won run passes a bad hazard state. |
| `Potential/` | 7,873 | Constants, padded cover functionals, the base survival `Ψ₀`, completion operators, the risk `R`, the lift, the cap, the closing. |
| `Lib/` | 1,308 | Expectations, the stochastic order and Poisson laws, Poisson tails, the Bellman bound, exponential inequalities. |
| `LoadLaw/` (top level) | 8,467 | The statement, the checker, its directed roundings, the load law and its soundness, the kernel-tuned interval checks. |
| `LoadLaw/Data/`, `LoadLaw/Check/` | 4,016 | The two certificates and their kernel checks (generated). |

## The certificates

`LoadLaw/Data/` and `LoadLaw/Check/` are generated by `formal/scripts/law/regen.py` from the JSON certificates in
`formal/scripts/law/certs/` (see `formal/README.md`); `python3 -I scripts/law/regen.py --check` verifies that the
committed files are what the generator writes. The certificates are `std_348900.json` (1,800 cells, 94 intervals,
law in 18 chunks) and `auto_34845500.json` (4,017 cells, 28 intervals, law in 27 chunks). Their modules take about
24 minutes of a full build, about 45 minutes of module time in all: 22 minutes of kernel checks of the law's chunks,
which import one another so that they build one after another; about 6 minutes of interval checks in 33 blocks
(`LoadLaw/IntervalKernel.lean`) of at most 10,000 (interval, cell) pairs and about 2.3 GB each, also one after
another and alongside the chunks; and 14 minutes to elaborate the law states.
