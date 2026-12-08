module

public import leanSphincs.Quantum.Model
public import leanSphincs.Quantum.SpongeState
public import leanSphincs.Quantum.Rounds
public import leanSphincs.Quantum.Game
public import leanSphincs.Quantum.ParallelGame
public import leanSphincs.Quantum.Classical
public import leanSphincs.Quantum.ClassicalAdversary
public import leanSphincs.Quantum.Embedding
public import leanSphincs.Quantum.Statement
public import leanSphincs.Quantum.Decomposition
public import leanSphincs.Quantum.SpongeOracle
public import leanSphincs.Quantum.SpongeDatabase
public import leanSphincs.Quantum.SpongeCombinatorics
public import leanSphincs.Quantum.PermutationGoodness

/-!
# Quantum security of leanSphincs in the QRPM

The quantum random-permutation model (QRPM) of `quantum-security/qrpm-design.md`: slice M1, the
model, the games, the budgets and the shape of the headline statement, for leanSphincs as this
repository specifies it; and the toolkit, from slice T1 on. The classical security statements of `Statements/Security.lean` are the
reference; the quantum statement is to be proved for the same scheme, keys and limits.

**Status: no quantum security theorem is proved yet.** This slice defines what the eventual
theorems say and proves that the definitions behave as intended (the parallel game covers the
sequential one, which covers the classical adversaries of the classical game). In particular:

* `Quantum/Statement.lean` defines the proposition `QuantumStronglyUnforgeableRpm P shape`; no
  file proves it for any key `P` or any constants `shape`. There is no quantum counterpart of
  `hardwareWallet_rpm` and `bots_rpm` of `Statements/Security.lean` yet, and nothing in
  `AxiomsCheck.lean` or `StatementsCheck.lean` refers to the quantum statement.
* The theorems of this directory are about the games and the model: the embedding of adversaries
  (`Quantum/Embedding.lean`, `Quantum/ClassicalAdversary.lean`), the fidelity of a round
  (`Quantum/ParallelGame.lean`) and the agreement of the quantum oracle with the lazily sampled
  permutation on classical programs (`Quantum/Classical.lean`). None of them bounds a forging
  probability.
* The constants `C_grover`, `C_encoding`, `C_floor`, `C_capacity` are free parameters of the
  statement. The values the design note expects (§0) are targets of the later slices, not
  results.

The remaining slices (design note §5: the toolkit T1 to T4, the scheme layer S1 to S7) are what
turns the definition into theorems. A reader checking an intermediate stage should look for a
theorem whose conclusion is `QuantumStronglyUnforgeableRpm P shape` with `P` one of the two keys
and `shape` explicit numbers; until it exists, the quantum claim of the specification is not
formally established.

* `Quantum/Model.lean`: the quantum oracle of a uniformly random permutation of
  `PermutationState`, with a forward and an inverse port, each `|x, y⟩ ↦ |x, y + π^{±1} x⟩`, and
  the observed distribution of a program against it (`qrpmEvalDistMap`).
* `Quantum/SpongeState.lean`: the Keccak state as a group of bits, `SpongeState`, with the rate and
  capacity parts separated (`keccakStateEquiv`).
* `Quantum/Rounds.lean`: a round of calls of an oracle on disjoint registers, as the calls in order
  (`seqCalls`), and its run against a runtime whose steps are relabellings.
* `Quantum/Game.lean`: the SUF-CMA game of a scheme against a sequential quantum adversary in the
  QRPM, with the budgets `CallsAtMost` and `SigningRequestsAtMost`, `winProb` and
  `QuantumStronglyUnforgeable`.
* `Quantum/ParallelGame.lean`: the same game against a parallel adversary that calls the permutation
  in rounds, with the budgets `CallsAtMost`, `DepthAtMost`, `WidthAtMost` and
  `SigningRequestsAtMost`; a round is the product unitary of its calls (`run₂_challenged_round`).
* `Quantum/Embedding.lean`: a sequential adversary as a parallel adversary of width one, with the
  same winning probability (`winProb_ofSequential`), so that the parallel notion implies the
  sequential one.
* `Quantum/Classical.lean`: classical programs against the quantum oracle run as against the lazily
  sampled permutation of `Model/GameRpm.lean` (`qrpmEvalDistMap_toQuantumAt_qrpmImpl`).
* `Quantum/ClassicalAdversary.lean`: a classical adversary of the classical game is a quantum
  adversary with the same winning probability and the same budgets (`winProb_classicalAdversary`).
* `Quantum/Statement.lean`: the headline statement `QuantumStronglyUnforgeableRpm P shape`, with the
  bound `qrpmBound` in `queries`, `attacker_depth` and the constants `C_grover`, `C_encoding`,
  `C_floor`, `C_capacity`, and its consequence for the classical adversaries.

The toolkit (design note §5, T1 to T4), independent of the scheme; T1 and T2 are written:

* `Quantum/Decomposition.lean` (T1): a uniform permutation of `Rate × Capacity` as Feistel rounds
  with uniformly random keys around a uniform permutation, `spongePerm keys π`, and the exactness
  of this decomposition for every program in the QRPM (`qrpmEvalDistMap_eq_spongePerm`).
* `Quantum/SpongeOracle.lean` (T2): the three key tables of the decomposition as quantum oracle
  ports, `spongeKeySpec`, the oracle of fixed keys `spongeKeysRuntime` and the observation against
  uniformly random keys `spongeKeysEvalDistMap`.
* `Quantum/SpongeDatabase.lean` (T2): the compressed-oracle databases of the three tables,
  `SpongeDatabases`; the tails `IsTail`, the intermediate pairs and the good databases
  `GoodDatabases` of Alagic, Carolan, Majenz and Tokat (ePrint 2025/731, §5.3); the counts
  `rateCount`, `pairCount` and the good permutations `GoodPermutation`.
* `Quantum/SpongeCombinatorics.lean` (T2): monotonicity of goodness, the effect of setting one
  fresh cell of a capacity key on the tails, the bad values of such an update
  (`badCapacityKeyInValues`, `badCapacityKeyOutValues`) and their counts
  (`card_badCapacityKeyIn_le`, `card_badCapacityKeyOut_le`).
* `Quantum/PermutationGoodness.lean` (T2): a uniformly random permutation is `GoodPermutation`
  except with a small probability (`prob_not_goodPermutation_le`), by the swap argument.
-/
