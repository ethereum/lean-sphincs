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

/-!
# Quantum security of leanSphincs in the QRPM

The quantum random-permutation model (QRPM) of `quantum-security/qrpm-design.md`, slice M1: the
model, the games, the budgets and the shape of the headline statement, for leanSphincs as this
repository specifies it. The classical security statements of `Statements/Security.lean` are the
reference; the quantum statement is to be proved for the same scheme, keys and limits.

* `Quantum/Model.lean`: the quantum oracle of a uniformly random permutation of `S`, with a forward
  and an inverse port, each `|x, y⟩ ↦ |x, y + π^{±1} x⟩`, and the observed distribution of a program
  against it (`qrpmEvalDistMap`).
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
* `Quantum/Embedding.lean`: a sequential adversary as a parallel adversary of width one, with the same
  winning probability (`winProb_ofSequential`), so that the parallel notion implies the sequential one.
* `Quantum/Classical.lean`: classical programs against the quantum oracle run as against the lazily
  sampled permutation of `Model/GameRpm.lean` (`qrpmEvalDistMap_toQuantumAt_qrpmImpl`).
* `Quantum/ClassicalAdversary.lean`: a classical adversary of the classical game is a quantum
  adversary with the same winning probability and the same budgets (`winProb_classicalAdversary`).
* `Quantum/Statement.lean`: the headline statement `QuantumStronglyUnforgeableRpm P shape`, with the
  bound `qrpmBound` in `queries`, `attacker_depth` and the constants `C_grover`, `C_encoding`,
  `C_floor`, `C_capacity`, and its consequence for the classical adversaries.
-/
