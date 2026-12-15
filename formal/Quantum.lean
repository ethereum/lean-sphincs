module

public import Quantum.Model
public import Quantum.SpongeState
public import Quantum.Rounds
public import Quantum.Game
public import Quantum.ParallelGame
public import Quantum.Classical
public import Quantum.ClassicalAdversary
public import Quantum.Embedding
public import Quantum.Statement
public import Quantum.Decomposition
public import Quantum.SpongeOracle
public import Quantum.SpongeDatabase
public import Quantum.SpongeCombinatorics
public import Quantum.PermutationGoodness
public import Quantum.SpongeCompressed
public import Quantum.MixedEventBound
public import Quantum.SpongeEvent
public import Quantum.HardwiredRuntime
public import Quantum.HardwiredEvent
public import Quantum.HardwiredFlipCost
public import Quantum.HardwiredAverage
public import Quantum.SpongeOutputs
public import Quantum.CapacityEvents
public import Quantum.ParallelSpec
public import Quantum.ParallelSubstitution
public import Quantum.SpongeSimulation
public import Quantum.Lockstep
public import Quantum.LockstepLift
public import Quantum.ParallelTransition
public import Quantum.ParallelEventBound
public import Quantum.ParallelEventSplit
public import Quantum.SpongeAbsorb
public import Quantum.KeccakSponge
public import Quantum.KeccakBounds
public import Quantum.KeccakSlots
public import Quantum.HonestTable
public import Quantum.HonestValues
public import Quantum.HonestDisclosure
public import Quantum.HiddenHybrid
public import Quantum.HiddenView
public import Quantum.AdaptiveView
public import Quantum.LazyAgreement
public import Quantum.CallsWithin
public import Quantum.GameSupport
public import Quantum.DomainLabel
public import Quantum.SignerSeed
public import Quantum.PathExchange
public import Quantum.CoinReplay
public import Quantum.CoinConsistency
public import Quantum.IdealCoins
public import Quantum.CoinTable
public import Quantum.CoinValues
public import Quantum.CoinLabel
public import Quantum.CoinSchedule
public import Quantum.CoinConsumers
public import Quantum.BatchAgreement
public import Quantum.GameAgreement
public import Quantum.PublicWeight
public import Quantum.IndexUniqueness
public import Quantum.HybridTables
public import Quantum.RowsWeight
public import Quantum.PurifiedHardwired
public import Quantum.RowsRestricted
public import Quantum.KeyAveraging
public import Quantum.PurifiedLazy
public import Quantum.SectorAveraging
public import Quantum.SqueezeCells
public import Quantum.GameKeyFree
public import Quantum.HonestLogCells
public import Quantum.SqueezeAveraging
public import Quantum.SqueezeHybrid
public import Quantum.PurifiedDomainLazy
public import Quantum.IdealProvenance
public import Quantum.CoinReads
public import Quantum.SlotUniqueness
public import Quantum.CellSources
public import Quantum.IdealPublic
public import Quantum.NonHeads
public import Quantum.SectorBound
public import Quantum.AdmissibleHybrid
public import Quantum.TableSources
public import Quantum.SeedQueries
public import Quantum.SeedData
public import Quantum.SeedHeads
public import Quantum.TableHeads
public import Quantum.PairSources
public import Quantum.BitAgreement
public import Quantum.BitLabel
public import Quantum.BitSchedule
public import Quantum.BitConsumers
public import Quantum.BitBatch
public import Quantum.BitGame
public import Quantum.TupleSources
public import Quantum.PoolShape
public import Quantum.DigestSlots
public import Quantum.PositionOwner
public import Quantum.DisclosureStructure
public import Quantum.HeadDigests
public import Quantum.BitSoundness
public import Quantum.HeadSources
public import Quantum.HeadBadFraction
public import Quantum.HeadAssembly
public import Quantum.HeadNumbers
public import Quantum.HybridNumbers
public import Quantum.HybridAverage
public import Quantum.SqueezeSeparation
public import Quantum.FreshReads
public import Quantum.SqueezeCellsFraction
public import Quantum.CellCollisions
public import Quantum.RateCells
public import Quantum.RateCollisions
public import Quantum.FibreFraction
public import Quantum.AdmissibleFraction
public import Quantum.CleanCoins
public import Quantum.HonestStructure
public import Quantum.CleanFraction
public import Quantum.ProfileRounds
public import Quantum.FinalView
public import Quantum.FinalAgreement
public import Quantum.HiddenTrace
public import Quantum.IdealSplit
public import Quantum.TraceCoverage
public import Quantum.ReadAgreement
public import Quantum.IdealValues
public import Quantum.TraceAnswers
public import Quantum.WinView
public import Quantum.CoinRoot
public import Quantum.WinClassification
public import Quantum.WinOutcome
public import Quantum.CoinTargets
public import Quantum.AnswerLabels
public import Quantum.WinHits
public import Quantum.WinCases
public import Quantum.CoinLabels
public import Quantum.PoolTargets
public import Quantum.LogHits
public import Quantum.TailTargets
public import Quantum.IntermediateHits
public import Quantum.IntermediateFraction
public import Quantum.OffPathTails
public import Quantum.OffPathBound
public import Quantum.OffPathMass
public import Quantum.LogHitSplit
public import Quantum.ReadErrorGame
public import Quantum.UnionTargetEvent
public import Quantum.ReadCommutator
public import Quantum.ProgramFlip
public import Quantum.LeavingWeights
public import Quantum.PairedGameAgreement
public import Quantum.PairedBitAgreement
public import Quantum.PathFlip
public import Quantum.HeadCharge
public import Quantum.TargetBadGame
public import Quantum.HeadWeight
public import Quantum.HeadSourceLabel
public import Quantum.CallsWithinAt
public import Quantum.HeadInvariant
public import Quantum.HeadSourceBound
public import Quantum.FlipCount
public import Quantum.FlipSources
public import Quantum.FlipRateKey
public import Quantum.FlipGrade
public import Quantum.FlipKappa
public import Quantum.FlipAssembly
public import Quantum.FlipGoodFraction
public import Quantum.FlipNumbers
public import Quantum.IdealAssembly
public import Quantum.DigestCoins
public import Quantum.CoverageEvent
public import Quantum.CoverageNumbers
public import Quantum.ProgrammedGame
public import Quantum.ProgrammedValues
public import Quantum.KeyReset
public import Quantum.ResetInvariant
public import Quantum.TableReset
public import Quantum.PrefixHop
public import Quantum.CellHop
public import Quantum.ReadProgram
public import Quantum.ReadOnce
public import Quantum.DigestHop
public import Quantum.CellFree
public import Quantum.CellDigestHop
public import Quantum.HiddenCells
public import Quantum.SeedStage
public import Quantum.SeedStageFraction
public import Quantum.PublicEvaluation
public import Quantum.PrfStage
public import Quantum.CellPositions
public import Quantum.LazyRandomizers
public import Quantum.RandomizerExchange
public import Quantum.HonestQueries
public import Quantum.ComputationFraction
public import Quantum.KeygenRounds
public import Quantum.RoundCounts
public import Quantum.KeygenLazy
public import Quantum.KeygenPrfFraction
public import Quantum.SeedFibers
public import Quantum.SignerCalls
public import Quantum.HitCounts
public import Quantum.PublicChains
public import Quantum.SeedExploration
public import Quantum.SeedFiberHits
public import Quantum.SeedFiberFraction
public import Quantum.SeedFiberNumbers
public import Quantum.SignerRounds
public import Quantum.HonestLazy
public import Quantum.OneOracle
public import Quantum.UnionView
public import Quantum.TraceEvents
public import Quantum.HardwiredRounds
public import Quantum.VerifierRounds
public import Quantum.VerifierReads
public import Quantum.CellOperators
public import Quantum.HardwiredReadError
public import Quantum.EmptyOutcome
public import Quantum.CoverageCertificate
public import Quantum.CoverageCount
public import Quantum.DigestLanding
public import Quantum.WalkLanding
public import Quantum.DigestExchange
public import Quantum.CoverageJensen
public import Quantum.CapacityExchange
public import Quantum.LazyDigests
public import Quantum.DigestLazyEvents
public import Quantum.DigestHitFraction
public import Quantum.DigestHiddenFraction
public import Quantum.DigestGoodFraction
public import Quantum.HitPairs
public import Quantum.HonestSources
public import Quantum.DigestEntryRounds
public import Quantum.DigestEntryCount
public import Quantum.SlotCoverage
public import Quantum.StructuralBatch
public import Quantum.HardwiredGame
public import Quantum.HonestSeededValues
public import Quantum.FixedKeysGame
public import Quantum.FixedKeysEquivalence
public import Quantum.FixedTableRuntime
public import Quantum.TableSupport
public import Quantum.HonestLogAverage
public import Quantum.GameHybrid

/-!
# Quantum security of leanSphincs in the QRPM

The quantum random-permutation model (QRPM) of `quantum-security/qrpm-design.md`: slice M1, the
model, the games, the budgets and the shape of the headline statement, for leanSphincs as this
repository specifies it; and the toolkit, from slice T1 on. The classical security statements
of `Statements/Security.lean` are the reference; the quantum statement is to be proved for the
same scheme, pruning profiles and limits.

**Status: no quantum security theorem is proved yet.** This slice defines what the eventual
theorems say and proves that the definitions behave as intended (the parallel game covers the
sequential one, which covers the classical adversaries of the classical game). In particular:

* `Quantum/Statement.lean` defines the proposition `QuantumStronglyUnforgeableRpm P shape`; no
  file proves it for any pruning profile `P` or any constants `shape`. There is no quantum
  counterpart of `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` of
  `Statements/Security.lean` yet, and nothing in `AxiomsCheck.lean` or `StatementsCheck.lean`
  refers to the quantum statement.
* The theorems of this directory are about the games and the model: the embedding of adversaries
  (`Quantum/Embedding.lean`, `Quantum/ClassicalAdversary.lean`), the fidelity of a round
  (`Quantum/ParallelGame.lean`) and the agreement of the quantum oracle with the lazily sampled
  permutation on classical programs (`Quantum/Classical.lean`). None of them bounds a forging
  probability.
* The constants `C_grover`, `C_encoding`, `C_floor`, `C_capacity` and the least work `W_min` are
  free parameters of the statement. The values the design note expects (§0) are targets of the later slices, not
  results.

The remaining slices (design note §5: the toolkit T1 to T4, the scheme layer S1 to S7) are what
turns the definition into theorems. A reader checking an intermediate stage should look for a
theorem whose conclusion is `QuantumStronglyUnforgeableRpm P shape` with `P` one of the two
pruning profiles and `shape` explicit numbers; until it exists, the quantum claim of the
specification is not formally established.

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
  `C_floor`, `C_capacity`, stated for budgets of work `queries · effective_depth ≥ W_min`. The
  least work excludes no adversary: every adversary is bounded by the bound at its budgets
  rounded up to `workRoot W_min` (`winProb_le_of_quantumStronglyUnforgeableRpm`), and it absorbs
  a floor `ε` with `ε · 2^144 ≤ C_grover² · W_min` into the `C_grover` term (`floor_absorbed`).
  Its consequences for the classical adversaries, at the rounded-up budget: in the form with
  bounds on every path (`prEvent_plainForgeryGame_le_of_quantumStronglyUnforgeableRpm`) and in
  the classical statement's counted game, mode `{direct}`
  (`advantage_le_of_quantumStronglyUnforgeableRpm`). The quantum statement keeps the kinds of
  work apart as resources (the adversary's own calls, in depth and width, and its signing
  requests), where the classical statement charges the kinds of a counting mode to one bound.

The toolkit (design note §5, T1 to T4), independent of the scheme; T1 to T4 are written:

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
* `Quantum/SpongeCompressed.lean` (T3): the three compressed oracles on one database register,
  `spongeCompressed`, and their exactness: a program against them, started empty, sees the law
  of the experiment with uniformly random keys (`evalDistMap_spongeCompressedRuntime`).
* `Quantum/MixedEventBound.lean` (T3): the square-root event bound for runtimes with quantum and
  classical ports (`rpow_inv_two_eventWeight_le_mixed`), the generic tool of the hardwired
  runtime.
* `Quantum/SpongeEvent.lean` (T3): the one-cell transition bound against the three compressed
  oracles: an upward-closed event (`UpwardClosed`) with a fresh-cell bound (`FreshCellBound`)
  has weight at most `6 queries² ε` (`eventWeight_spongeCompressedRuntime_le`).
* `Quantum/HardwiredRuntime.lean` (T3): the hardwired runtime of §3.3, `spongeHardwiredRuntime`:
  the sponge ports fixed on the hardwired cells (`spongeHardwired`), the classical read ports
  (`ReadPort`, `readPortStep`) and program ports (`ProgramPort`, `programPortStep`).
* `Quantum/HardwiredEvent.lean` (T3): the graded event bound for the hardwired runtime
  (`eventWeight_spongeHardwiredRuntime_le`): the sponge calls at the fresh-cell rate, the
  classical calls at their costs, under one square root.
* `Quantum/HardwiredFlipCost.lean` (T3): the cost of a read or program call for an event, the
  flip cost `flipCost` (`potential_readPortKraus_le`, `potential_programPortKraus_le`).
* `Quantum/HardwiredAverage.lean` (T3): the hardwired runtime computes the experiment with
  uniform keys consistent with the hardwired cells
  (`evalDistMap_spongeHardwiredReadRuntime_eq_average_consistent`).
* `Quantum/SpongeOutputs.lean` (T3): the outputs a database reaches (`TailReaches`), collisions
  (`OutputCollision`) and preimages (`ReachesOutput`) of the paper's §6.1, with the per-port
  counts of the values of a fresh cell that create one.
* `Quantum/CapacityEvents.lean` (T3): the capacity events of §3.5 as upward-closed events with
  fresh-cell bounds: `CollisionBad`, `PreimageBad` and the per-tail targets `TargetBad`
  (`freshCellBound_collisionBad`, `freshCellBound_preimageBad`, `freshCellBound_targetBad`).
* `Quantum/ParallelSpec.lean` (T4): rounds as ports of their own, `RoundPort` and `parallelSpec`,
  the parallel runtime `QuantumRuntime.parallel`, the width and depth charges `widthCharge` and
  `roundCharge`, and the exact serialization of rounds (`run_substitute_serializeRounds`).
* `Quantum/ParallelSubstitution.lean` (T4): a substitution that passes the quantum ports through
  commutes with the serialization of rounds (`run_substitute_parallelLift`).
* `Quantum/SpongeSimulation.lean` (T4): the simulation of the permutation oracle by the three key
  tables, Lemma 6.2 of the paper for the oracle part: six key calls per permutation call, with
  the same run (`run_simulate`, `qrpmEvalDistMap_eq_simulate`).
* `Quantum/Lockstep.lean` (T4): the lockstep simulation of a round of permutation calls,
  `lockstepRound`: two rounds of `rateKey` and eight rounds of the capacity keys, with the same
  run as the slot-by-slot simulation against every read runtime
  (`branch_run₂_simulate_seqCalls_eq_lockstepRound`).
* `Quantum/LockstepLift.lean` (T4): key-table programs and their budgets lifted into the
  hardwired runtimes (`run_mapLens_hardwiredParallelLens`), and the charges of `lockstepRound`
  (`lockstepCharge_le_width`, `lockstepCharge_le_depth`).
* `Quantum/ParallelTransition.lean` (T4): the parallel transition lemma: one round of `width`
  calls of a key port moves the square root of the weight of a union of one-cell events by at
  most `√(6 · width · ε_cell)`, `ε_cell` the per-cell probability of the event
  (`l2_opNorm_commutator_roundProduct_le`,
  `l2_opNorm_commutator_rateKeyRound_le`).
* `Quantum/ParallelEventBound.lean` (T4): the event bound of the hardwired runtime with rounds of
  `rateKey`, `√(6 ε_rateKey · depth · queries)` by Cauchy-Schwarz over the rounds
  (`rpow_inv_two_eventWeight_extend_parallel_le`).
* `Quantum/ParallelEventSplit.lean` (T4): the same with rounds of every key port, the rounds of
  `rateKey` charged by depth and the capacity-key calls one by one
  (`rpow_inv_two_eventWeight_extend_split_le`).

Not yet written in T4: the mass of the lockstep rounds on the hardwired cells, which belongs
with the deferred read-mass bound of §3.6.

## The scheme layer

* `Quantum/SpongeAbsorb.lean` (S1): the honest sponge on `Rate × Capacity`: absorbing blocks,
  the output, the Msponge tail `spongeTail` (the rates entering the permutation), and the link
  to the T2 tails and the T3 outputs once the databases hold the rounds (`isTail_spongeTail`,
  `tailReaches_spongeTail`).
* `Quantum/KeccakSponge.lean` (S1): Keccak-256 and SHAKE256 of the classical model over a
  permutation `π` of `KeccakState` as the honest sponge over `spongeView π` on `SpongeState`
  (`keccakReading_keccak256With`, `shakeReading_shake256With`, the `simulateQ_*` forms), the
  padded blocks of both paddings (`blocks`), the hash value of a rate (`rateDigest`, the first
  144 rate bits) and the fibers (`card_fiber_rateDigest`: `2^944` rates per hash value).
* `Quantum/KeccakBounds.lean` (S1): the T3 capacity bounds at Keccak's sizes for the 144-bit
  hash value: a uniform permutation of `SpongeState` is `GoodPermutation π 18` except with
  probability `2^-771` (`prob_not_goodPermutation_keccak`), and for `queries ≤ 2^k` a program of
  the compressed key tables ends in `CollisionBad` with weight at most `2^(3k) / 2^141`
  (`k ≤ 179`) and in `PreimageBad` or `TargetBad` with weight at most `2^(2k) / 2^141`
  (`k ≤ 119`), the hash-value terms `6 queries³ / 2^144` and `6 queries² / 2^144` dominating
  (`keccak_eventWeight_collisionBad_le`, `keccak_eventWeight_preimageBad_le`,
  `keccak_eventWeight_targetBad_le`).
* `Quantum/KeccakSlots.lean` (S1): the slot parser. The bytes of a block (`blockBytes`), the
  padded last block as the input followed by its padding (`padBlock_eq_append`) and the padding
  shape of a block, which names the input length and the padding byte (`PadShaped`,
  `padShaped_unique`); `Slot`, the hash calls of leanSphincs (a `HashDomain`, a `KeygenDomain`,
  the randomizer of a message, the digest of a randomness and a message); `slotOf pk tail`, the
  slot of a sponge tail, reading the address words back into domains (`domainOfFields`,
  `keygenDomainOfFields`) and the two address-free inputs by their padding shape; one lemma per
  honest call (`slotOf_tweakableHashInput`, `slotOf_keygenHashInput`, `slotOf_randomizerHashInput`,
  `slotOf_messageDigestInput`); and tails determine inputs (`spongeTail_blocks_injective`).
* `Quantum/HonestTable.lean` (S2): a seeded answering of the two hashes `SeededHashes`, an
  implementation of the classical model's oracles (`hashes`) and a seed, with its two answers
  (`keccakValue`, `shakeValue`) and the evaluation of a computation over them (`run`, with
  `run_*` for the scheme's primitives); the honest table `HonestTable`, a seeded answering with
  a sponge view whose hashes are the sponges over the view (`viewHashes`, `ofView`,
  `keccakValue_eq`, `shakeValue_eq`); the link to the game: the scheme over the permutation,
  simulated by any implementation answering with `π`, returns the table's evaluation
  (`simulateQ_twoHashOverPermutation`, `simulateQ_rpmScheme_generateKeys`, `_sign`, `_verify`);
  the cells of a hash call (`cell`).
* `Quantum/HonestValues.lean` (S2): what key generation and signing compute, value by value,
  over any seeded answering of the two hashes:
  the key derivation (`parameter`, `prf`), chains (`chainStart`, `chainValue`, `endpoints`), the
  counter search (`encoding`, `counterSearch`, `otsSignature`), the hypertree with the kept
  subtree, the surrogates and the spine (`treeValue`, `surrogate`, `spineValue`, `treeRoot`,
  `treePath`, `root`, `publicKey`, `secretKey`), FORS (`forsSecret`, `forsValue`, `forsKey`,
  `forsOpening`), the randomizer walk `R_0, R_0 + 1, …` (`walkStart`, `digestOutput`,
  `walkSearch`, `landing`, `randomizer`) and the signature (`layerMessage`, `layerSignature`,
  `signature`); `run_keygenFromSeed`, `run_sign`: the seeded algorithms return them. The seed
  derivations are one SHAKE256 call per key, instance or layer, read to the values' length.
* `Quantum/HonestDisclosure.lean` (S2): the positions of the honest values (`ValuePosition`,
  `valueAt`, `rootPosition`), the structural slots (`InTable`, `slotOutput`, `PayloadIn`,
  `slotPayloadFrom`, `slotInput`), the honest input, cells and target of every slot
  (`honestInput`, `honestCell`, `target`; `target_eq_valueAt_slotOutput`, `slotOf_honestCell`,
  `honestCell_injective`), the computable positions and public slots (`Known`, `Public`) and the
  disclosures of a signature (`layerSelect`, `forsDisclosed`, `layerDisclosed`, `disclosedBy`,
  `disclosures`; `signature_eq_some`, `signature_values_disclosed`).
* `Quantum/HiddenHybrid.lean` (S3): the hidden-cell hybrid of §3.4, generic part: the table
  runtime (every honest cell hardwired from the start, G3) against the programmed runtime
  (cells hardwired by program calls only, G4) on the register of the hardwired runtime; the
  Kraus weight of the difference of a call is at most `4` times the hidden mass of its input
  (`hiddenMass`, `krausWeight_le_hiddenMass`), the program calls differ by nothing, and the
  square-root hybrid `rpow_inv_two_evalDistMap_tableRuntime_le`.
* `Quantum/HiddenView.lean` (S3): the view lemma averaged over the honest table
  (`avg_queryWeight_le`): with the tables reparametrized into public data and a uniform hidden
  value, the average hidden mass of a call is `1 / |V|` plus the fraction of tables on which the
  run is not a function of the public data (`avg_hiddenMass_le_of_multiplicity`,
  `avg_hiddenMass_slots_le`); the hidden masses of families of hidden sets add up
  (`sum_hiddenMass_le`, `hiddenMass_union_le`).
* `Quantum/AdaptiveView.lean` (S3): the adaptive view lemma: hidden values
  `values : (slot : Slot) → Value slot` disclosed during the run, the register labelled by the
  disclosed coordinates; `AgreeOn`, families agreeing on the disclosed coordinates, and the
  counts along an undisclosed coordinate (`card_mul_sum_agreeOn_mem`, `sum_agreeOn_and_le`);
  `LazilySampled`, `LazilySampledOn`, the lazy-sampling property (the input of the `j`-th call
  on the states labelled `disclosed` depends on the hidden values only through their disclosed
  coordinates), and `LazilySampledFor` for a class of families of sets;
  `sum_queryWeight_adaptive_le` (and `…_of_admissible` for a class): under it, masses at states
  naming an undisclosed source whose value lies in a set not depending on it add up over the
  hidden values to `κ` times the traces; `avg_le_of_sum_le`; `hiddenSet`, `hiddenMass_eq_diagonalMass`,
  `sum_queryWeight_hiddenMass_adaptive_le`, the instance for the hidden masses of the programmed
  runtime.
* `Quantum/LazyAgreement.lean` (S3): the lazy-sampling property from the shape of the
  programs: `AgreeUntil leaving x x'`, two programs making the same operations and calls until
  two calls of leaving ports; `CallsOnly Allowed x`, programs calling only allowed ports;
  `queryWeight_eq_zero_of_supportedOn`, `queryWeight_eq_of_agreeUntil`, the weights of agreeing
  programs are equal when the leaving calls land in a set the allowed ports keep and the weight
  vanishes on; `lazilySampledOn_of_agreeUntil`; for the programmed runtime, `ProgramsTable`
  (the ports hardwiring a table's values), `programmedKraus_apply_ne_zero_underTable` (the
  hardwired cells grow under the table), `LeavesLabel`, `lazilySampledOn_programmedRuntime`.
* `Quantum/CallsWithin.lean` (S3): `CallsWithin R charged Inv S x T`, a Hoare triple on the
  support of the runtime's register: from states supported on `S`, the program makes its charged
  calls at states supported on `Inv` and stops at states supported on `T` (`mono`, `bind`);
  `queryWeight_eq_of_callsWithin`, two weights agreeing on `Inv` at the charged ports give the
  same weight; the steps of the programmed runtime on the hardwired cells
  (`querySupportedOn_programmedRuntime_step_inl`, `_inr`).
* `Quantum/GameSupport.lean` (S3): the hardwired game within the public cells. `publicCells θ D`,
  the hardwired cells of the pool inputs public at the disclosed positions `D`;
  `programmed_batchPorts`, the disclosure batch of a request programs the public cells of the
  transcript into those of the extended transcript; `publicCells_nil`, at the start only the root
  is disclosed and nothing is public (`known_rootPosition`), so the public cells are the empty
  cells. `callsWithin_hardwiredGame`: from the public cells of the empty transcript, every sponge
  or read call of the game (`spongeOrRead`, the charged ports) is made at a public state
  (`publicStates`) and the game ends at one; the fixed-register API of `CallsWithin`
  (`callsWithin_bind₂`, `callsWithin_query₂`, `callsWithin_of_callsOnly`).
* `Quantum/DomainLabel.lean` (S3): labels of the hardwired domain. `DomainWithin W W'`, every
  cell hardwired in `W` is hardwired in `W'`; the domain only grows along the programmed runtime,
  whatever values the ports write (`programmedKraus_apply_ne_zero_domainWithin`,
  `querySupportedOn_programmedRuntime_step_domain`). `lazilySampledOn_of_agreeUntil_base`: the
  agreement of the programs is only needed at disclosed sets containing a `base` inside every
  label. `lazilySampledOn_programmedRuntime_domain`: the lazy-sampling property of the programmed
  runtime for a label monotone in the domain order and containing `base` everywhere, from any
  initial state, with no table of the hidden values and no restriction on the program calls
  (`leavesLabel_of_setCell_empty`: a cell leaving the label over the empty cells leaves it).
* `Quantum/SignerSeed.lean` (S3): the signer's one-oracle computation at two seeds.
  `tableRun keccak shake x`, the computation under a split implementation, with its equations;
  `SeedAgree shake parameter seed seed'`, the SHAKE256 answers agree at the derivations of the
  two seeds; `answerPhase_seed`: the signer's answer phase is the same one-oracle computation
  at the secret key with either seed, the seed entering the signer only as the last bytes of its
  derivations' inputs (one lemma per function of the signer), `digestPhase_unseeded`, the
  digest phase does not read the seed; `answerValue_tableData`, the hardwired game's answer
  phase at the data of a table, whose secret key is unseeded, is the answer phase at the
  table's key; `listShake_honestShakes`, the list of the honest SHAKE256 calls answers an
  honest call by the table's value.
* `Quantum/PathExchange.lean` (S3): the exchange of a table's values along an adaptive path
  with coins, generically. A path rule proposes from the history of visits (kind, index, cell,
  encoding, value found) the next visit at a fresh cell with an unused index and the encoding
  of its coin (a bijection of the values); `PathRule.explore` runs it under an answer policy
  (the table's values at the cells, `tableAnswer`, or the coins at the indices, encoded,
  `coinAnswer`); `History.lookup`, the values found by cell; `PathRule.exchange`: the bijection
  of pairs (table, coins) writing the encoded coins at the cells of the table's path and the
  decoded values found at the coins' indices, with the inverse exploring under the coins
  (`explore_coinAnswer_swap`, `explore_tableAnswer_unswap`).
* `Quantum/CoinReplay.lean` (S3): the lazy replay of the honest calls with coins. The three
  kinds of cells of the decomposed permutation (`SpongeKind`, cells and values by kind, the
  keys as a table, `keysEquiv`); the index of a coin, the address fields of its query, its round
  and an occurrence number (`CoinIndex`, `Coins`); the replay of a round, an absorption, a query
  and a computation from the values of a history, proposing the first unvisited cell with the
  encoding of its coin, the coin minus the component of the state so far (`roundReplay`,
  `absorbReplay`, `queryReplay`, `compReplay`); the path of the honest calls (`honestRule`,
  fresh and with unused indices by `proposed_of_compReplay`); the exchange of a decomposed
  table with coins along it (`coinExchange`).
* `Quantum/CoinConsistency.lean` (S3): the replay under the table's own values is the honest
  computation. The states of an absorption (`absorbStates`) and the squeeze read off them
  (`squeezeStates_absorbStates`); the three cells of a round and the honest cells
  (`kindCells`, `honestCells`, at most `3 · honestRoundBound`); under a history consistent
  with the keys the replay of a round, an absorption, a query and a computation completes
  with the honest result or proposes a cell of its rounds (`compReplay_of_consistent`); the
  exploration under the keys (`honestExploration`) is consistent, complete after `maxVisits`
  steps (`honestExploration_complete`), its cells exactly the honest cells
  (`mem_cells_honestExploration_iff`), and the replay at it of a computation whose rounds'
  cells are honest cells returns the honest answer (`compReplay_honestExploration_of_subset`).
* `Quantum/IdealCoins.lean` (S3): the ideal answers of the honest calls from the coins: every
  call read off the coins at its own indices (address fields, round, occurrence of the input;
  `coinIndexOf`, `coinHashes`), the ideal history of the honest calls under them (`idealRecords`,
  `idealHistory`), clean coins (`Clean`: the explored path is the ideal history); the replay at a
  history holding the ideal records of a query returns the ideal answer when the history's cells
  are distinct, and the replay at the ideal history of the honest calls returns
  (`queryReplay_of_idealRecords`, `compReplay_of_idealRecords`, `compReplay_idealHistory`).
* `Quantum/CoinTable.lean` (S3/S7): the hardwired data of the coins' table: the ideal round
  counts are within the bound (`idealRoundCount_le_maxRounds`); the decomposed table of the
  coins (`coinTable`, the exchange's inverse direction) explores the path under the coins
  (`honestExploration_coinTable`); under clean coins its two hashes agree with the ideal answers
  on the honest queries (`viewHashes_eq_coinHashes_honest`), the keys, the pool, the SHAKE256
  calls, the disclosure schedule and the program ports agree (`keys_coinTable`,
  `honestValues_coinTable`, `honestShakes_coinTable`, `honestSeeded_coinTable`,
  `inputPorts_coinTable`), so the hardwired data of the coins' table is the ideal data read off
  the ideal answers alone (`coinData`, `tableData_coinTable`).
* `Quantum/CoinValues.lean` (S3): the honest values under the ideal answers: the names of the
  coins (`CoinName`), the rate coins a query's answer reads (`answerCoins`,
  `coinHashes_eq_of_agreeOn`, `run_coinSeeded_eq_of_agreeOn`), the static indices of the honest
  inputs (fields and occurrence by domain, `slotFields_tweakableHashInput`,
  `occurrenceOf_encoding`, `outputCoin`, `derivationCoins`, `answerCoins_tweakableHashInput`,
  `answerCoins_keygenHashInput`) and the values as functions of the coins at them
  (`hash_coinSeeded`, `encoding_coinSeeded`, `secrets_eq_of_agreeOn`).
* `Quantum/CoinLabel.lean` (S3): the labels of the coins. `positionCoins`, the coins the value
  at a position is read off (`valueAt_coinSeeded_eq_of_agreeOn`,
  `keyMessage_coinSeeded_eq_of_agreeOn`);
  `base`, the key derivation and the root (`publicKey_coinSeeded_eq_of_agreeOn`); `slotLabel`, a
  slot's own coins (`ownCoins`, every kind at every round at its fields and occurrence) and its
  payload's coins (`payloadCoins`), off which its input and its ideal ports are read
  (`slotInput_coinSeeded_eq_of_agreeOn`, `trialInput_coinSeeded_eq_of_agreeOn`,
  `idealPorts_eq_of_agreeOn`); `coinLabel`, the label of the hardwired cells, the base and the
  labels of the programmed `capacityKeyIn` cells (`cellLabel`), monotone in the domain order
  (`coinLabel_mono`), growing by the cell's label at a `capacityKeyIn` program port only
  (`coinLabel_setCell_capacityKeyIn`, `coinLabel_setCell_of_ne`), so that a program port leaves
  the label exactly when it is a `capacityKeyIn` port at a cell whose label is not disclosed
  (`leavesLabel_coinLabel_iff`); `headBlock`, the first block of an input, programmed by its first
  ideal port (`idealPorts_eq_cons`), with the input's fields and occurrence
  (`cellFields_headBlock`, `cellOccurrence_headBlock`), so that a slot's label is in the label of
  the cell its first port programs (`slotLabel_subset_cellLabel_headBlock`).
* `Quantum/CoinSchedule.lean` (S3): the disclosure schedule under the ideal answers.
  `trialCoin`, `trialCoins`, `pathCoins`, the output coins of a key's encodings at the counters
  its search tries; the counter search, the trial count, the selection of a key and the
  positions a landing discloses agree on them (`trialsFrom_coinSeeded_eq_of_agree`,
  `counterSelect_coinSeeded_eq_of_agree`, `layerSelect_coinSeeded_eq_of_agreeOn`,
  `disclosedAt_coinSeeded_eq_of_agreeOn`). `answerSignature`, the signer's answer at a landing,
  the run of the answer phase at any hashes (`run_answerPhase`), agreeing on the path's trial
  coins and the coins of the disclosed positions (`answerSignature_coinSeeded_eq_of_agreeOn`),
  and the ideal data's answer (`answerValue_coinData_eq`, `signAnswerOf_coinData`).
  `InputsCovered`, the label of every public input's head block disclosed; then the trial coins
  of a key at a disclosed message position agree (`agreeOn_trialCoins_of_covered`) and the
  positions a transcript discloses are the same under the two coins
  (`disclosedLog_coinSeeded_eq_of_covered`).
* `Quantum/CoinConsumers.lean` (S3): the consumers of the disclosed positions. The positions
  computable along a signature (`known_chain_end`, `known_path_node`, `known_spine_node`,
  `known_fors_path`); every position a landing discloses is a payload position of a slot public
  at the landing, with its coins among the slot's payload coins (`exists_public_consumer`); so
  once the public inputs at the positions the answer discloses are covered the ideal data's
  answer is the same under the two coins (`agreeOn_positionCoins_of_covered`,
  `answerSignature_coinSeeded_eq_of_covered`, `signAnswerOf_coinData_eq_of_covered`).
* `Quantum/BatchAgreement.lean` (S3): the agreement of the disclosure batches. Two lists agree
  up to the first element whose label is not disclosed (`PrefixAgree`: reflexive, closed under
  append, flat map and map, equality under full coverage); the label of an input is the label of
  its head block (`inputLabel`, `ownCoins_subset_inputLabel`); the trials of a key in order
  (`trialList`, `keyTrials_eq_trialList`) and the batch of a request agree up to the first
  uncovered input under two coins agreeing on a set containing the base
  (`prefixAgree_trialList`, `prefixAgree_batchInputs`, `prefixAgree_batchInputs_coinData`),
  and a covered batch leaves the request's answer the same
  (`signAnswerOf_coinData_eq_of_batch_covered`).
* `Quantum/GameAgreement.lean` (S3): the agreement of the ideal game under two coins. Program
  calls of two batches agreeing up to the first uncovered input agree until that input's first
  port, which leaves the label under both coins (`agreeUntil_programCalls_flatMap`); the
  signer's digest reads the same cells (`digestReads_coinData_eq`, `digestPhase_congr`); the
  hardwired challenger of the ideal data agrees from any transcript whose public inputs are
  covered (`agreeUntil_hardwiredChallenged_logRequests`), so the SUF-CMA game against it agrees
  until a program port leaves the disclosed label (`agreeUntil_hardwiredGame`), and the coins
  are lazily sampled by the label of the hardwired cells
  (`lazilySampledOn_hardwiredGame_coinData`).
* `Quantum/PublicWeight.lean` (S3): the hidden weight at the public states. The diagonal mass
  on a set of inputs is the mass on the inputs whose register state is in the support
  (`diagonalMass_inter_of_supportedOn`); under clean coins the hidden weight of the game against
  the ideal data at any hidden cells is its diagonal mass at the hidden cells not hardwired,
  restricted to the public states of the coins' table (`hiddenWeight_coinTable_eq_public`), so
  that the hidden-source step need only name sources at the public states.
* `Quantum/IndexUniqueness.lean` (S3): the uniqueness of the honest indices. Every honest
  Keccak-256 input is short or the honest long input of its domain
  (`short_or_long_of_mem_honestPool`), a domain with the address of a long domain is long
  (`LongDomain.of_hashDomainFields_eq`); under clean coins the indices of the ideal history are
  distinct (`indices_idealHistory_nodup`, `idealRecord_eq_of_index_eq`), the first record of an
  input is its head block's `capacityKeyIn` cell at round `0` (`headRecord_spec`), so two
  inputs of the pool with the same address fields and occurrence are equal
  (`eq_of_slotFields_eq_of_occurrenceOf_eq`) and two that differ have disjoint own coins
  (`ownCoins_disjoint_of_ne`).
* `Quantum/HybridTables.lean` (S3): the hiding hybrid between two table runtimes, the first
  step of the route of §7 item 6 for the squeeze cells. For two tables differing at hidden cells
  only (`HardwiredCells.DifferWithin`), the Kraus weight of the difference of the two runtimes
  at any call is at most `4` times the hidden mass of its input
  (`tableKrausWeight_le_hiddenMass`), and `√P_table ≤ √P_table' + ∑ⱼ √(4 μ j)` with the hidden
  masses measured in the run against the runtime at `table'`
  (`rpow_inv_two_evalDistMap_tableRuntime_le_tableRuntime`).
* `Quantum/RowsWeight.lean` (S3): query weights across a decomposition into rows. The weight of
  the `j`-th call of a program against a runtime is the weighted sum of its weights against the
  runtimes of a decomposition by operators resolving the identity and intertwining the steps,
  for weights that are the sums of the weights of the rows (`queryWeight_eq_sum_of_rows`); the
  weights scale with the state (`queryWeight_smul`).
* `Quantum/PurifiedHardwired.lean` (S3): the purified hardwired runtime, the table runtime with
  the databases tabulated into a uniform key triple, program calls included: the sponge ports
  read the keys through the hardwired cells over the table (`viewKeys`), the read ports project
  them (`keyProjector`), and a program call overwrites the hardwired cells and discards the key
  of its cell into the uniform superposition weighted by the decompressed-basis amplitude of
  the outcome found (`discardKey`, `keyDiscard`, `oneCell_discard_mul_basisMatrix_ofFun`);
  tabulating intertwines every step (`tableKraus_mul_tabulateBeside`), so the laws and the
  query weights of a program against the table runtime are those against the purified runtime
  (`evalDistMap_tableRuntime_eq_purifiedHardwired`,
  `queryWeight_tableRuntime_eq_purifiedHardwired`).
* `Quantum/RowsRestricted.lean` (S3): the decompositions into rows for programs calling allowed
  ports only (`CallsOnly`), with the intertwining asked at the allowed ports and the weights
  compared on positive semidefinite inputs (`simulation_of_callsOnly`,
  `evalDistMap_eq_sum_of_rows_of_callsOnly`, `queryWeight_eq_sum_of_rows_of_callsOnly`).
* `Quantum/KeyAveraging.lean` (S3): the averaging of a free key: a `capacityKeyIn` cell
  hardwired to a value summed uniformly is a random cell. In the purified hardwired runtime the
  projectors on the values of that key (`keyProj`) and their swaps (`keySwap`) intertwine the
  runtimes at the set and the free tables, started at the uniform keys restricted at the cell
  (`restrictedInit`), on programs free of the key (`KeyFree`, `CallsOnly`); summed over the
  value, the laws and the query weights (for weights `BlindTo` the key) at the set tables are
  `|Capacity|` times those at the free table (`sum_evalDistMap_tableRuntime_setCell`,
  `sum_queryWeight_tableRuntime_setCell`).
* `Quantum/PurifiedLazy.lean` (S3): the lazy-sampling property of the purified hardwired
  runtime, as that of the programmed runtime: its hardwired cells grow under the table of the
  program along every nonzero entry (`purifiedHardwiredKraus_apply_ne_zero_underTable`,
  `lazilySampledOn_purifiedHardwiredRuntime`).
* `Quantum/SectorAveraging.lean` (S3): the averaging of a free key iterated over a finset of
  cells, for weights that are diagonal masses of sets depending on the values set: the hidden
  sets lifted to the purified register (`hiddenPurified`, `hiddenMass_conj_tabulateBeside`), sets
  blind to a key (`KeyBlindAt`, `blindTo_diagonalMass`), the sector set measuring each basis state
  with the set of the keys it carries (`sectorSet`), one cell
  (`sum_queryWeight_purifiedHardwired_setCell_sector`), the generic induction over a finset
  (`setCells`, `mergeKeys`, `sum_setCells_eq_of_oneCell`) and its instances
  (`sum_evalDistMap_purifiedHardwired_setCells`, `sum_queryWeight_purifiedHardwired_setCells`).
* `Quantum/SqueezeCells.lean` (S3): the squeeze cells of the honest SHAKE256 calls off the
  coins: the slots of the squeeze rounds (`squeezeSlots`), their cells and keys (`squeezeCell`,
  the rate coin of the previous round; `squeezeKey`, the `capacityKeyIn` coin minus the
  `capacityKeyOut` coin of the previous round), the squeeze table (`squeezeTable`, a `setCells`),
  the squeeze records of the ideal history (`squeezeRecord_mem_idealHistory`), and the
  invariance of the ideal data under a change of a `capacityKeyIn` coin outside the rounds of the
  Keccak-256 pool (`setKeyIn`, `coinData_setKeyIn`).
* `Quantum/GameKeyFree.lean` (S3): the hardwired game calls only the ports of a predicate holding
  on the sponge ports, the read ports and the ports of its batches (`callsOnly_hardwiredGame`,
  through a charge of zero budget); so it is free of the key of every `capacityKeyIn` cell outside
  the cells of the Keccak-256 pool (`keccakKeyInCells`,
  `callsOnly_keyFree_hardwiredGame_coinData`).
* `Quantum/HonestLogCells.lean` (S3): under clean coins the honest log of the coins' table holds
  exactly the cells of the ideal history with the values of its records
  (`honestLog_coinKeys_cell_eq_none_iff`, `honestLog_coinKeys_capacityKeyIn_of_mem`), so it
  differs from the squeeze table within the hidden cells of the free-key route, the cells of the
  ideal history other than the squeeze cells (`squeezeHidden`,
  `differWithin_honestLog_coinTable_squeezeTable`); clean coins are separated (`Separated`:
  distinct squeeze cells, off the Keccak-256 pool's cells and slots; `separated_of_clean`), a
  condition surviving a change of the `capacityKeyIn` coin of a squeeze slot
  (`separated_setKeyIn`).
* `Quantum/SqueezeAveraging.lean` (S3): the averaging of the squeeze keys over the coins: slot by
  slot, the `capacityKeyIn` coin of a squeeze slot is summed out
  (`card_nsmul_sum_coins_eq_sum_sum_setKeyIn`), reindexed to the squeeze key, and the averaging
  of one cell applies (`sum_squeezeTableOn_eq`, generic in the quantity); fibered over the
  squeeze-slot sets (`sum_squeezeTable_eq_sum_sectorOn`): summed over the separated coins, the
  laws of the hardwired game of the ideal data at the purified hardwired runtime of the squeeze
  table are its laws at the empty table (`sum_evalDistMap_squeezeTable_eq`), and its query
  weights of sets blind to the squeeze keys are the weights of the sector sets of the squeeze
  cells (`sectorOn`, `sum_queryWeight_squeezeTable_eq`).
* `Quantum/SqueezeHybrid.lean` (S3): the free-key route assembled at the coins: query weights
  agreeing on positive semidefinite inputs agree (`queryWeight_congr_posSemidef`); the table
  runtime at the empty table is the programmed runtime (`tableKraus_emptyHardwiredCells`,
  `evalDistMap_tableRuntime_emptyHardwiredCells`); at clean coins the hybrid from the honest log
  of the coins' table to the squeeze table, its laws and hidden masses carried to the purified
  squeeze-table runtime (`idealLaw`, `squeezeHiddenWeight`, `rpow_inv_two_tableLaw_coinTable_le`);
  summed over the coins at fixed keys, inner permutation and seed, the squeeze keys averaged: the
  laws at the coins that are not clean, the laws of the game of the ideal data against the
  programmed runtime over the separated coins, and the sector weights of the purified programmed
  runtime (`sectorWeight`, `rpow_inv_two_sum_tableLaw_coinTable_le`); the sums over the
  decomposed tables as sums over the coins (`card_coins_nsmul_sum_eq_sum_coinTable`).
* `Quantum/PurifiedDomainLazy.lean` (S3): the lazy-sampling property of the purified hardwired
  runtime for a label monotone in the domain of the hardwired cells alone, with no table of the
  hidden values and no restriction on the program calls
  (`purifiedHardwiredKraus_apply_ne_zero_domainWithin`,
  `lazilySampledOn_purifiedHardwiredRuntime_domain`).
* `Quantum/IdealProvenance.lean` (S3): the records of the ideal absorption of a query are, round
  by round, the three records of the round at its slot, the state before it and its block
  (`keyInRecord`, `keyOutRecord`, `rateKeyRecord`, `mem_idealRound_iff`, `mem_idealAbsorb_iff`,
  `mem_idealRecords_iff`): every cell of the ideal history names its source coin.
* `Quantum/CoinReads.lean` (S3): the ideal answer of a query reads the rate coins of its rounds
  from the last absorbed block on only (`readStart`, `coinHashes_eq_of_rateKey_agree`); the
  honest query list and the honest slots (`honestSlots`, at most `honestRoundBound` many) do not
  change with the `capacityKeyIn` and `capacityKeyOut` coins nor with the rate coin of a slot no
  answer reads (`Unread`, `queries_coinHashes_setRateKey`, `honestSlots_setRateKey`).
* `Quantum/SlotUniqueness.lean` (S3): the indices of the ideal history depend on the honest
  query list alone (`honestIndices`, `indices_idealHistory_eq`), so their distinctness
  (`IndicesNodup`, from clean coins by `indicesNodup_of_clean`) does not change with the key
  coins nor with the rate coin of a round no answer reads; under it two honest rounds at one slot
  are one round (`round_eq_of_coinIndexOf_eq`), two honest queries with one slot's address
  fields and occurrence are one query (`query_eq_of_fields_eq`), and the rate coin of a round
  before the read rounds is read by no answer (`unread_of_lt_readStart`); the honest rounds
  (`queryRounds`, at most `honestRoundBound` many) gathered by slot (`roundsAt`,
  `sum_length_roundsAt_le`).
* `Quantum/CellSources.lean` (S3): the coin-level half of the adaptive bound of the sector
  weights: a hidden cell of the ideal history at reconstructed coins (`Reconstructed`, the
  coins with the `capacityKeyIn` coins of the squeeze slots read off the keys at the squeeze
  cells) that is neither a squeeze cell nor a head cell (`headCells`) names a source coin of its
  query whose value lies among the source values of the cell (`sourceValues`, `exists_source`);
  the source values do not change with the source coin (`sourceValues_setKeyIn`,
  `sourceValues_setKeyOut`, `sourceValues_setRateKey`) and weigh at most `sourceRate K` over all
  coin names (`sum_card_sourceValues_le`; fibres of the inner permutation larger than `K` are
  left out, so the source exists under `GoodHonestFibers`, `FiberBound`, `rateEntering`).
* `Quantum/IdealPublic.lean` (S3): the ideal game within the ideal public cells at the purified
  runtime: a sponge or read port of the purified runtime keeps the hardwired cells and a
  program port sets its cell (`querySupportedOn_purifiedHardwiredRuntime_step_inl`, `_inr`),
  the ideal public cells of a transcript (`IdealPublic`: the programmed cells are the cells of
  the ideal records of the pool inputs public after it; `idealPublic_batch`, `idealPublic_nil`),
  the game against the ideal data within them (`callsWithin_purified_hardwiredGame`), and the
  weight of a set of inputs along the game as its weight at the ideal public states
  (`queryWeight_purified_coinData_eq_public`).
* `Quantum/NonHeads.lean` (S3): the facts about the pool, the base coins and the bit labels the
  sector bound needs: every pool input is a tweakable hash input of a domain in range whose head
  block spells its fields and occurrence (`exists_tweakable_of_mem_honestPool`,
  `cellFields_headBlock_of_mem_honestPool`), the base coins are rate coins and the rate coin of
  a round before the last is none (`kind_eq_rateKey_of_mem_base`, `rateKey_notMem_base`), a
  payload bit belongs to a position in range (`exists_of_mem_payloadBits`), the non-head
  condition `GoodNonHeads` (no cell of a pool input other than its head block carries the
  parameter), and the parameter is the same at every seed (`parameter_coinSeeded_seed`).
* `Quantum/SectorBound.lean` (S3): the adaptive bound of the sector weights of the free-key
  route: at admissible coins (`Admissible`: separated, distinct indices, good fibres of the inner
  permutation bounded by `K`, the non-head condition), the sector set of a call splits into the
  inputs at a head cell (`headSet`, `headWeight`: the first blocks of the honest queries, whose
  sources lie outside the coins) and the rest at an ideal public state (`sourcedSet`,
  `sectorWeight_le_sourced_add_head`); the adaptive view lemma at the bit level at the purified
  programmed runtime, lazily sampled by the parameter-aware bit label, with the sources of
  `Quantum/CellSources.lean` taken bit by bit (`nameSources`, `nameTuples`,
  `exists_source_of_mem_sourcedSet`: a source coin is no base coin and its bits lie in the label
  of no programmed cell, by distinct indices, the non-head condition and the owners of the
  payload bits), bounds the latter summed over the coins by `sourceRate K` per coin
  (`sum_sourcedWeight_le`, `sum_sectorWeight_le`).
* `Quantum/AdmissibleHybrid.lean` (S3): the hybrid summed over the coins at the admissible
  coins: the squeeze averaging on any predicate implying separation and blind to the
  `capacityKeyIn` coins of the squeeze slots (`sum_squeezeTable_eq_sum_sectorOn_of`,
  `admissible_setKeyIn_iff`), the hybrid with the laws at the coins not clean and admissible,
  the ideal laws and the sector weights at the admissible coins
  (`rpow_inv_two_sum_tableLaw_coinTable_le_admissible`), and with the sector weights replaced by
  `N · sourceRate K · |Coins|` plus the head weights
  (`rpow_inv_two_sum_tableLaw_coinTable_le_sources`).
* `Quantum/TableSources.lean` (S3): the hybrid over the decomposed tables, the sources
  counted: `|Coins|` times the sum over the decomposed tables of the laws of the game is at
  most the laws at the pairs of a table and coins that are not clean and admissible, plus the
  laws of the ideal game at the admissible pairs, plus
  `2 √(N (|DecomposedTable| · N · sourceRate K · |Coins| + head weights))`
  (`rpow_inv_two_card_nsmul_sum_gameLaw_le`).
* `Quantum/SeedQueries.lean` (S3, towards the head cells): the honest calls at two seeds make
  the same queries up to the seed they carry: stripping the seeds (`unseedDomain`, `unseedImpl`,
  `unseedRun`) gives the same program at any two seeds for every honest computation
  (`unseedRun_honestCallsOf_seed`), the queries of the unseeded computation are the unseeded
  queries (`queries_unseedRun`, `UnseedAgree`), the ideal answers answer a derivation alike at
  any seed (`coinHashes_keygenHashInput_seed`), so the honest query lists at two seeds are equal
  once unseeded (`map_unseedDomain_queries_honestCallsOf`), and so are the honest pools
  (`honestPool_coinSeeded_seed`) and the honest SHAKE256 calls with their values
  (`honestShakes_coinSeeded_seed`).
* `Quantum/SeedData.lean` (S3, towards the head cells): the ideal data do not look at the
  seed: the two hashes of the ideal answers at two seeds agree (`agree_coinSeeded_seed`), the
  agreement carries to the disclosure schedule (`SeededHashes.Agree.valueAt`, `batchInputs`,
  `disclosedLog`, `batchPortsOf`), so the ideal data at two seeds are equal (`coinData_seed`)
  and the ideal game is the same program at every seed (`hardwiredGame_coinData_seed`).
* `Quantum/SeedHeads.lean` (S3, the seed-keyed cells): the head cells at a seed are the
  Keccak-256 head cells of the pool, the same at every seed (`keccakHeads`), and the heads of the
  seed derivations (`shakeHead`), a cell being the head of a derivation at one seed at most
  (`shakeHead_injective`, `sum_indicator_shakeHeadSet_le`); the head weights summed over the
  seeds are at most `|MasterSeed|` times the Keccak-256 head weight (`keccakHeadWeight`, left to
  the payload argument) plus one (`sum_headWeight_le`).
* `Quantum/TableHeads.lean` (S3): the hybrid over the decomposed tables with the seed-keyed
  cells averaged: the head weights over the decomposed tables are at most `|SpongeKeys|` times,
  over the inner permutations, the coins and the calls, `|MasterSeed|` times the Keccak-256 head
  weight plus one (`sum_headWeight_decomposedTable_le`,
  `rpow_inv_two_card_nsmul_sum_gameLaw_le_heads`).
* `Quantum/PairSources.lean` (S3, towards the payload-keyed head cells): the adaptive view
  lemma with sources that are single undisclosed coordinates or pairs of distinct undisclosed
  coordinates whose value pair lies in a set not depending on either
  (`sum_sum_update₂`, `card_mul_sum_agreeOn_mem₂`, `sum_agreeOn_and_le₂`,
  `sum_agreeOn_diagonalMass_le₂`, `sum_queryWeight_label_le₂`,
  `sum_queryWeight_adaptive_le₂`): a digest spread over two coins counts as
  `|G| / (|Value s₁| · |Value s₂|)`.
* `Quantum/BitAgreement.lean` (S3, towards the payload-keyed head cells): the coins as a
  family of bits (`BitSlot`, `coinBit`, `coinsBitsEquiv`), the bit slots of a set of coins
  (`bitsOf`), agreement on a set of bit slots (`AgreeBits`) and the bit window of the `i`-th
  secret read off a seed derivation (`windowBits`, `card_windowBits`,
  `secretOf_eq_of_agreeBits`): a secret read off the SHAKE256 output depends on its own 144 bits
  only, which straddle the rate blocks.
* `Quantum/BitLabel.lean` (S3): the bit labels, the bit-level refinement of the coin labels
  of `Quantum/CoinLabel.lean`: the bits of a value position (`positionBits`, a chain start or a
  FORS secret has the bits of its own window only), of a payload (`payloadBits`), of a hash slot
  (`slotBits`) and of a hardwired cell (`cellBits`, the slots of the hash domain in range whose
  fields the cell carries; `cellBitsAt parameter` only when the cell carries the parameter,
  `CarriesParameter`), the label of the hardwired cells under any cell label (`cellsLabel`,
  `coinBits`, `coinBitsAt`), with the agreement lemmas of the values, inputs and program ports
  (`valueAt_coinSeeded_eq_of_agreeBits`, `slotInput_coinSeeded_eq_of_agreeBits`,
  `idealPorts_eq_of_agreeBits`) and the label of a leaving program port
  (`leavesLabel_cellsLabel_iff`).
* `Quantum/BitSchedule.lean` (S3): the disclosure schedule under the bit labels: a signature
  is the same under two coins agreeing on the bits of its disclosed positions
  (`answerSignature_coinSeeded_eq_of_agreeBits`), and the disclosed positions of a transcript
  whose public inputs are covered are the same (`InputsCoveredBits`,
  `disclosedLog_coinSeeded_eq_of_coveredBits`).
* `Quantum/BitConsumers.lean` (S3): every disclosed position has a public consumer whose
  payload bits contain the position's bits (`exists_public_consumer_bits`), so the answer of
  the ideal data is the same under two coins agreeing on the covered bits
  (`signAnswerOf_coinData_eq_of_coveredBits`).
* `Quantum/BitBatch.lean` (S3): the batch of a request under the bit labels: the generic
  prefix agreement `PrefixAgreeOn`, the bits of an input (`inputBits`), the batch inputs of a
  request agreeing up to the first uncovered input (`prefixAgree_batchInputs_coinData_bits`)
  and the answer once the batch is covered (`signAnswerOf_coinData_eq_of_batch_coveredBits`).
* `Quantum/BitGame.lean` (S3): the SUF-CMA game against the hardwired challenger of the ideal
  data agrees under two coins agreeing on a disclosed set of bits containing the bits of the
  base, until a program port leaves the label of the hardwired cells under any cell label that
  is the bit label at the head blocks of the inputs at the key's parameter (`HeadLabel`,
  `agreeUntil_hardwiredGame_bits`); the bits of the coins are lazily sampled by the bit label
  of the hardwired cells at the purified programmed runtime (`bitsGame`,
  `lazilySampledOn_purified_coinBits`), and at a fixed assignment of the bits of the base by
  the parameter-aware label at the assignment's parameter (`bitsGameAt`, `baseParameter`,
  `lazilySampledOn_purified_coinBitsAt`).
* `Quantum/TupleSources.lean` (S3, towards the payload-keyed head cells): the adaptive view
  lemma with sources that are finite sets of undisclosed coordinates whose tuple of values lies
  in a set not depending on them (`updateOn`, `restrictOn`, `card_mul_sum_agreeOn_mem_tuple`,
  `sum_agreeOn_and_le_tuple`, `sum_queryWeight_adaptive_le_of_count`,
  `sum_queryWeight_adaptive_le_tuple`): a tuple over `S` counts as `|G| / ∏_{s ∈ S} |Value s|`;
  the restricted families (`sum_queryWeight_adaptive_le_tuple_on`): the bound over the values
  satisfying a predicate decided by the base, without a loss in the base's assignments; a sum
  over all families is bounded through its sums at the tuples of a set
  (`sum_le_of_sum_updateOn_le`); the count and tuple lemmas for a class of weights
  (`LazilySampledFor`, `sum_queryWeight_adaptive_le_tuple_of_admissible`).
* `Quantum/PoolShape.lean` (S3, towards the payload-keyed head cells): the shape of the honest
  pool: every query of the honest calls is the honest input of a structural slot of the table,
  a trial of the counter search of a reachable key, or the SHAKE256 derivation of a domain at its
  read (`PoolShape`, `poolShape_of_mem_honestCallsOf`), so the honest pool consists of the slot
  inputs and the trials alone (`poolInput_of_mem_honestPool`); the parts of the honest calls
  outside the counter searches make no trials (`PoolShapeAt False`).
* `Quantum/DigestSlots.lean` (S3, towards the payload-keyed head cells): the digest slots of a
  position of the honest table (`positionSlot`, `positionSlots`): the `digestBits` distinct bit
  slots (`outputSlot` of a hashed value, `windowSlot` of a derived secret) among the position's
  bits whose coins spell the value at the position under the ideal answers
  (`valueAt_coinSeeded_eq_ofBits`), for the positions in range (`PositionInRange`).
* `Quantum/PositionOwner.lean` (S3, towards the payload-keyed head cells): the owner of a bit
  slot (`ownerOf`: the output position of the domain its address names at the output round,
  the position whose derivation window holds it): every bit of a position in range is owned by
  it (`ownerOf_of_mem_positionBits`), so the bits of distinct positions in range are disjoint
  (`disjoint_positionBits`, `disjoint_positionSlots_positionBits`); the own bits of a slot are
  owned by nothing or its output (`ownerOf_of_mem_ownBits`), the bits of the base by nothing or
  the root (`ownerOf_of_mem_bitsOf_base`).
* `Quantum/DisclosureStructure.lean` (S3, towards the payload-keyed head cells): the structure
  of the disclosed positions of a transcript: a computable chain, tree or FORS position has a
  disclosed position of its chain, tree or FORS tree (`exists_mem_of_known_chain`,
  `exists_mem_of_known_tree`, `exists_mem_of_known_fors`), a disclosed chain position comes with
  the whole layer signature of its key, a disclosed FORS position with the whole FORS opening,
  a disclosed tree position below the top layer with the key messages of a path through its
  tree; hence a one-time leaf or FORS roots compression that is not public has the end of chain
  `0` or the root of FORS tree `0` not computable (`not_known_chainEnd_zero`,
  `not_known_forsRoot_zero`), and a computable key message is disclosed
  (`mem_disclosedLog_of_known_keyMessagePosition`).
* `Quantum/HeadDigests.lean` (S3, towards the payload-keyed head cells): the digests a head
  block carries whole (`headDigest`, payload digests `0` to `4`, read off the input by
  `headDigest_tweakableHashInput`); the first and second payload positions of a domain
  (`firstPayload`, `secondPayload`) are digests `0` and `1` of the slot's honest input
  (`headDigest_slotInput_zero`, `headDigest_slotInput_one`), the key message of a trial its
  digest `0` (`headDigest_trialInput`, `valueAt_keyMessagePosition`); both positions are in
  range, and a slot whose payload is not computable has its first or second payload position
  not computable (`not_known_firstPayload_or_secondPayload`).
* `Quantum/BitSoundness.lean` (S3, towards the payload-keyed head cells): the hidden sources of
  the head cells: at an ideal public state, an unprogrammed head cell of the pool is the head
  block of a pool input that is not public and carries the digest of a position in range that is
  not computable (`exists_payload_of_free_head`); under the non-head condition `GoodNonHeads`
  of `Quantum/NonHeads.lean` (no cell of a pool input other than its head block carries the
  parameter), the digest slots
  of a position that is not computable lie outside the bit label of the programmed cells
  (`disjoint_positionSlots_coinBitsAt`), so the head cell is keyed by `digestBits` coin slots
  outside the label that spell a digest it carries (`exists_hidden_source`).
* `Quantum/HeadSources.lean` (S3, towards the payload-keyed head cells): the adaptive bound of
  the head weights: the head sets at the Keccak-256 heads lie in the free head sets, the calls
  at an unprogrammed head cell of the pool (`freeHeadSet`, `sum_headWeight_le_free`); along the
  ideal game the free head weight is its weight at the ideal public states under the non-head
  condition (`sourcedHeadSet`, `freeHeadWeight_le_sourced`), where every call has a source: the
  digest slots of one of the at most two candidate positions of its cell (`headSources`),
  spelling one of the five digests the block carries (`headTuples`, `exists_source`,
  `sum_card_tuplesOf_le`); the tuple lemma under the lazy sampling of the bits at a fixed
  assignment of the base bounds the sourced head weights summed over the coins by the head rate
  `headRate = 10 · 2^-digestBits` per coin assignment (`sum_sourcedHeadWeight_le`), so the head
  weights summed over the seeds and the coins are at most `|MasterSeed|` times the head rate
  per coin plus the number of coins failing the non-head condition, plus one per coin
  (`sum_freeHeadWeight_le`, `sum_sum_headWeight_le`).
* `Quantum/HeadBadFraction.lean` (S3, towards the payload-keyed head cells): the count of the
  coins failing the non-head condition: a `capacityKeyIn` cell of a pool input other than its
  head block is the rate coin of the round before shifted by the round's block, a coin no
  answer reads and no base coin (`exists_resettable_of_not_goodNonHeads`,
  `rateKey_notMem_base` of `Quantum/NonHeads.lean`), and a block carries the parameter for at most
  `2^(rateBits - 8 · hashBytes)` values of that coin (`card_filter_carriesParameter_le`); a
  generic count over one coordinate of a family (`card_filter_and_mul_le_update`) and a union
  bound over the honest slots give `card_filter_not_goodNonHeads_mul_le`: the coins with
  distinct indices failing the condition are at most a `honestRoundBound / 2^(8 · hashBytes)`
  fraction (`fraction_not_goodNonHeads_le`).
* `Quantum/HeadAssembly.lean` (S3, towards the payload-keyed head cells): the head weights in
  the table-level hybrid: the honest indices are the same at every seed (`honestIndices_seed`,
  `indicesNodup_seed`), so the head weights of the admissible coins summed over the seeds are
  bounded through the free head weight at the coins with distinct indices satisfying the
  non-head condition, both conditions being the same at every seed
  (`sum_headWeight_admissible_le`), and summed over the coins through the head rate alone
  (`sum_freeHeadWeight_nodup_le`, `sum_headWeight_decomposedTable_le_headRate`): the coins
  failing the non-head condition are not admissible and are not charged per call; the hybrid
  of `Quantum/TableHeads.lean` with the head term `|MasterSeed| · headRate · |Coins| + |Coins|`
  per inner permutation and call (`rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate`,
  `rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate'`).
* `Quantum/HeadNumbers.lean` (S3, towards the payload-keyed head cells): the head term at
  Keccak's sizes: the head rate is `10 · 2^-144` (`headRate_eq`), so the hybrid carries the
  head term `|DecomposedTable| · |Coins| · N · (10 · 2^-144 + 2^-256)`
  (`rpow_inv_two_card_nsmul_sum_gameLaw_le_headNumeric`).
* `Quantum/HybridNumbers.lean` (S3): the table-level hybrid at Keccak's sizes: the source rate
  of the sector weights is at most `(K + 1) · 2^-422` (`sourceRate_le`), so the counted terms
  of the hybrid are `|DecomposedTable| · |Coins| · N² · ((K + 1) 2^-422 + 10 · 2^-144 +
  2^-256)`
  (`rpow_inv_two_card_nsmul_sum_gameLaw_le_numeric`); uncounted remain the laws at the coins
  that are not clean or not admissible and the ideal laws of the admissible coins.
* `Quantum/HybridAverage.lean` (S3): the hybrid as an average: the average game law over the
  decomposed tables is at most the average, over the decomposed tables and the coins, of the
  laws at the coins that are not clean or not admissible and of the ideal laws of the
  admissible coins, plus `2 √(N² ((K + 1) 2^-422 + 10 · 2^-144 + 2^-256))`
  (`rpow_inv_two_avg_gameLaw_le`).
* `Quantum/SqueezeSeparation.lean` (S3, towards the bad fractions): two of the three parts of
  the separation condition: a squeeze slot has the fields of a `KeygenDomain`, the first
  occurrence and a round at least one (`exists_keygenDomain_of_mem_squeezeSlots`), so no
  squeeze slot is a slot of a pool round (`separated_slots`, at every coins), and the squeeze
  cells of distinct squeeze slots are distinct unless two rate coins at the potential previous
  slots collide (`SqueezeCollides`, `squeezeCollides_of_not_injOn`), a `2^-rateBits` event per pair
  (`card_filter_rateKey_eq_mul_le`) over at most `(|KeygenDomain| · maxRounds)²` pairs
  (`card_filter_squeezeCollides_mul_le`), at most `2^-772` under the parameter admits
  (`fraction_squeezeCollides_le`); the third part (no squeeze cell is a `capacityKeyIn` cell of the
  pool) is not counted.
* `Quantum/FreshReads.lean` (S3, towards the bad fractions): a counting tool for events at the
  rate coins the honest calls read: the first `i + 1` queries of a computation depend on the
  implementation at the first `i` queries alone (`queries_take_eq_of_agree`), so a slot fresh
  at its query (`FreshAt`: a slot of the `i`-th honest query whose fields and occurrence no
  earlier query has) stays fresh when its rate coin is reset (`freshAt_setRateKey_iff`), and
  the coins at which some fresh rate coin outside the base carries the parameter are at most a
  `honestRoundBound / 2^(8 · hashBytes)` fraction (`card_filter_freshCarries_mul_le`).
* `Quantum/SqueezeCellsFraction.lean` (S3, towards the bad fractions): the third part of the
  separation condition and the fraction: the previous slot of a squeeze slot is fresh at its
  query and no base coin (`prevSlot_freshAt_of_mem_squeezeSlots`; the honest SHAKE256 calls are
  seed derivations, the key derivation at the key's domain, which reads one block), so a
  squeeze cell equal to a head block carries the parameter at a fresh coin, and one equal to
  a shifted rate coin of a pool round determines that coin, which no answer reads, at a slot
  (`NonHeadHit`, `card_filter_nonHeadHit_mul_le`, `not_cells_imp`); with the collisions, the
  coins with distinct indices that are not separated are at most a `2^-772 + honestRoundBound
  / 2^144 + honestRoundBound² / 2^1088` fraction (`fraction_not_separated_le'`), at most
  `2^-55` under the parameter admits (`fraction_not_separated_le`).
* `Quantum/CellCollisions.lean` (S3, towards the fraction of the coins that are not clean): the
  three cells of an honest round are explicit in the coins (`cells_of_mem_idealRecords`: the
  rate entering, the rate the permutation leaves at it and the round's `capacityKeyIn` coin,
  the round's `capacityKeyOut` coin), so under distinct indices an ideal history whose cells
  repeat has two distinct honest rounds with equal cells of one kind (`CellCollision`,
  `cellCollision_of_not_nodup`); equal `capacityKeyOut` coins are a `honestRoundBound² /
  2^capacityBits` event (`card_filter_keyOutCollision_mul_le`), equal rates the permutation
  leaves a `honestRoundBound² K / 2^capacityBits` event under the fibre condition
  (`card_filter_permCollision_mul_le`, by resetting the round's `capacityKeyIn` coin); the
  collisions of the rates entering are left as the event `RateCollision`
  (`card_filter_not_cellsNodup_le`). The bridge from distinct cells to clean coins is not
  written.
* `Quantum/RateCells.lean` (S3, towards the rate collisions): the rate entering round `0` is
  the query's head cell, a later round's is the rate coin of the round before shifted by the
  block (`rateEntering_zero`, `rateEntering_succ`); a derivation's head cell has its address
  fields and carries its parameter, its later blocks are zero (`cellFields_shakeHead`,
  `carriesParameter_shakeHead`, `blocksOf_inr_getD_succ`); under distinct indices two honest
  queries with one head cell are at one slot (`slot_eq_of_head_eq`), the rate coin of a later
  round of a Keccak-256 query is unread (`unread_of_succ_lt`), that of a later round of a
  derivation is fresh at its query and no base coin (`freshAt_of_succ_lt`).
* `Quantum/RateCollisions.lean` (S3, towards the fraction of the coins that are not clean): the
  collisions of the rates entering counted: a collision at a later round of a Keccak-256 query
  is at an unread coin determined by the other cell (`UnreadHit`,
  `card_filter_unreadHit_mul_le`, `honestRoundBound² / 2^rateBits`); otherwise one side is a
  later round of a derivation, whose coin is fresh at its query, and the other cell is a cell
  of a query up to it, the key derivation's head cell, or a later head cell carrying the
  parameter (`FreshHit`, `card_filter_freshHit_mul_le`, `honestRoundBound (honestRoundBound +
  1 + 2^(rateBits - 8 · hashBytes)) / 2^rateBits`); the reduction `rateCollision_imp`, the
  fraction `fraction_rateCollision_le`, and with `Quantum/CellCollisions.lean` the coins with
  distinct indices and good fibres whose ideal history repeats a cell
  (`fraction_not_cellsNodup_le`), at most `(K + 1) 2^-336 + 2^-55` at Keccak's sizes
  (`fraction_not_cellsNodup_numeric`).
* `Quantum/FibreFraction.lean` (S3, the bad fraction of the fibre condition): the inner
  permutations failing `GoodHonestFibers π seed coins K` at fixed coins: a fibre
  `{k | (π (x, k)).1 = y}` is the hit count of a non-adaptive exploration of `π`, one capacity
  per step (`fibreNext`, `rateTarget`, `hitCount_fibreNext`), so the binomial tail of
  `Quantum/HitCounts.lean` bounds the permutations with a fibre of more than `K` elements
  (`card_filter_fiber_mul_le`), and a union bound over the at most `2 honestRoundBound` honest
  rates and the `|RateBits|` targets gives `card_filter_not_goodHonestFibers_mul_le`; at
  Keccak's sizes under the parameter admits the fraction is at most `2^1177 · 2^(-575 (K + 1))`
  (`fraction_not_goodHonestFibers_le`, about `2^-548` at `K = 2`).
* `Quantum/AdmissibleFraction.lean` (S3, the counted part of the admissibility condition):
  observed laws are subprobabilities (`evalDistMap_apply_le_one`, `tableLaw_apply_le_one`,
  `idealLaw_apply_le_one`), the separation and fibre fractions summed over the decomposed
  tables and the coins (`sum_sum_not_separated_le`, `sum_sum_not_goodHonestFibers_le`), and
  the average hybrid of `Quantum/HybridAverage.lean` with the counted parts peeled off at any
  bounds on the separation and non-head rates, expressions in `honestRoundBound`
  (`separationRate`, `nonHeadRate`, `rpow_inv_two_avg_gameLaw_le_of_rates`; under the parameter
  admits `rpow_inv_two_avg_gameLaw_le_counted`), together with the non-head fraction of
  `Quantum/HeadBadFraction.lean` (`sum_sum_not_goodNonHeads_le`): the uncounted bad set is now
  `¬ (Clean ∧ IndicesNodup)`, at the price of `2^-55 + 2^1177 · 2^(-575 (K + 1)) + 2^-56` inside
  the square root.
* `Quantum/CleanCoins.lean` (S3, the bridge to clean coins): distinct indices, sequential
  occurrences (`OccurrencesSequential`: the encoding counters of an address come in the order
  `0, 1, 2, …`) and an ideal history with distinct cells give clean coins
  (`clean_of_cellsNodup`): the replay at a prefix of the ideal history stops at its next record
  (`compReplay_eq_error`), the path's step there is that record's proposal
  (`honestStep_take_idealHistory`), and the coins answer it with the record's value
  (`coinAnswer_proposal_eq`).
* `Quantum/HonestStructure.lean` (S3, the structural conditions of the bridge): under every
  choice of coins the honest indices are distinct (`indicesNodup`: two queries of the pool shape
  with the same address fields and occurrence are the same,
  `SeededHashes.eq_of_slotFields_eq_of_occurrenceOf_eq`; a trial's occurrence is its counter,
  `occurrenceOf_trialInput`, below `2^32 < maxVisits`) and their occurrences are sequential
  (`occurrencesSequential`: the encoding queries of the honest calls have ordered trials,
  `trialOrdered_honestCallsOf`, since the counter search tries `0, 1, 2, …`,
  `searchOrdered_otsSignFrom`, and no other part makes an encoding query, `PoolShapeAt False`).
* `Quantum/CleanFraction.lean` (S3, the coins that are not clean counted): the repeated-cell
  fraction summed over the decomposed tables at the rate `cellsRate`
  (`sum_sum_not_cellsNodup_le_of`), and the hybrid with `¬ (Clean ∧ IndicesNodup)` split into the
  structural conditions, the fibre condition and a repeated cell
  (`rpow_inv_two_avg_gameLaw_le_of_cells`); no coins fail the structural conditions
  (`Quantum/HonestStructure.lean`), so only the ideal law term is left: the bad set of the hiding
  step is counted completely (`rpow_inv_two_avg_gameLaw_le_ideal`,
  `rpow_inv_two_avg_gameLaw_le_ideal_counted`).
* `Quantum/ProfileRounds.lean` (S3): `honestRoundBound` evaluated at the two pruning profiles by
  the kernel (`honestRoundBound_standardUsersKey`, `2^54.43`;
  `honestRoundBound_automatedUsersKey`, `2^62.43`), the non-head and separation rates there
  (`2^-89` and `2^-88` for the standard profile, `2^-81` and `2^-80` for the automated one;
  `nonHeadRate_le_of_le`, `separationRate_le_of_le`), the hiding step's bound at each profile
  (`rpow_inv_two_avg_gameLaw_le_standardUsersKey`, `rpow_inv_two_avg_gameLaw_le_automatedUsersKey`)
  and its floor at `K = 2` (`2^-87` and `2^-79`: `floor_le_standardUsersKey`,
  `floor_le_automatedUsersKey`); with the clean coins counted, the cells rate
  (`cellsRate_le_of_le`), the bound (`rpow_inv_two_avg_gameLaw_le_ideal_…`) and the floor `2^-86`
  and `2^-78` (`countedFloor_le_…`), which the least work `W_min` absorbs
  when `C_grover² · W_min ≥ 2^58` and `2^66`. `quantum-security/analysis/rounds.py` recomputes these
  numbers when the parameters change.
* `Quantum/HiddenCells.lean` (S3): leanSphincs's hidden cells: the finite honest table and its
  decomposed form `DecomposedTable` (keys, inner permutation, seed; `decomposedTableEquiv`,
  `inv_card_mul_sum_decomposedTable`), the inner rate and hidden capacity of a one-block call
  (`innerRate`, `hiddenCapacity`, `spongeOutput_spongePerm_singleton`,
  `keysOutput_decomposedTable`), the bytes a block holds (`blockSlice`), the seed-keyed cells
  (`seedOf`, `seedCells`, `HonestTable.seedCell`, `seedCell_mem_seedCells`,
  `seedCell_injective`), the `SK.prf`-keyed cells (`prfOf`, `prfKeyCells`,
  `HonestTable.randomizerCell`) and the digest cells (`randomnessOf`, `digestCells`,
  `HonestTable.digestCell`), and the seed-level and key-level view lemmas
  (`avg_hiddenMass_seedCells_le`, `avg_hiddenMass_prfKeyCells_le`: `2^-256` per call plus the
  bad fraction, for a reparametrization hiding the seed, respectively `SK.prf`). The
  reparametrization hiding `SK.prf`, its good set and bad fraction are not yet written.
* `Quantum/SeedStage.lean` (S3): the reparametrization hiding the seed: the reachable
  derivations (`Reachable`, `HiddenDomain`: the key derivation, the surrogates, the one-time
  keys of the kept subtree, the FORS trees of the landed indices; the stage hides these alone),
  the tables with slots (`SlottedTable`, a decomposed table, a fresh rate for the key
  derivation and one per squeeze round of every other hidden derivation, `derivationBlocks`
  rounds), the exchanges of cells with slots
  (`exchangeOne`, `exchangeMany`, classical equality of cells), the rounds of a squeeze
  (`roundCapacity`, `chainState`, `chainState_iterate`), stage 0 and the block stages
  (`keyStage`, `blockStage k`: `rateKey` at the hidden capacity of the key derivation, then at
  the capacities the other derivations read in squeeze round `k`, computed from the key slot
  and the slots of the earlier rounds, moved into the slots), the split `seedReparam` with the
  seed as the hidden coordinate, the good set `GoodSeedStage` (distinct hidden positions
  `hiddenPosition θ domain k` over all derivations and rounds) and the transfer facts on it, by
  induction over the stages (`StagesInvariant`, `keysOutput_eq_keySlot`, `seedStage_otherSlot`,
  `secrets_eq_slots`, `seedStage_rateKey_of_notMem`), the invariance of hash values under
  changes of `rateKey` off the capacities their rounds read (`keccakValue_seedStage_eq`,
  `shakeValue_seedStage_eq`, the squeeze rounds included), and the view lemma at the
  reparametrization (`avg_hiddenMass_seedCells_seedReparam_le`).
* `Quantum/SeedStageFraction.lean` (S3): the bad fraction of the seed stage, over all squeeze
  rounds. The hidden positions of a table are the capacities along the chains of a uniform
  permutation `φ = spongePerm keys inner` (`hiddenPosition_eq_chain`), so the tables outside
  `GoodSeedStage` are counted as permutations: an adaptive exploration (`explore`, `HitsAt`,
  `HitsBefore`, generic over any finite `Point`) with the swap argument on each history
  (`card_hitsAt_mul_le`, `card_hitsBefore_mul_le`), the chains of the derivations in round-major
  order (`chainInput`, `chainNext`, `chainTarget`, `explore_chainNext`), a bad table's permutation
  hits at a fresh input (`hitsAt_of_hit`, `hitsBefore_of_not_good`), and the counts
  (`card_not_goodSeedStage_mul_le`, `fraction_not_goodSeedStage_le`: at most
  `n² |RateBits| / (|SpongeState| - n)` of the slotted tables are bad,
  `n = |KeygenDomain| · derivationBlocks`; `fraction_not_goodSeedStage_keccak`: `n² / 2^511` at
  Keccak's sizes for `n ≤ 2^1599`); the same count with a list of public cells explored first
  (`GoodSeedStageAgainst`, `fraction_not_goodAgainst_keccak`: no hidden position is the
  capacity a public cell's round reads, for at most `(|cells| + n)² / 2^511` of the tables),
  for the calls of key generation once their cells are listed. The charge of the
  `capacityKeyOut` and `rateKey` cells of the seed derivations and the disclosure schedule are
  not yet written.
* `Quantum/PublicEvaluation.lean` (S3): the public evaluation of the honest algorithms: the
  queries of a computation under a deterministic implementation (`queries`,
  `simulateQ_eq_of_forall_mem_queries`: implementations that agree on them agree), the
  derivations read off their inputs (`derivationOf`, the seed bytes unread), the public
  implementation of the two oracles from the public part (`publicHashes`: a SHAKE256 input that
  names a derivation is answered by its slots, one per squeeze round (`publicSlots`,
  `blocksReading`), every other input by the sponge over the staged keys; `publicRun`), the good
  queries (`GoodQuery`: a derivation input is the honest one at the table's seed, every other
  call's rounds, the squeeze rounds included, avoid the hidden positions, `NotHidden`) and the
  transfer on the good set (`publicRun_eq_run`, `publicRun_keygenFromSeed`, `publicRun_sign`);
  the public table (`publicTable`, the public implementation as a seeded answering, which
  agrees with itself at every seed, `publicTable_agree`) and the honest public key and
  signatures as its values at any seed, functions of the public part
  (`publicKey_eq_publicTable`, `signature_eq_publicTable`). The bad fraction of the good
  queries is not yet written.
* `Quantum/PrfStage.lean` (S3): the reparametrization hiding `SK.prf`, on top of the seed
  stage. The key slot is split into `P`, `SK.prf` and the rest (`keySlotSplit`,
  `slotParameter_eq_keySlotSplit`, `slotPrf_eq_keySlotSplit`), so that `SK.prf` is a coordinate
  of its own; the `capacityKeyIn` entries at the cells holding `SK.prf` (`prfCell prf suffix`,
  one per `PrfSuffix`) are exchanged with fresh uniform κ-slots (`KappaSlots`, `prfExchange`,
  unguarded since the cells are distinct) and hidden together with `SK.prf`, so that the
  positions at which the randomizer hashes read `rateKey` are functions of hidden data uniform
  and independent of the public part. `prfReparam : PrfTable ≃ PrfPublic × (HashOutput ×
  KappaSlots)` with its coordinates (`prfReparam_prf`, `prfReparam_kappa`,
  `prfReparam_capacityKeyIn_of_notMem`, …) and the key-level view lemma at it
  (`avg_hiddenMass_prfKeyCells_prfReparam_le`: `2^-256` per call plus the bad fraction, through
  `avg_hiddenMass_prod_le`, the view lemma for a hidden set depending on the first of two
  jointly uniform hidden coordinates). The lazily sampled randomizers, the per-message exchange
  of `rateKey` at the randomizer cells' positions and the comparison with the honest challenger
  are not yet written.
* `Quantum/CellPositions.lean` (S3): the count behind the lazily sampled randomizers. The
  position at which a one-block cell reads `rateKey` as a function of its `capacityKeyIn` entry
  (`positionOf`, `roundCapacity_eq_positionOf`); the fiber condition on the public tables
  (`GoodFibers π k' bound`: no cell has more than `bound` entries sending it to one position),
  which a uniform `capacityKeyOut` fails for at most `|Rate| · |Capacity| / bound!` of the
  tables (`card_not_goodFibers_mul_factorial_le`, by the union bound over the cell, the position
  and the `bound`-subsets of a fiber, each pinning `k'` at `bound` distinct rates), `2^-448` at
  Keccak's sizes with `bound = 320` (`fraction_not_goodFibers_keccak`); under it two cells
  collide for at most `|Capacity| · bound` entry pairs and a cell lands in `T` for at most
  `|T| · bound` entries (`card_collision_le`, `card_mem_le`); for the randomizer cells of two
  distinct messages, whose entries are the hidden κ-slots of their suffixes
  (`randomizerPosition_eq_positionOf`, `randomizerSuffix_injective`), the positions collide for
  at most a `bound / |CapacityBits|` fraction of the κ-slots and one lands in `T` for at most
  `|T| · bound / |CapacityBits|` (`card_kappa_collision_le`, `card_kappa_mem_le`), whatever the
  messages.
* `Quantum/LazyRandomizers.lean` (S3): the lazy challenger of the `SK.prf` stage. A Keccak-256
  input shaped as a randomizer input names its message (`randomizerOf`, its `SK.prf` bytes
  unread); the lazy implementation `lazyHashes p slots` over the public part of the stage
  answers such inputs by the randomizer slots and everything else as the seed stage's public
  implementation at zero `SK.prf` bytes (`toPublicTable`, `lazyHashesOf`, `lazyRun`,
  `lazyTable`, `lazyTable_walkOutput`); the honest algorithms read `SK.prf` in the randomizer
  only (`run_sign_updatePrf`, `keygenRest`, `run_keygenRest_updatePrf`); the transfer against a
  table whose randomizers are the slots and whose other answers to the honest queries are the
  lazy ones (`lazyTable_keys_eq`: the lazy keys are the table's with `SK.prf` zeroed;
  `lazyTable_signature_eq`: the lazy signature is the table's). The exchange of `rateKey` at
  the signed messages' positions, the query conditions relative to the signed messages and the
  game-level comparison of the two challengers are in the next module and later ones.
* `Quantum/RandomizerExchange.lean` (S3): the per-transcript exchange of the lazily sampled
  randomizers. `exchangeWithin`, the exchange of the cells of a finite set of labels with their
  slots; sponge values under keys that agree where the rounds read them
  (`spongeOutput_eq_of_keys_eq_on`, `keccakValue_eq_of_keys_eq_on`, with `capacityKeyIn` agreeing
  on the sponge tail); the randomizer cells at a state of the `SK.prf` stage (`PrfState.position`,
  `PrfState.shift`, `walkOutput_eq_rateOutput`); `randomizerExchange`, `randomizerReparam` (a
  bijection for every set of messages), `exchangedState`, `exchangedSlots`
  (`exchangedState_rateKey_of_notMem`, `rateOutput_exchangedSlots_of_mem`: the slot of a signed
  message holds its honest randomizer); the lazily good queries (`LazyGoodQuery`) and the
  transfer (`lazyHashes_exchangedState_eq_hashes`, `lazyTable_exchangedState_keys_eq`,
  `lazyTable_exchangedState_signature_eq`: the lazy keys and signatures at the exchanged state
  are the honest ones); the key-level view lemma at the composed reparametrization
  (`composedReparam`, `avg_hiddenMass_prfKeyCells_composedReparam_le`). The bad fraction of the
  lazily good queries and the game-level comparison are not yet written.
* `Quantum/HonestQueries.lean` (S3): the queries of the honest algorithms. `Shaped impl shape
  computation`, every query of a computation under a deterministic implementation has the
  shape, with its closure lemmas; `QueryShape parameter seed prf m`, the shapes of the honest
  queries (a tweakable hash at the parameter of a payload of whole digests or a digest and a
  counter, a digest call, the randomizer call of a message of `m`, a derivation of the seed at a
  domain other than the key derivation); one lemma per seeded algorithm, `shaped_keygenRest`
  (the rest of key generation after the key derivation, `queries_keygenFromSeed`) and
  `shaped_sign`; the shapes decide the parsers (`QueryShape.randomizerOf_eq_none`,
  `QueryShape.derivationOf_eq_none`, `QueryShape.derivation_cases`) and the bridges to the good
  and the lazily good queries (`goodQuery_of_queryShape`, `lazyGoodQuery_of_queryShape`): what
  remains is the bad fraction of the round conditions over the shaped inputs.
* `Quantum/ComputationFraction.lean` (S3): the chains against the rounds of a computation.
  The honest Keccak-256 calls are multi-block (the leaf hashes, `T_k`) and adaptive (every
  payload is a function of earlier answers), so the public cells of
  `Quantum/SeedStageFraction.lean` are replaced by a lazy replay: `absorbInputs`, `roundsOf`,
  `roundsList`, the rounds of a query and of a computation under a permutation
  (`roundCapacities_eq_map_absorbInputs`, `viewHashes_eq_of_agree`); `firstFresh`, the first
  round not yet explored, the same under any permutation extending the history
  (`firstFresh_eq_of_agree`), so `computationNext` is a function of the history alone;
  `honestNext`, the chains first, then the computation's rounds, every round explored after as
  many steps as there are rounds (`getElem_roundsList_mem_inputs`); the first hit is fresh by
  construction (`hitsBefore_of_mem_roundsList`, `hitsBefore_of_bad_round`: only the first blocks
  must be no staged cells, `NoStagedFirstBlockAt`); `BadKeccakRound`, `BadTable`,
  `BoundedComputations` and **`fraction_badTable_keccak`**: for a family of computations (one
  per seed) with at most `N` rounds, the tables outside the good set of the seed stage or with
  a Keccak-256 round at a hidden position are at most an `n'² / 2^511` fraction,
  `n' = chainSteps + N`. Key generation's instance (its shapes, its first blocks, its number of
  rounds) is to be supplied.
* `Quantum/KeygenRounds.lean` (S3): key generation's instance of the count. `firstBlock`,
  `getD_blocks_zero`; the address fields read off a first block
  (`fieldsOfBytes_firstBlock_tweakable`, `fieldsOfBytes_stagedCell`) and the type bytes
  (`hashDomainFields_ne_keygenDomainFields`): no first block of a tweakable hash is a staged
  cell at any parameter and seed (`firstBlock_tweakable_ne_stagedCell`); digest and randomizer
  calls differ from staged cells at their padding byte (`blockBits_padBlock_ne_of_length_lt`);
  `firstBlock_ne_stagedCell_of_queryShape`. `keygenOf`, `noStagedFirstBlockAt_keygen`,
  `keygenRounds` (the maximum number of rounds over the tables, not yet computed from the
  parameters), `boundedComputations_keygen`, **`fraction_badTable_keygen`** (`n'² / 2^511`,
  `n' = chainSteps + keygenRounds`), `goodQuery_keygen` and `publicRun_keygen_of_not_badTable`:
  on a table that is not bad, every query of key generation is good and key generation
  evaluates publicly to the honest keys.
* `Quantum/RoundCounts.lean` (S3): the number of rounds of key generation. `RoundsLE φ
  computation n` with its closure lemmas (`roundsLE_bind`, `roundsLE_sequenceFin`, …), a
  Keccak-256 call of `b` bytes making `b / 136 + 1` rounds and a derivation at most
  `derivationBlocks`; one lemma per seeded algorithm of key generation (a kept tree of height
  `z` makes at most `2^z (leafCost + 1) - 1` rounds), **`roundsLE_keygenFromSeed`**: at most
  `keygenRoundBound` rounds under any permutation; `keygenRounds_le` and
  `fraction_badTable_keygen'`: the bad fraction of key generation is at most `n'² / 2^511` with
  `n' = chainSteps + keygenRoundBound`; in numbers (`domainCount_le_reachable`: the hidden
  derivations are at most `numLayers · 2^subtreeHeight + 2^subtreeHeight · forsTrees + 2`, so
  `chainSteps ≤ 2^51`, and `keygenRoundBound ≤ 2^43`, from the parameter limits),
  **`fraction_badTable_keygen_le`**: at most `2^104 / 2^511`, with no hypothesis, and
  `fraction_not_goodSeedStage_numeric` for the seed stage alone (`2^102 / 2^511`).
* `Quantum/KeygenLazy.lean` (S3): the lazy families at the `SK.prf` stage; key generation as one.
  `find?_queries_eq_of_agree`, two implementations agreeing on the queries a predicate does not
  stop at make the same queries up to the first stopped one; `publicHashes_prfReparam_eq_hashes`,
  the public evaluation of the stage agrees with the honest table on a shaped good query whose
  rounds read no cell of `SK.prf`; `keygenPublicQueries`, `keygenPublicRounds`, the queries and
  Keccak-256 rounds of the rest of key generation under the public evaluation at the public
  part; `PrfBad θ m`, a public round at a cell of `SK.prf` or at a randomizer position of a
  message of `m`; `exists_publicRound_of_prf`, `keygenPublicQueries_eq` (the honest and the
  public runs agree up to the first round at a cell of `SK.prf`); **`lazyGoodQuery_keygen`**: on
  a table bad neither for key generation nor for the stage, every query of the rest of key
  generation is lazily good.
* `Quantum/KeygenPrfFraction.lean` (S3): the count of the stage's bad event for a lazy family.
  Generic counts over products of finite types, stated with one predicate and a pointwise
  description so that their instantiation never unfolds the concrete finite-type instances
  (`card_filter_fst_snd_le`, `card_filter_triple_mul_le`, `card_filter_equiv_eq`, …);
  `length_keygenPublicRounds_le` (the public rounds are at most `keygenRoundBound`);
  `PrfHit`, `PositionHit`, the bad event in the coordinates of `prfReparam` (`prfBad_iff`);
  `card_filter_prfHit_le` (at most `keygenRoundBound` values of `SK.prf` hit a public round),
  `card_filter_positionHit_le` (a signed message's position hits a public round capacity for at
  most a `320 · keygenRoundBound / 2^512` fraction of the κ-slots under the fiber condition),
  `card_filter_not_goodFibers_prfPublic_mul_le` (the public parts failing the fiber condition
  are at most a `2^-448` fraction); **`fraction_prfBad_le`**: the bad fraction of the stage is
  at most `keygenRoundBound / 2^256 + |m| · 320 · keygenRoundBound / 2^capacityBits + 2^-448`;
  **`fraction_keygen_not_lazyGood_le`**: with the seed stage's `2^104 / 2^511`, the fraction of
  tables at which some query of the rest of key generation is not lazily good.
* `Quantum/SeedFibers.lean` (S3): the seeds at which a digest call reads a hidden position.
* `Quantum/SignerCalls.lean` (S3): the signer's message-independent calls and their bad tables.
* `Quantum/HitCounts.lean` (S3): the binomial tail of the number of hits of an exploration.
* `Quantum/PublicChains.lean` (S3): the hidden positions as explicit chains of the public part.
* `Quantum/SeedExploration.lean` (S3): the exploration of all seeds' chains at a public part.
* `Quantum/SeedFiberHits.lean` (S3): the seed fibers as weights along it; a failing condition hits.
* `Quantum/SeedFiberFraction.lean` (S3): the violation hits counted, over the public parts.
* `Quantum/SeedFiberNumbers.lean` (S3): the seed-fiber condition fails for at most `2^-182`.
* `Quantum/SignerRounds.lean` (S3): the rounds of the honest calls, their bad fraction
  `2^178 / 2^511`.
* `Quantum/HonestLazy.lean` (S3): the honest calls as a lazy family; their bad fraction at the
  `SK.prf` stage.
* `Quantum/OneOracle.lean` (S4): the two-oracle world translated into the classification's
  one-oracle world.
* `Quantum/UnionView.lean` (S4): the union view of the databases as a total Keccak-256 answer
  function; its agreement with the honest table; its determined values are reached by tails.
* `Quantum/TraceEvents.lean` (S4): the trace conditions of the classification read as the T3
  capacity events at the union view.
* `Quantum/HardwiredRounds.lean` (S4): the hardwired cells of a set of honest inputs; the union
  view over any register agrees with the honest table on them.
* `Quantum/VerifierRounds.lean` (S4): the rounds of the verifier, at most `2^14`.
* `Quantum/VerifierReads.lean` (S4): the verifier through the read ports: a classical program
  whose leaves carry the verifier's decision at the union view of its log, with the trace
  determined; no sponge call, at most `3 · 2^14` read calls.
* `Quantum/CellOperators.lean` (T3): operators on one cell of a database (`oneCell`,
  `spongeCellOp`), their algebra, and the read of a cell as a projector in the decompressed
  basis (`readCell`) with its error `2 / |Value| - 1 / |Value|²` on the compressed cell.
* `Quantum/HardwiredReadError.lean` (S4): the read error: the states whose union view does not
  hold a program's log (`failProjector`) gain weight at most `2 / |Value|` times the trace per
  read (`tsum_potential_readPortKraus_le`); a program that only reads (`LogsReads`) ends with
  failure weight at most `n · ε` times the trace after `n` reads
  (`tsum_potential_failProjector_run_le`); the verifier's final databases hold its leaf's log
  except for weight `3 · 2^14 · 2^-511` (`tsum_potential_failProjector_verifyReads_le`).
* `Quantum/EmptyOutcome.lean` (S4): the empty read outcome weighs nothing: no port of the
  hardwired runtime creates a decompressed empty cell (`NoEmptyCell`, `noEmptyCell_run`), the
  branch of a read with the empty outcome weighs at most that cell, and the verifier's leaves
  that stopped reading have weight zero (`potential_one_verifyReads_eq_zero`).
* `Quantum/CoverageCertificate.lean` (S5): the FORS coverage rates certified by the kernel: the
  coverage probability of a pruning profile (`coverageProbability`, a binomial mean over the
  loads of the kept instances), the certificate's three parts (`binomialMean_le`: the loads below
  a cut, their common factor `(1 - p)^(N - M₀)` bounded by a partial expansion, and a geometric
  tail), and the two pruning profiles at the exact limits of `Scheme/Spec.lean`:
  `0.6198 · 2^-144` for the standard users and `1.3343 · 2^-144` for the automated users
  (`coverageProbability_standardUsersKey_le`, `coverageProbability_automatedUsersKey_le`).
* `Quantum/CoverageCount.lean` (S5): the price of the event `CoverageHit`: the disclosures of a
  stream of landings (`disclosed`), the covered landings (`Covered`, `coveredCount`) and their
  fraction (`price`); the mean price of `n` uniform independent landings is the certificate's
  binomial mean (`expectedPrice_eq_binomialMean`), and the coverage probability of a key is
  the probability of landing in the kept subtree times the mean price on its instances
  (`coverageProbability_eq_expectedPrice`).
* `Quantum/DigestLanding.lean` (S5): a uniform hash output lands uniformly: the landing of a
  digest (`digestLanding`, its index and FORS leaves) factors through the digest's three byte
  groups into bijections and reductions with equal fibers (`EqualFibers`), so every landing
  is the image of the same number of hash outputs (`equalFibers_outputLanding`) and the
  outputs whose landing the disclosures cover are the price times all outputs
  (`card_filter_covered_outputLanding`); disclosures on the kept instances embed into all
  indices (`keptDisclosures`), and a uniform stream of kept landings with a uniform output
  is covered with the coverage probability (`mean_covered_outputLanding_signatureLimit`).
* `Quantum/WalkLanding.lean` (S5): the walk of uniform attempts lands uniformly: the first
  landing of a finite stream of attempts (`walkLanding`, `walkValue`) is the signer's walk on
  the stream of its digest outputs (`walkSearch_eq`, `landing_eq`), the streams landing at a
  given kept landing are as many for every landing (`card_filter_walkValue_eq_some`), the
  failed walks disclose nothing and are padded (`disclosedSome`, `exists_equalFibers_getD`),
  so the mean price of the disclosures of `signatureLimit` walks of `digestAttemptLimit`
  uniform hash outputs each, embedded in all indices, is at most the coverage probability
  (`mean_price_signerWalks_le`).
* `Quantum/DigestExchange.lean` (S5): the table's digest cells at the signed messages' attempts
  are a uniform stream: the honest digest output of a message at a randomness is the inner
  rate of its one-block cell plus `rateKey` at the cell's position (`digestOutput_eq_rateOutput`);
  the positions of all attempts of all signed messages at a state (the parameter off the key
  slot, the root, `R_0` off the randomizer slot) do not depend on `rateKey`, so their exchange
  with fresh digest slots is a bijection for every root and every list of messages
  (`digestReparam`); on a good table (`GoodDigestTable`: distinct positions off the hidden and
  randomizer positions, cells holding not `SK.prf`, the table's root), the exchanged slot of an
  attempt holds its honest digest output (`rateOutput_exchangedDigestSlots`), so the signer's
  landings are the walks on the streams the slots hold (`honestStream_eq_of_good`), and the
  mean price of their disclosures over any set of good tables with slots is at most the
  coverage probability (`mean_price_honestLandings_le`).
* `Quantum/CoverageJensen.lean` (S5): the Jensen step on `ℝ≥0∞`, with the square root
  `x ^ (2⁻¹ : ℝ)` of the event bounds and the mean `(card Θ)⁻¹ * ∑` of the view lemmas: the
  mean of the square roots is at most the square root of the mean (`avg_rpow_inv_two_le`, by
  Hölder with the constant one), so the mean of `(a + √f)²` is at most `(a + √(mean f))²`
  (`avg_sq_add_rpow_inv_two_le`), and at a rational price whose mean is at most `bound`, the
  mean of `(a + √(c · ofReal price))²` is at most `(a + √(c · ofReal bound))²`
  (`avg_sq_add_rpow_inv_two_ofReal_le`).
* `Quantum/CapacityExchange.lean` (S5): the digest positions of the signed messages' attempts
  are fresh: the position of a digest cell is `positionOf` at `capacityKeyIn` of the cell, and
  the cells do not depend on `capacityKeyIn`, so the swap of `capacityKeyIn` at the cells with
  fresh capacity slots is a bijection for every root and injective list of messages
  (`capacityReparam`; distinct labels have distinct cells by the slot parser,
  `labelCell_injective`), under which the honest positions are `positionOf` at the exchanged
  slots (`honestDigestPosition_eq_image`); under the fiber condition the positions collide, or
  meet any set of `t` capacities computed from the exchanged state, for at most a
  `(L² + L t) · 320 / 2^capacityBits + 2^-448` fraction (`fraction_digestPositionBad_le`,
  `fraction_le_of_digestPositionBad`), and a digest cell holds `SK.prf` for at most `L / 2^256`
  (`fraction_digestPrfHit_le`), `L` the number of attempts.
* `Quantum/LazyDigests.lean` (S6): the lazy challenger with digest slots. The digest input of a
  labelled attempt (`attemptInput`, injective by the slot parser) and the attempt an input is the
  digest input of (`attemptOf`); the digest-lazy implementation answers an attempt input by the
  attempt's digest slot and everything else as the randomizer-lazy one (`digestLazyHashesOf`,
  `digestLazyHashes`, `digestLazyTable`, with its parameter, zero `SK.prf` and randomizers); the
  lazily good queries with digest slots (`DigestLazyGoodQuery`: the honest attempt inputs, the
  randomizer inputs of `m`, and the others whose rounds avoid the hidden, randomizer and digest
  positions; `digestLazyGoodQuery_of_queryShape`); at the doubly exchanged state of a good
  table the implementation agrees with the honest table on lazily good queries
  (`digestLazyHashes_exchanged_eq_hashes`), so the lazy keys and signatures are the honest ones
  (`digestLazyTable_exchanged_keys_eq`, `digestLazyTable_exchanged_signature_eq`).
* `Quantum/DigestLazyEvents.lean` (S6): the bad events of the lazy challenger with digest slots.
  A lazily good query whose rounds avoid the digest positions is lazily good with digest slots
  (`digestLazyGoodQuery_of_lazyGoodQuery`), so on a table bad neither for the family nor for
  the `SK.prf` stage the one new event is a digest position hit (`DigestPositionHit`: an honest
  round of a call other than an attempt reads at a digest position;
  `digestLazyGoodQuery_of_not_bad`). The digest-lazy run at a public part agreeing with the
  table off the `SK.prf` cells, the digest-shaped cells (`DigestShaped`) and the hidden,
  randomizer and digest positions (`AgreesOffDigest`, `digestPublicRounds`,
  `digestLazyHashes_eq_hashes_of_agree`) replays the honest run up to the first round reading a
  digest position or entering a digest-shaped cell (`stopAtDigest`, `stopRound`), so unless
  some honest round enters a digest-shaped cell (`DigestEntry`), a digest position hit is a
  public round of that capacity at the public part, or a randomizer position at it
  (`exists_digestPublicRound_of_hit`).
* `Quantum/DigestHitFraction.lean` (S6): the fraction of tables with a digest position hit. The
  capacity exchange carrying the digest slots along (`capacityReparamWith`,
  `digestCapacityReparam`, `honestDigestPosition_eq_imageWith`) and the count with a set
  computed from the exchanged state and digest slots (`DigestPositionBadWith`,
  `fraction_digestPositionBadWith_le`, `fraction_le_of_digestPositionBadWith`); the avoided set,
  the capacities of the digest-lazy public rounds and the randomizer positions read off the
  hidden κ-slots (`randomizerPositionAt`, `avoidedSet`, `card_avoidedSet_le`); the exchanged
  public part agrees with the table off the digest cells and positions
  (`agreesOffDigest_image`); and on a table good for the randomizer exchange, with digest cells
  holding not `SK.prf` and digest positions no hidden position, bad neither for the family nor
  for the stage and with no digest entry, a digest position hit is the bad event of the count
  (`digestPositionBadWith_of_digestHit`), so such tables are at most a
  `(L² + L (roundBound + |m|)) · 320 / 2^capacityBits + 2^-448` fraction
  (`fraction_digestHit_le`).
* `Quantum/DigestHiddenFraction.lean` (S6): the fraction of tables with a digest position at a
  hidden position, counted over the seed as §7.5 prescribes. On a table good for the
  randomizer exchange and not bad for the honest calls, the honest attempt inputs are
  functions of the seed-stage public part (`publicAttemptInput`,
  `honestAttemptInput_eq_public`), and an attempt input reads a hidden position for at most
  the seeds outside the good set plus `2 · chainSteps` under the seed-fiber condition on the
  explicit chains (`card_filter_attempt_hidden_le`, by `card_filter_hidden_le_public`); so the
  tables with such a position (`DigestHidden`, in the coordinates `hiddenCoordinates`) are at
  most `L` times the fraction outside the good set of the seed stage, plus
  `L · 2 · chainSteps / 2^256`, plus the `2^-182` of the public parts failing the condition
  (`fraction_digestHidden_le`).
* `Quantum/DigestGoodFraction.lean` (S6): the assembly. On a table of the good set of slice S3
  at the signed messages, the lazy challenger with digest slots computes the honest signatures
  unless a digest cell holds `SK.prf` (`DigestPrf`), a digest position is a hidden position
  (`DigestHidden`), an honest round enters a digest-shaped cell (`DigestEntry`), or the digest
  positions collide, meet a randomizer position or are read by an honest round (`DigestBad`,
  the hit with the collisions, `fraction_digestBad_le`); `notDigestGood_imp`,
  `fraction_notDigestGood_le`: the fraction of such tables is at most the sum of the four
  fractions, the digest-entry fraction a hypothesis.
* `Quantum/HitPairs.lean` (S6): two hits of an exploration. `exists_fresh_step_of_mem_inputs`,
  every explored input was fresh at the step that explored it, and `hitsBefore_of_mem_inputs`;
  `card_hitsAt_filter_mul_le`, the count of the permutations hitting at a step restricted to the
  histories satisfying a predicate; `HitsTwiceBefore` and `card_hitsTwiceBefore_mul_le`, at most
  `n² · |Perm| · bound₁ · bound₂ / (N - n)²` permutations hit twice before `n` steps;
  `hitsBefore_of_capacity_zero`, `hitsBefore_of_capacity_eq`: an explored input whose image has
  capacity `0`, or two explored inputs whose images share a capacity, hit the chain target.
* `Quantum/HonestSources.lean` (S6): the sources of the honest payloads. `L.answers`, the
  digests the Keccak-256 calls of a computation return; `LongDomain`, the WOTS+C public key and
  the FORS roots hash, and `L.longDigests`, `L.longPayload`, the honest payloads at them
  (`LongDomain.eq_of_tweakBytes_eq`, `long_eq_of_take_eq`); `L.Sourced K`, every Keccak-256
  query is a short honest input (`ShortInput`) or the honest input of a long domain whose
  payload digests are known or answered, with its closure lemmas; one lemma per seeded
  algorithm, up to `sourced_honestCallsOf`: the honest calls are sourced with nothing known in
  advance (`mem_answers_oneTimePublicKey`, `mem_answers_forsRoot`).
* `Quantum/DigestEntryRounds.lean` (S6): the rounds of a call by index (`roundFrom`,
  `absorbFrom_eq_apply_roundFrom`); `Collides` and `collides_or_prefix_of_roundFrom_eq`, two
  block lists sharing a round collide or agree up to it; the digest-shaped blocks:
  `not_digestShaped_padBlock_short`, and `digests_of_digestShaped_take`, a digest-shaped first
  block of a long input names the context segments `contextBytes₁`, `contextBytes₂` as its
  second and third payload digests; `eq_of_long_first_block_eq`,
  `not_long_short_first_block_eq`, two honest inputs sharing a first block are equal or
  impossible; `keccak_cases_honestCallsOf`, `shake_cases_honestCallsOf`,
  `shake_first_block_honestCallsOf`, the queries of the honest calls classified.
* `Quantum/DigestEntryCount.lean` (S6): the count of the digest entries by the exploration.
  The prefix agreement `exists_query_of_find?_roundsList_eq_some`; the targets `contextTarget`
  (`card_contextTarget_le`), `tailTarget` (`card_tailTarget_le`) and `entryTarget`;
  `hitsBefore_or_hitsTwiceBefore_of_entry`: a digest entry hits the entry target or twice the
  context targets before `entrySteps = chainSteps + honestRounds` steps;
  `fraction_digestEntryTable_le`, `fraction_digestEntry_slots_le`: the tables with a digest entry
  are at most a `n' (n' + 1) / 2^511 + n' · honestRounds / 2^367 + n'² / 2^286` fraction,
  `n' = entrySteps`; `fraction_notDigestGood_numeric`, the assembly of
  `Quantum/DigestGoodFraction.lean` with every term counted.
* `Quantum/SlotCoverage.lean` (S7): the honest calls cover the structural slots. At any
  answering `L`, every structural slot of the table is a Keccak-256 call of the honest calls
  with its honest payload (`mem_queries_honestCallsOf_of_inTable`: the chain, leaf and node
  slots through the root of their tree, `mem_queries_treeRoot_chain`, `_leaf`, `_node`, the
  root through key generation at the top layer and through the message of the key above
  elsewhere, `mem_queries_honestCallsOf_of_treeRoot`, with `exists_landed_path`, a reachable key
  lies on the path of a landed index; the FORS slots through the FORS roots and key of a landed
  index); and every trial of the counter search of a reachable key, `L.trialCount`,
  `L.trialInput`, is one (`mem_queries_honestCallsOf_trial`, `mem_queries_otsSignFrom`).
* `Quantum/StructuralBatch.lean` (S7): the structural disclosure batch. `keyMessagePosition`,
  the position of the value a key signs, `pathPositions`, those of the keys on the path of an
  index; `L.TrialInput D`, the trials of the reachable keys whose message position is in `D`,
  `L.PublicInput D`, the honest inputs of the public slots and the trial inputs
  (`publicInput_mono`); `L.batchInputs D D'`, the batch from the positions `D` to `D'`: the
  trials of the keys whose message position is in `D'` and not in `D`, from the bottom layer
  up, then the honest inputs of the slots public at `D'` and not at `D` in the canonical order
  of `allSlots` (`mem_allSlots_of_inTable`); `mem_batchInputs_iff`, the membership;
  `publicInput_iff_of_subset`, the inputs public at `D'` are those public at `D` and the batch;
  `mem_queries_honestCallsOf_of_mem_batchInputs`, every batch input is an honest call.
* `Quantum/HardwiredGame.lean` (S7): the SUF-CMA game against the hardwired challenger, built
  directly over the adversary of `Quantum/Game.lean`. `logRequests`, the adversary's program
  with every signing request carrying the transcript before it, the answers (`SigningAnswer`)
  carrying the digest at the signature's randomness; `keyLens`, `hardwiredPermutationCall`, a
  permutation call of the adversary simulated by the key tables at the table's inner permutation
  on the sponge ports; `HardwiredData`, the package of honest data the challenger is a program
  of (the keys, the honest Keccak-256 inputs with their values, the honest SHAKE256 calls with
  their values, the inner permutation, the disclosure batches), `tableData θ`, the package read
  off a decomposed table (`honestValues`, `honestShakes`, `unseeded`); the signer in two phases
  (`sign_eq_phases`): `digestPhase`, the randomizer, the walk and the digest, run through the
  read ports from an empty cache (`digestComputation`, `digestReads`), then `answerPhase`, the
  FORS opening and the layers, run at the package's secret key with the honest answers
  (`answerValue`; `honestAnswers`, a split implementation `splitImpl`: the Keccak-256 calls
  at the inputs of the pool by the pool's value, `poolKeccak`, the others read, the SHAKE256
  calls by the list's value at the input without its seed, `listShake`, `unseed`, `reseed`),
  the signing answer from the digest (`signAnswerOf`); `programCall`, `programCalls`, the
  program calls of a list of cells; `roundPorts`, `inputPorts`, `disclosedAt`, `disclosedOf`
  (an answer that lands discloses the key messages of its path, with its landing's positions
  when it carries a signature), `disclosedLog`, `batchPortsOf`, the disclosure batch of an
  answer at two hashes, the structural batch of `Quantum/StructuralBatch.lean` between the
  positions disclosed before and after the answer, whose inputs are in the honest pool
  (`honestPool`, `batchInputs_subset_honestPool`); `honestSeeded`, the honest
  answers alone, `disclosureTable`, the table's honest answers alone, which `batchPorts` reads
  the schedule off, so that the schedule is a function of the honest answers alone;
  `hardwiredSigningAnswer`,
  `hardwiredChallenge`, `hardwiredChallenged`, the challenger as a command substitution;
  `hardwiredGame`, with the verifier through the read ports (`verifyReads`) and the winning
  condition of the statement (`winning`); the budgets
  `isChargeBound_hardwiredGame_quantum` (six sponge calls per permutation call) and
  `isChargeBound_hardwiredGame_classical` (the signer's reads, the batches' program calls and
  the verifier's reads).
* `Quantum/HonestSeededValues.lean` (S7): the disclosure schedule at the honest answers alone.
  `honestSeeded L` answers the honest queries as `L` (`hash_honestSeeded`,
  `secrets_honestSeeded`), the derivations of the kept keys, the surrogates and the landed FORS
  keys are honest queries (`mem_queries_honestCallsOf_otsSecrets`,
  `mem_queries_treeRoot_surrogates`, `mem_queries_honestCallsOf_forsSecrets`), so every honest
  value agrees (`chainValue_honestSeeded`, `treeValue_honestSeeded`, `spineValue_honestSeeded`,
  `treeRoot_honestSeeded`, `publicKey_honestSeeded`, `forsValue_honestSeeded`,
  `keyMessage_honestSeeded`, `encoding_honestSeeded`, `trialCount_honestSeeded`,
  `slotInput_honestSeeded`, `layerSelect_honestSeeded`) and so do the batches and the disclosed
  positions (`batchInputs_honestSeeded`, `disclosedAt_honestSeeded`, `disclosedOf_honestSeeded`,
  `disclosedLog_honestSeeded`, `batchPortsOf_honestSeeded`).
* `Quantum/FixedKeysGame.lean` (S7): the fixed-keys runtime of the hardwired signature
  (`fixedKeysRuntime`: the key gates of fixed keys beside a classical register of the programmed
  cells and the memory, read ports returning the keys' values, program ports recording the
  cells) and the classical runs against it: `classicalStep`, `partialBasis`, `column`,
  `branch_run₂_classicalCall`; `DetFrom` (a program that runs with certainty from a register
  state), `detValue_stepReads`, `detValue_readEval` (a computation through the read ports
  evaluates at the keys' Keccak-256, `keccakAt`), `detFrom_programCalls`, `detFrom_digestReads`,
  `detFrom_verifyReads`.
* `Quantum/FixedKeysEquivalence.lean` (S7): `evalDistMap_hardwiredGame_eq_game`, the hardwired
  game against the fixed-keys runtime at keys consistent with the honest cells
  (`ConsistentKeys` with `honestLog`) is the game of `Quantum/Game.lean` against the decomposed
  permutation of those keys; `intertwines_hardwiredChallenged`, the invariant over the
  challenged adversary (the two runs intertwine through the column at the classical state,
  with the batches of the transcript recorded, `afterBatches`); `liftedCall`,
  `branch_run₂_liftedCall`, the adversary's simulated permutation call as the call of the
  decomposed permutation; `spongePerm_eq_of_consistent`, `keys_eq_of_consistent`,
  `signAnswerOf_tableData_eq`, the agreement of the honest values at consistent keys (the digest
  reads land as the table, `evalWithAnswerFn_digestComputation_eq`, the answer phase runs as at
  the table, `answerValue_tableData_eq`).
* `Quantum/FixedTableRuntime.lean` (S7): `fixedTableRuntime`, the runtime whose sponge and read
  ports read a table over the databases and whose program ports only record the programmed cell;
  `purifiedTableRuntime`, the same with the databases replaced by a uniform key register read
  through `overwriteKeys`; `fixedTableRuntime_step_tabulate` and `fixedKeysRuntime_step_rowB`,
  the two intertwinings (tabulating the keys, reading the key register at a triple);
  `evalDistMap_fixedTableRuntime_eq_average_consistent`, every program against the fixed-table
  runtime has the law of the uniform mixture of the fixed-keys runtimes of the keys consistent
  with the table.
* `Quantum/TableSupport.lean` (S7): `TableSupport`, the states of the hardwired register with
  empty database content at the table cells and recorded cells under the table; `tableCharge`,
  the charge that prices a program call outside the table (or with another value) at one;
  `forallQueries_tableRuntime`, the invariant that the table runtime keeps the table support
  along the programs of budget zero; `tableKraus_mul_supportProjector`, the port-wise
  agreement of the table runtime and the fixed-table runtime after the projector on the table
  support; `evalDistMap_tableRuntime_eq_fixedTable` and
  `evalDistMap_tableRuntime_eq_average_consistent`, the law of such a program against the table
  runtime equals the law against the fixed-table runtime, hence the uniform mixture of the
  fixed-keys runtimes of the keys consistent with the table.
* `Quantum/HonestLogAverage.lean` (S7): `consistentWith_iff`, consistency of a key triple with
  a table as consistency of its keys; `honestLog_tableAt`, keys consistent with the honest log
  have the same honest log; `isChargeBound_hardwiredGame_table`, the hardwired game only
  programs cells of the honest log with their values (budget `0` under `tableCharge`);
  `gameLaw` and `tableLaw`, the laws of the game and of the hardwired game against the table
  runtime at the honest log; `tableLaw_eq_average`, the latter as the uniform mixture of the
  former over the fibre `honestFibre` of the keys consistent with the honest log;
  `sum_gameLaw_eq_sum_tableLaw` and `sum_gameLaw_eq_sum_tableLaw_all`, the counting identity:
  summed over the keys, the game's law equals the hardwired game's law against the table
  runtime at the honest log.
* `Quantum/GameHybrid.lean` (S7): `programmedLaw`, the law of the hardwired game against the
  programmed runtime; `hiddenWeight`, the hidden mass of the `j`-th call of that run at a set of
  hidden cells; `rpow_inv_two_tableLaw_le`, the square-root hybrid at one table for hidden cells
  covering the honest log; `isTotalQueryBound_hardwiredGame`, the number of calls of the
  hardwired game; `rpow_inv_two_sum_tableLaw_le` and `rpow_inv_two_sum_gameLaw_le`, the hybrid
  summed over the tables by the Minkowski and Cauchy-Schwarz inequalities, with the game's law
  on the left by the counting identity.
* `Quantum/FinalView.lean` (S4, the event `H` of the idealized win): the final view lemma, the
  analogue of the adaptive view lemma for the final outcome of a run. Under the lazy-sampling
  property of the final states (`FinalLazilySampled`), the masses of final states naming an
  undisclosed hidden value in a set not depending on it add up over the hidden values to at most
  `κ` times the traces (`finalMass`, `sum_finalMass_adaptive_le_of_count`, with one source
  `sum_finalMass_adaptive_le` and with tuple sources `sum_finalMass_adaptive_le_tuple`; for one
  family of labelled states, `sum_diagonalMass_adaptive_le_of_count`, and leaf by leaf,
  `sum_tsum_diagonalMass_adaptive_le_of_count`).
* `Quantum/FinalAgreement.lean` (S4): the lazy-sampling property of the final states from the
  agreement of the runs (`run_branch_apply_self_eq_of_agreeUntil`,
  `finalLazilySampled_of_agreeUntil_base`, `finalLazilySampled_programmedRuntime_domain`), for
  the ideal game (`finalLazilySampled_hardwiredGame_coinData`) and for its outcome, the game with
  the forgery, the signing log and the verifier's read log at its leaves
  (`hardwiredGameOutcome`, `hardwiredGame_eq_bind_outcome`,
  `finalLazilySampled_hardwiredGameOutcome_coinData`).
* `Quantum/HiddenTrace.lean` (S4): the event `H` and its bound. The outcome's final states are
  lazily sampled bit by bit at the purified runtime (`finalLazilySampled_purified_outcomeBitsAt`);
  `HiddenTrace` holds when some input the verifier queries (`verifierTrace`) carries, at some
  byte offset, the value of a candidate payload position (`inputPositions`) whose digest slots
  are outside the bit label; summed over the coins its mass (`hiddenTraceMass`) is at most
  `traceCount · 2^-digestBits` per coin assignment (`sum_hiddenTraceMass_le`), and with the
  verifier's round bound at most `2^-117` (`sum_hiddenTraceMass_le_numeric`).
* `Quantum/IdealSplit.lean` (S4): the ideal law of a win at the empty cells is at most the mass
  of the final states of the game's outcome that win outside `H` (`winFreeMass`) plus the mass of
  `H` (`idealLaw_true_le`; generically, `evalDistMap_map_true_le`).
* `Quantum/TraceCoverage.lean` (S4): outside `H` the verifier's trace reaches only programmed
  honest inputs. At an ideal public state under the non-head condition, a pool input of the
  trace that is not public is in `H` (`hiddenTrace_of_not_publicInput`), so outside `H` every
  cell of its ideal records is hardwired (`cells_programmed_of_not_hiddenTrace`); the final
  states of the outcome are ideal public states (`querySupportedOn_run_branch_of_callsWithin`,
  `callsWithin_purified_hardwiredGameOutcome`, `winFreeMass_eq_public`,
  `cells_programmed_of_mem_winFreeSet`).
* `Quantum/ReadAgreement.lean` (S4): the verifier's read log agrees with the register. A read
  of the purified runtime returns the value of its cell at the state, the hardwired value at a
  hardwired cell (`querySupportedOn_purified_read`); through result-dependent supports
  (`RunsWithin`) the verifier ends with every logged cell holding that value
  (`runsWithin_verifyReads`), so a win outside `H` has its mass at ideal public states with an
  agreeing log (`winFreeMass_eq_agree`), where the verifier read the hardwired value at every
  logged cell of a pool input of its trace (`cell_eq_of_mem_winAgreeSet`). Since no read
  returns the empty outcome, the verifier ends still reading, so its log determines its trace
  (`readStates`).
* `Quantum/IdealValues.lean` (S4): the hardwired values are the ideal records' values. Every
  hardwired cell of the ideal game holds the value of an ideal port of a pool input
  (`IdealValued`, `callsWithin_purified_hardwiredGameOutcome_valued`); with distinct cells in
  the ideal history two such ports at one cell are equal (`idealPorts_eq_of_cell_eq`), so at a
  final state of a win outside `H` every cell of an ideal port of a pool input of the trace
  holds the port's value, in the register and in the read log
  (`winFreeMass_eq_valued`, `cell_eq_value_of_mem_winValuedSet`).
* `Quantum/TraceAnswers.lean` (S4): there the union view of the read log answers every pool
  input of the verifier's trace with the coin hash: a determined absorption at a log agreeing
  with the ideal records follows the ideal states (`databaseAbsorbFrom_eq_idealStates`,
  `unionKeccak_eq_coinHashes`, `unionKeccak_eq_coinHashes_of_mem_winValuedSet`).
* `Quantum/WinView.lean` (S4): the coin view `f` (`coinView`: the coin hash on the pool, the
  union view of the read log elsewhere) agrees with the union view on the verifier's trace, so
  the verification there returns the verifier's verdict and accepts the forgery
  (`verify_coinView_of_mem_winValuedSet`).
* `Quantum/CoinRoot.lean` (S4): the root at the coin view is the coins' root, with the SHAKE256
  table of the coin answers (`coinShakeTable`, `shakePrefix_coinShakeTable`,
  `root_eq_coinView_treeRoot`), by the one-oracle evaluation of any seeded hashes
  (`SeededHashes.evalWithAnswerFn_oneOracle_of_shake`).
* `Quantum/WinClassification.lean` (S4): the classical classification applies at a final state
  of a win outside `H` (`classification_of_mem_winValuedSet`): a canonical opening at the coin
  view, a tree hit, or a landed index with a WOTS+C or FORS exception.
* `Quantum/WinOutcome.lean` (S4): the classification's conclusion is a condition on the outcome
  and the coins (`ClassifiedOutcome`), so `winFreeMass` is at most the law of the classified
  outcomes (`winFreeMass_le_classified`, `winFreeMass_le_evalDistMap_classified`).
* `Quantum/CoinTargets.lean` (S4): an honest computation querying only honest calls evaluates at
  the coin view to the coins' value (`evalWithAnswerFn_coinView_simulateQ`); instances for the
  canonical messages, the canonical FORS key and the tree roots.
* `Quantum/AnswerLabels.lean` (S4): canonical graph labels read off an answer function,
  consistent with it and carrying the surrogates at the boundary (`graphLabels`).
* `Quantum/WinHits.lean` (S4): with those labels, tree hits, FORS exceptions, leaf output and
  forward chain matches are target hits in the verifier's trace (`answerTargets`).
* `Quantum/WinCases.lean` (S4): a classified outcome is a target hit, the canonical opening, or
  a paired WOTS+C case (`classifiedOutcome_cases`).
* `Quantum/CoinLabels.lean` (S4): under the labels of the coin hash, the canonical input of a
  pool-active position (active, and of a landed index if in FORS) is the honest input of its slot
  (`answerInput_eq_slotInput`), and its label the value at the slot's output.
* `Quantum/PoolTargets.lean` (S4): the targets restricted to the pool-active positions are the
  same at the coin view of every read log (`poolTargets_coinView`), and a classified outcome is a
  hit on these coin-fixed targets, the canonical opening, or a paired WOTS+C case
  (`classifiedOutcome_cases_pool`).
* `Quantum/LogHits.lean` (S4): on the verifier's trace the coin view is the union view of the
  log, so a win outside `H` is a hit on the coins' targets read off the read log (`LogHit`), the
  canonical opening, or a paired WOTS+C case (`winFreeMass_le_evalDistMap_logCase`).
* `Quantum/TailTargets.lean` (S4): the coins' per-tail target (`coinTailTarget`: the restricted
  target at the address of the tail's head, none on an ideal tail of a pool input); a hit is no
  pool input (`not_mem_honestPool_of_mem_targets`), so its tail is no honest tail where the read
  log steps along the ideal path, and the hit puts the read log, and any databases it extends,
  into `TargetBad` (`mem_targetBad_of_logHit_of_stepsIdeal`); a proper prefix of an honest tail
  reaching its target along the ideal path is a coin condition (`intermediateHit_of_honestTail`).
* `Quantum/IntermediateHits.lean` (S4, for S5): that coin condition is a collision of a rate coin no
  answer reads with the query's hash value (`intermediateCollision_of_intermediateHit`), at most
  a `honestRoundBound · 2^-144` fraction of the coins with distinct indices
  (`fraction_intermediateCollision_le`).
* `Quantum/IntermediateFraction.lean` (S4): the coins with an intermediate hit are at most a
  `honestRoundBound · 2^-144 ≤ 2^-56` fraction (`fraction_intermediateHit_le`), and the hiding
  step's bound keeps the ideal laws only at the admissible coins without an intermediate
  collision (`rpow_inv_two_avg_gameLaw_le_ideal_intermediate_counted`).
* `Quantum/OffPathTails.lean` (S4): a log hit puts every database the read log extends into
  `TargetBad`, or the read log leaves the ideal path of a pool input before its last round and
  holds a capacity key in at its next ideal rate plus the next block, an unread rate coin; that
  sum is an entry of the hit's tail (`OffPath`, `mem_targetBad_or_offPath_of_logHit`).
* `Quantum/OffPathBound.lean` (S4): at a final state of a win outside `H` with ideal values and an
  agreeing read log, under distinct cells, the pool input an `OffPath` log leaves is not public
  (`not_publicInput_of_offPath`), and under the non-head condition the rate coin of a round
  before the last of a pool input that is not public lies outside the bit label of the hardwired
  cells (`disjoint_nameBits_rateKey_coinBitsAt`).
* `Quantum/OffPathMass.lean` (S4): the mass of those final states whose read log is `OffPath` for
  an input of the verifier's trace, summed over the coins, is at most
  `|CoinSlot| · verifyRoundBound · 2^-rateBits ≤ 2^-719` per coin assignment, by the final view
  lemma with the rate coins as sources and the trace's tail entries minus the slot's next block
  as their admissible values (`sum_offPathMass_le_numeric`).
* `Quantum/LogHitSplit.lean` (S4): a log hit puts every database the read log extends into
  `TargetBad`, or the read log is `OffPath` for an input of the trace (`logHit_cases`), so the
  mass of a win outside `H` is at most the masses of a bad read log, of `OffPath` and of the
  canonical opening and paired WOTS+C cases (`winFreeMass_le_split`).
* `Quantum/ReadErrorGame.lean` (S4): the read error of the ideal game: in the compressed runtime
  the read logs at the outcomes fail at the final hardwired union with weight at most
  `3 · verifyRoundBound · 2 / 2^512` (`tsum_potential_failProjector_hardwiredGameOutcome_le`), so
  the mass of a bad read log is at most the event weight of `TargetBad` of the final hardwired
  union, at the empty cells, plus that error (`logBadMass_le_eventWeight`).
* `Quantum/UnionTargetEvent.lean` (S5): `TargetBad` of the hardwired union with at most `H`
  hardwired cells per database as an event of the hardwired register: its slices are upward
  closed, the start is outside it, and a fresh cell enters it at the rates of
  `preimageRateBound` at `t + H` (`freshCellBound_eventSlice_unionTargetEvent`); the graded event
  bound with the flip costs of the classical calls (`eventWeight_unionTargetEvent_le`).
* `Quantum/ReadCommutator.lean` (S5): a read charged like a query. A read of a cell that is not
  hardwired is a measurement in the decompressed basis; summed over the outcomes, the squared
  commutators of its Kraus operators with an upward-closed event, memory independent, are at most
  `8 ε` on grades below the fresh-cell bound (`posSemidef_readKraus_certificate`), so a read
  raises the square root of the event weight by at most `√(8 ε tr σ)`
  (`rpow_inv_two_potential_readPortKraus_le`). The graded event bound with the reads among the
  queries and only the program calls charged additively
  (`eventWeight_spongeHardwiredRuntime_le_reads`).
* `Quantum/ProgramFlip.lean` (S5): a program call is classical, `s ↦ hardwiredProgramMove cell
  value s`, so its flip operator for an event is diagonal (`sum_programKraus_conj_projector`) and
  its flip cost with the trivial projector is at most the weight of its flip set, the states
  outside the event that it moves into it (`flipCost_programPortKraus_zero_le`). For `TargetBad`
  of the capped union a flip fills a fresh cell of the union view with the programmed cell
  cleared (`mem_programFlipSet_unionTargetEvent`).
* `Quantum/LeavingWeights.lean` (S5): programs agreeing until paired leaving calls
  (`AgreeUntilPaired`) have the same weights when the weights of two paired leaving calls from
  the same positive state agree (`queryWeight_eq_of_agreeUntilPaired`); the mass of runtime
  states at a call input does not depend on the call (`diagonalMass_callInput_runtime`).
* `Quantum/PairedGameAgreement.lean` (S5): the ideal game and its outcome under two coins agree
  until head calls of two uncovered inputs with the same label (`PairedLeave`,
  `agreeUntilPaired_hardwiredGame`, `agreeUntilPaired_hardwiredGameOutcome`), so their coins are
  lazily sampled also for weights charging the `capacityKeyIn` program ports through the label
  of their cell (`HeadAdmissible`, `lazilySampledFor_hardwiredGameOutcome_coinData`).
* `Quantum/PairedBitAgreement.lean` (S5): the paired agreement for the bit labels: the ideal game
  and its outcome under two coins agree bit by bit until head calls whose cells have the same
  label under any cell label that is the bit label at the head blocks
  (`agreeUntilPaired_hardwiredGameOutcome_bits`), so the bits of the outcome's coins at a fixed
  assignment of the base are lazily sampled, by the parameter-aware bit label, for weights
  charging a head call through the label of its cell (`lazilySampledFor_bitsOutcomeAt`). The
  coin label is too coarse for the program flips: an off-head cell's pseudo-random block names
  an arbitrary slot.
* `Quantum/PathFlip.lean` (S5): a program step moves the weight of a set of runtime states to
  its preimage (`tsum_potential_programPortKraus`), so the weights of the flip sets of a path's
  calls are the weights at its head of the sets pulled back along the earlier moves (`pathSet`,
  `totalWeight_programCalls_le`); a batch of paths whose head ports are charged at least that is
  dominated (`totalWeight_programCalls_flatMap_bind_le`).
* `Quantum/HeadCharge.lean` (S5): the total weight of the program flips of the ideal game's
  outcome is at most the total weight of charges at the head calls of the batch inputs' paths
  (`totalWeight_hardwiredGameOutcome_le`), by induction over the challenger.
* `Quantum/TargetBadGame.lean` (S5): the hardwired cells of the compressed runtime grow by at most
  one per classical call (`runsWithin_programmedRuntime_hardwiredWithin`), so the final states of
  the ideal game are below the cap of its classical calls, and the mass of a bad read log is at
  most the graded event bound of the capped event plus the read error
  (`logBadMass_le_flipCost`); with the reads charged like queries, only the flip costs of the
  program calls remain (`logBadMass_le_programFlipCost`), at most the weights of their flip sets
  (`logBadMass_le_programFlipSet`).
* `Quantum/HeadWeight.lean` (S5): the concrete head charge. For sets `X port` charged at the
  program calls, the program-flip weights of the ideal game's outcome are at most the sum over the
  positions `i < 3 · maxRounds` of the total weights of head families (`headFamily`: at a
  `capacityKeyIn` port, the states in a set keyed by its block), whose sets are the unions of the
  `i`-th pulled-back sets of the batch inputs whose head block has the block's label
  (`pathHeadSet`, `totalWeight_le_sum_headFamily`); keyed through the coin label, the head
  families are admissible for the lazy sampling of the game (`headAdmissible_headFamily_inter`).
* `Quantum/HeadSourceLabel.lean` (S5): the capacity coins of a pool input are never named by the
  bits that the parameter-aware label of cells programmed by other pool inputs discloses
  (`disjoint_nameBits_capacity_coinBitsAt`): the base, payload and position bits are rate bits.
* `Quantum/CallsWithinAt.lean` (S5): calls within port invariants (`CallsWithinAt`): a program
  making every charged call of a port at a state supported on that port's invariant; weights that
  agree there, and everywhere at the uncharged ports, give the same total weight
  (`totalWeight_eq_of_callsWithinAt`).
* `Quantum/HeadInvariant.lean` (S5): the head calls of the ideal game are made where the capacity
  part of their cell's label is undisclosed or no head set of that label is reached (`headInv`):
  a duplicate or public input's path is already programmed (`notMem_pathSet_of_holds`), and the
  head labels of distinct pool inputs differ (`eq_of_cellBits_headBlock_eq`). The outcome of the
  ideal game is within this invariant from the pool cells of the empty transcript
  (`callsWithinAt_hardwiredGameOutcome`), so its head weights equal their restrictions to the
  undisclosed states (`totalWeight_headFamily_eq_disjSet`), for flip sets of states whose cell
  does not hold the value yet.
* `Quantum/HeadSourceBound.lean` (S5): the head weights restricted to the undisclosed states,
  summed over the bits at a fixed base assignment, are at most `κ` per bit assignment
  (`sum_queryWeight_headFamily_le`), for candidate sources inside the capacity part of the label
  and `κ` bounding the fraction of their values putting a state into a head set.
* `Quantum/FlipCount.lean` (S5): the values of a `capacityKeyIn` or `capacityKeyOut` cell that
  flip the event of `TargetBad` of the capped hardwired union, at a state whose databases have
  grade at most `M`, are at most the per-port counts of `TargetBad` at size `H + M`
  (`card_programFlipSet_capacityKeyIn_le`, `card_programFlipSet_capacityKeyOut_le`).
* `Quantum/FlipSources.lean` (S5): changing a capacity coin of a round keeps the ideal ports
  before that round's port of the coin's kind and shifts that port's value
  (`idealAbsorb_setKeyIn_shape`, `idealAbsorb_setKeyOut_shape`), so the coin values putting a
  state into the pulled-back flip set are at most the values of the cell flipping some state
  (`card_pathSet_setKeyIn_le`, `card_pathSet_setKeyOut_le`); the per-tail target depends on the
  rate coins only (`coinTailTarget_of_rateAgree`).
* `Quantum/FlipRateKey.lean` (S5): the `rateKey` cells of a pool input's path flip nothing
  (`notMem_pathSet_rateKey`), at coins without an intermediate ideal hit and with an ideal
  history of distinct cells: the cell's capacity is reached by the honest tail of the path's
  first blocks (`isTail_idealTailFrom`), the only head-tail there in good databases, so a flip
  would hit that tail's target (`target_eq_of_setRateKey_mem_targetBad`), none on a whole ideal
  tail and an intermediate hit otherwise.
* `Quantum/FlipGrade.lean` (S5): the program flips at small databases. Every step of the
  hardwired runtime adds at most one database entry, so for a program of at most `n` calls the
  total weight charging the program calls by sets `X port` is at most that charging them by the
  parts of grade at most `n` (`totalWeight_hardwiredCost_le_grade`); a charge of at least one per
  call bounds the calls (`isTotalQueryBound_of_isChargeBound`).
* `Quantum/FlipKappa.lean` (S5): the count `κ` of the program flips. The flip heads
  (`flipHead`, the head sets of the flip sets at small databases at good coins) of the label of
  a pool input hold a state for few values of the round's `capacityKeyIn` (`capacityKeyOut`) coin
  at the position `3 r` (`3 r + 1`) and for none at `3 r + 2` (`card_flipHead_setKeyIn_le`,
  `card_flipHead_setKeyOut_le`, `flipHead_rateKey`); over the bits, the designated sources
  (`flipSources`) give `κ = flipCount / |CapacityBits|` (`sum_flipSources_le`).
* `Quantum/FlipAssembly.lean` (S5): the program flips of the ideal game averaged over the coins.
  At good coins (`FlipGood`) the flips are at most the flip head weight
  (`totalWeight_programFlipSet_le_flipHeadWeight`); summed over the coins it is at most
  `3 · maxRounds · n · flipRate` per coin assignment (`sum_flipHeadWeight_le`), so the mass of a
  bad read log summed over the coins is at most the masses outside the good coins plus the read
  and sponge terms with `√(3 · maxRounds · n · flipRate)` for the flips (`sum_logBadMass_le`);
  over good coins the read and sponge terms alone (`sum_logBadMass_le_of_flipGood`).
* `Quantum/FlipGoodFraction.lean` (S5): the average hybrid with the ideal laws kept only at the
  admissible coins without an intermediate collision and with distinct cells, which are good for
  the flip count (`flipGood_of_admissible`), the repeated cells peeled off at the cells rate
  (`rpow_inv_two_avg_gameLaw_le_ideal_flipGood`).
* `Quantum/FlipNumbers.lean` (S5): the mass of a bad read log over good coins at Keccak sizes:
  with `G = 18` and all calls below `2^k`, `k ≤ 120`, at most
  `(queryCalls / 2^70 + 2^(2k) / 2^207)² + 2^-495` per coin assignment
  (`sum_logBadMass_le_of_flipGood_numeric`).
* `Quantum/IdealAssembly.lean` (S4, S5): the ideal laws at the good coins split at `H`, into a
  bad read log, `OffPath` and the other cases, the first three bounded at Keccak sizes and the
  bad permutations peeled off at `2^-771`, so the average hybrid is bounded up to the average
  mass of the other cases of a win, the canonical opening and the paired WOTS+C cases
  (`SufCma.rpow_inv_two_avg_gameLaw_le_otherCase`).
* `Quantum/DigestCoins.lean` (S5): the signer's walk digests as coins, at slots of address type
  `255`, distinct for at most `2^32` signatures; over uniform coins the mean price of the walks
  on their rate coins is at most the coverage probability (`mean_price_walkSlotsOf_le`).
* `Quantum/CoverageEvent.lean` (S5): the coverage event `CoverBad` on the databases alone (a
  digest-shaped tail whose output lands in a covered set fixed in advance); events of the
  databases alone see no program flips, so the weight is `(∑ √(8 ε_n))²` over the sponge and read
  calls (`eventWeight_coverBad_le`).
* `Quantum/CoverageNumbers.lean` (S5): at Keccak sizes the coverage weight is at most
  `8 q² (price + 2^-143)` (`sum_sqrt_cover_le`), and the mean price of the walk coins' covered
  set is at most the coverage probability (`mean_ofReal_price_walkCover_le`).
* `Quantum/ProgrammedGame.lean` (S5): the ideal game with programmed walk digests: the signer
  takes `R_0` and its walk's outputs from coins and programs the ideal records of the attempts it
  tries (`programmedGameOutcome`); every digest it answers with lands on a landing the walk cover
  covers (`covered_walkCover_of_requestDigest`).
* `Quantum/ProgrammedValues.lean` (S5): the programmed game ends at states whose hardwired cells
  hold ideal ports of pool inputs or of tried attempts
  (`callsWithin_purified_programmedGameOutcome_valued`).
* `Quantum/KeyReset.lean` (S5): on a state reset at a key cell, projecting the key on a value and
  resetting again is `1 / |Value|` times the state (`keyReset_proj_keyReset`), with its embedding
  at the key cells of the key triple (`keyDiscard_eq_keyCellOp`, `keyProjector_eq_keyCellOp`).
* `Quantum/ResetInvariant.lean` (S5): for an idempotent channel on the runtime register that fixes
  the initial state, if every step keeps its fixed states then every joint post-state of a run is
  fixed (`amplifyLeft_matrix_jointPost`), through the runtime whose steps first apply the channel.
* `Quantum/TableReset.lean` (S5): against the purified hardwired runtime with a table hardwiring
  a cell, every joint post-state is fixed by the reset of the cell's key
  (`resetMap_matrix_jointPost_purifiedHardwired`).
* `Quantum/PrefixHop.lean` (S5): a hop at a point of a program: if two continuations of a common
  prefix give an event the same weight from every leaf state of the prefix run against a second
  runtime, the square roots of the event's laws differ by at most twice the hybrid distance of
  the runtimes along the prefix (`rpow_inv_two_evalDistMap_bind_le`); against an average of
  continuations (`rpow_inv_two_evalDistMap_bind_le_sum`).
* `Quantum/CellHop.lean` (S5): the hop between the purified runtimes at two tables, with the
  hybrid distance at most `4` times the masses of the purified hidden sets of the cells at which
  the tables differ (`rpow_inv_two_evalDistMap_bind_purifiedHardwired_le`, `_sum`).
* `Quantum/ReadProgram.lean` (S5): on a state fixed by the reset of a cell's key and with the cell
  unset, a read of the cell followed by the program of the value read is the uniform average of
  programs of fresh values (`sum_conj_program_conj_read`; through the calls, for a `capacityKeyIn`
  cell: `leafWeight_run_read_program`); a prefix that never programs a cell leaves it unset
  (`unset_run_branch`).
* `Quantum/ReadOnce.lean` (S5): a read of a free, unset `capacityKeyIn` cell followed by the
  program of the value read has the leaf weights of the read alone, for continuations that never
  program the cell (`leafWeight_run_read_program_eq`), through the known programs and their
  commutation with the ports free of the cell.
* `Quantum/DigestHop.lean` (S5): the hop from a read of a `capacityKeyIn` cell, followed by the
  program of the value read, to the program of a fresh uniform value, with the hidden mass of the
  prefix as cost (`rpow_inv_two_evalDistMap_read_le_program`); with the read alone, when no later
  call programs the cell (`rpow_inv_two_evalDistMap_read_le_program_of_keyFree`).
* `Quantum/CellFree.lean` (S5): the cell-generic core of steps 1 and 2: the known programs of a
  cell commute with every port that does not program it
  (`purifiedHardwiredKraus_mul_one_kronecker_knownProgramAt`), those of a value read are complete
  on its projector (`sum_conjTranspose_knownProgramAt_mul_self`) and preserve leaf weights
  (`leafWeight_sum_knownProgramAt`); a cell never programmed stays unset (`unsetAt_run_branch`).
* `Quantum/CellDigestHop.lean` (S5): steps 1–4 at the `capacityKeyOut` and `rateKey` cells
  (`rpow_inv_two_evalDistMap_read_le_program_capacityKeyOut`, `_of_cellFree_capacityKeyOut`,
  and the same for `rateKey`).
-/
