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
public import leanSphincs.Quantum.SpongeCompressed
public import leanSphincs.Quantum.MixedEventBound
public import leanSphincs.Quantum.SpongeEvent
public import leanSphincs.Quantum.HardwiredRuntime
public import leanSphincs.Quantum.HardwiredEvent
public import leanSphincs.Quantum.HardwiredFlipCost
public import leanSphincs.Quantum.HardwiredAverage
public import leanSphincs.Quantum.SpongeOutputs
public import leanSphincs.Quantum.CapacityEvents
public import leanSphincs.Quantum.ParallelSpec
public import leanSphincs.Quantum.ParallelSubstitution
public import leanSphincs.Quantum.SpongeSimulation
public import leanSphincs.Quantum.Lockstep
public import leanSphincs.Quantum.LockstepLift
public import leanSphincs.Quantum.ParallelTransition
public import leanSphincs.Quantum.ParallelEventBound
public import leanSphincs.Quantum.ParallelEventSplit
public import leanSphincs.Quantum.SpongeAbsorb
public import leanSphincs.Quantum.KeccakSponge
public import leanSphincs.Quantum.KeccakBounds
public import leanSphincs.Quantum.KeccakSlots
public import leanSphincs.Quantum.HonestTable
public import leanSphincs.Quantum.HonestValues
public import leanSphincs.Quantum.HonestDisclosure
public import leanSphincs.Quantum.HiddenHybrid
public import leanSphincs.Quantum.HiddenView
public import leanSphincs.Quantum.HiddenCells
public import leanSphincs.Quantum.SeedStage
public import leanSphincs.Quantum.SeedStageFraction
public import leanSphincs.Quantum.PublicEvaluation

/-!
# Quantum security of leanSphincs in the QRPM

The quantum random-permutation model (QRPM) of `quantum-security/qrpm-design.md`: slice M1, the
model, the games, the budgets and the shape of the headline statement, for leanSphincs as this
repository specifies it; and the toolkit, from slice T1 on. The classical security statements
of `Statements/Security.lean` are the reference; the quantum statement is to be proved for the
same scheme, keys and limits.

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
  `forsOpening`), the randomizer walk (`walkStart`, `walkStep`, `digestOutput`, `walkSearch`,
  `landing`, `randomizer`) and the signature (`layerMessage`, `layerSignature`, `signature`);
  `run_keygenFromSeed`, `run_sign`: the seeded algorithms return them.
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
* `Quantum/SeedStage.lean` (S3): the reparametrization hiding the seed: the tables with slots
  (`SlottedTable`, a decomposed table and a fresh rate per seed derivation), the exchanges of
  cells with slots (`exchangeOne`, `exchangeMany`, classical equality of cells), stage 0 and
  stage A (`keyStage`, `derivationStage`: `rateKey` at the hidden capacities of the key
  derivation and of the other derivations moved into the slots), the split `seedReparam` with the
  seed as the hidden coordinate, the good set `GoodSeedStage` (distinct hidden positions) and
  the transfer facts on it (`keysOutput_eq_keySlot`, `secrets_eq_otherSlot`,
  `derived_eq_otherSlot`, `seedStage_rateKey_of_notMem`), the capacities a call's rounds read
  (`roundCapacities`) and the invariance of hash values under changes of `rateKey` off them
  (`keccakValue_seedStage_eq`, `shakeValue_seedStage_eq`), and the view lemma at the
  reparametrization (`avg_hiddenMass_seedCells_seedReparam_le`).
* `Quantum/SeedStageFraction.lean` (S3): the bad fraction of the seed stage: the resampling of
  one value of a uniform table (`card_mul_sum_eq_sum_sum_update`), the collision counts of
  hidden capacities over any `Rate` and `Capacity` (`capacityOf`,
  `card_mul_sum_capacityOf_eq_le`, `card_mul_sum_not_injective_capacityOf_le`: distinct cells
  collide for at most `|Label|² (bound + 1) / |Capacity|` of the capacity keys of a
  `GoodPermutation _ bound` inner permutation), the staged cells and positions in stage-0
  coordinates (`stagedCell`, `stagedCell_injective`, `stagedPositions`,
  `hiddenPositions_eq_stagedPositions`, `card_not_goodSeedStage`), the count of the bad tables
  (`badCount`, `card_mul_card_not_goodSeedStage_le`) and the fraction
  (`fraction_not_goodSeedStage_le`; `fraction_not_goodSeedStage_keccak`:
  `|KeygenDomain|² · 19 / 2^512 + 2^-771` at Keccak's sizes). The charge of the
  `capacityKeyOut` and `rateKey` cells of the seed derivations and the disclosure schedule are
  not yet written.
* `Quantum/PublicEvaluation.lean` (S3): the public evaluation of the honest algorithms: the
  queries of a computation under a deterministic implementation (`queries`,
  `simulateQ_eq_of_forall_mem_queries`: implementations that agree on them agree), the
  derivations read off their inputs (`derivationOf`, the seed bytes unread), the public
  implementation of the two oracles from the public part (`publicHashes`: an input that names a
  derivation is answered by its slot, every other by the sponge over the staged keys;
  `publicRun`), the good calls (`GoodCall`: a derivation input is the honest one at the table's
  seed, every other call avoids the hidden positions) and the transfer on the good set
  (`publicRun_eq_run`, `publicRun_keygenFromSeed`, `publicRun_sign`); the public table
  (`publicTable`, the public implementation as a seeded answering, which agrees with itself at
  every seed, `publicTable_agree`) and the honest public key and signatures as its values at any
  seed, functions of the public part (`publicKey_eq_publicTable`, `signature_eq_publicTable`).
  The bad fraction of the good calls is not yet written.
-/
