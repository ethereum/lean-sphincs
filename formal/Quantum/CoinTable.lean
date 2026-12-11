module

public import Quantum.IdealCoins
public import Quantum.HardwiredGame

@[expose] public section

/-!
# The hardwired data of the coins' table

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part, with the representation of
S7. The hardwired game is a program of a package of honest data (`HardwiredData`,
`Quantum/HardwiredGame.lean`), read off a decomposed table by `tableData`. The coin exchange
(`coinExchange`, `Quantum/CoinReplay.lean`) assigns to coins the decomposed table whose keys hold
the coins at the cells the honest calls visit under them (`coinTable`). **Clean coins make the
hardwired data of their table the ideal data**: the data read off the ideal answers
(`coinHashes`) alone (`coinData`, `tableData_coinTable`).

* **The ideal round counts are within the bound** at the honest queries under the ideal answers
  (`idealRoundCount_le_maxRounds`), by the bound on the rounds of the honest calls at any
  answers (`roundsLE_honestCallsOf`); this discharges the hypothesis of the replay at the ideal
  history (`Quantum/IdealCoins.lean`).
* **The honest exploration under the coins' table is the path under the coins**
  (`honestExploration_coinTable`), by the exchange's defining property
  (`PathRule.explore_tableAnswer_unswap`); under clean coins it is the ideal history, whose
  cells are then distinct (`idealHistory_cells_nodup`).
* **The two hashes of the coins' table agree with the ideal answers on the honest queries**
  (`viewHashes_eq_coinHashes_honest`, `queries_honestCallsOf_coinTable`): each honest query
  replays at the ideal history both to the table's answer (`queryReplay_of_consistent`) and to
  the ideal answer (`queryReplay_of_idealRecords`).
* **The data agree**: the keys by key generation at agreeing answers (`keys_coinTable`), the
  pool and the SHAKE256 calls by the agreement on the honest queries
  (`honestValues_coinTable`, `honestShakes_coinTable`), the disclosure schedule by the honest
  answers alone (`honestSeeded_coinTable`), and the program ports of a pool input by the values
  of the ideal records of its rounds (`recordPort`, `idealPorts`, `inputPorts_coinTable`): the
  table's keys hold the records' values (`value_honestExploration`), so the rounds of the
  table's sponge are the ideal states and their ports the records' ports
  (`roundPorts_eq_idealRound`, `flatMap_roundPorts_eq_idealAbsorb`).

**Status.** Definitions and the correspondence; no security theorem is proved here. The
probability that the coins are not clean, and the uniqueness of the coins' indices over the
honest calls, are left to the numeric part.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The ideal round counts are within the bound -/

/-- The ideal round count of a query is the number of its rounds at any view. -/
theorem idealRoundCount_eq_length_roundsOf (φ : Equiv.Perm SpongeState)
    (t : SchemeHashSpec.Domain) : idealRoundCount t = (roundsOf φ t).length := by
  cases t with
  | inl input =>
    rw [roundsOf_inl, length_absorbInputs]
    rfl
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    rw [roundsOf_inr, length_absorbInputs, List.length_append, List.length_replicate]
    rfl

/-- **The ideal round count of an honest query under the ideal answers is within the bound.** -/
theorem idealRoundCount_le_maxRounds (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (coins : Coins) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) : idealRoundCount t ≤ maxRounds := by
  rw [idealRoundCount_eq_length_roundsOf π]
  have hle : (roundsOf π t).length ≤
      (roundsListWith π (coinHashes coins) (honestCallsOf seed)).length := by
    rw [roundsListWith, List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map_of_mem ht)
  exact hle.trans ((roundsLE_honestCallsOf π (coinHashes coins) seed).trans (Nat.le_succ _))

/-! ## The table of the coins -/

/-- **The decomposed table of the coins**: the keys of `keys₀` overwritten with the coins at the
cells the honest calls visit under the coins, at the inner permutation and seed
(`coinExchange`, inverse direction). -/
noncomputable def coinTable (keys₀ : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)
    (seed : MasterSeed) (coins : Coins) : DecomposedTable :=
  ((coinExchange maxVisits).symm ((keys₀, π, seed), coins)).1

/-- The keys of the coins' table. -/
noncomputable def coinKeys (keys₀ : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)
    (seed : MasterSeed) (coins : Coins) : SpongeKeys RateBits CapacityBits :=
  (coinTable keys₀ π seed coins).1

theorem coinTable_eq (keys₀ : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)
    (seed : MasterSeed) (coins : Coins) :
    coinTable keys₀ π seed coins = (coinKeys keys₀ π seed coins, π, seed) :=
  rfl

theorem coinKeys_eq (keys₀ : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)
    (seed : MasterSeed) (coins : Coins) :
    coinKeys keys₀ π seed coins =
      keysOfTable ((honestRule π seed).unswap maxVisits (tableOfKeys keys₀, coins)).1 :=
  rfl

/-- **The honest exploration under the coins' table is the path under the coins.** -/
theorem honestExploration_coinTable (keys₀ : SpongeKeys RateBits CapacityBits)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) :
    honestExploration (coinKeys keys₀ π seed coins) π seed maxVisits =
      (honestRule π seed).explore (coinAnswer coins) maxVisits := by
  rw [honestExploration, coinKeys_eq, tableOfKeys_keysOfTable]
  exact (honestRule π seed).explore_tableAnswer_unswap maxVisits (tableOfKeys keys₀, coins)

/-- **The two hashes of the ideal answers** with the seed. -/
def coinSeeded (seed : MasterSeed) (coins : Coins) : SeededHashes := ⟨coinHashes coins, seed⟩

/-- The program port of a record: its cell hardwired to the value it found. -/
def recordPort : Record CoinIndex SpongeKind.Cell SpongeKind.Val → ProgramPort RateBits CapacityBits
  | ⟨⟨.capacityKeyIn, (_, cell)⟩, _, value⟩ => .programCapacityKeyIn cell value
  | ⟨⟨.capacityKeyOut, (_, cell)⟩, _, value⟩ => .programCapacityKeyOut cell value
  | ⟨⟨.rateKey, (_, cell)⟩, _, value⟩ => .programRateKey cell value

/-- **The ideal program ports of a Keccak-256 input**: the ports of the ideal records of its
rounds. -/
def idealPorts (π : Equiv.Perm SpongeState) (coins : Coins) (input : HashInput) :
    List (ProgramPort RateBits CapacityBits) :=
  (idealRecords π coins (.inl input)).map recordPort

/-- **The ideal data**: the hardwired data read off the ideal answers alone: the keys of the
ideal answers, the secret key unseeded, the honest values and SHAKE256 calls under them, the
inner permutation, and the batches of the disclosure schedule of the ideal answers with the
ideal ports. -/
noncomputable def coinData (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) :
    HardwiredData where
  publicKey := (coinSeeded seed coins).publicKey
  secretKey := unseeded (coinSeeded seed coins).secretKey
  pool := honestValues (coinSeeded seed coins)
  shakes := honestShakes (coinSeeded seed coins)
  inner := π
  batch := batchPortsOf (honestSeeded (coinSeeded seed coins)) (idealPorts π coins)

/-- The ports of a batch depend on the ports of the pool inputs alone. -/
theorem batchPortsOf_congr (L : SeededHashes)
    {ports ports' : HashInput → List (ProgramPort RateBits CapacityBits)}
    (h : ∀ input ∈ honestPool L, ports input = ports' input) :
    batchPortsOf L ports = batchPortsOf L ports' := by
  funext log message answer
  unfold batchPortsOf
  exact List.flatMap_congr fun input hin ↦
    h input (by unfold batchInputs at hin; exact List.mem_of_mem_filter hin)

/-! ## Clean coins -/

section clean

variable (keys₀ : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)
  (seed : MasterSeed) (coins : Coins) (hclean : Clean π seed coins)
include hclean

/-- Under clean coins the honest exploration under the coins' table is the ideal history. -/
theorem honestExploration_coinTable_eq_idealHistory :
    honestExploration (coinKeys keys₀ π seed coins) π seed maxVisits =
      idealHistory π seed coins := by
  rw [honestExploration_coinTable]
  exact hclean

/-- Under clean coins the cells of the ideal history are distinct. -/
theorem idealHistory_cells_nodup : (History.cells (idealHistory π seed coins)).Nodup := by
  have h : (honestRule π seed).explore (coinAnswer coins) maxVisits = idealHistory π seed coins :=
    hclean
  rw [← h]
  exact (honestRule π seed).cells_nodup _ maxVisits

theorem consistent_idealHistory :
    Consistent (coinKeys keys₀ π seed coins) (idealHistory π seed coins) := by
  rw [← honestExploration_coinTable_eq_idealHistory keys₀ π seed coins hclean]
  exact consistent_honestExploration _ π seed maxVisits

include keys₀ in
theorem length_idealHistory_lt : (idealHistory π seed coins).length < maxVisits := by
  rw [← honestExploration_coinTable_eq_idealHistory keys₀ π seed coins hclean]
  exact length_honestExploration_lt _ π seed maxVisits

/-- **Along a computation whose rounds are within the bound and whose ideal records are in the
ideal history, the table's hashes agree with the ideal answers on the queries under the ideal
answers.** -/
theorem viewHashes_eq_coinHashes {α : Type} (computation : OracleComp SchemeHashSpec α) :
    (∀ t ∈ queries (viewHashes (spongePerm (coinKeys keys₀ π seed coins) π)) computation,
      (roundsOf (spongePerm (coinKeys keys₀ π seed coins) π) t).length ≤ maxRounds) →
    (∀ t ∈ queries (coinHashes coins) computation, idealRoundCount t ≤ maxRounds ∧
      ∀ record ∈ idealRecords π coins t, record ∈ idealHistory π seed coins) →
    ∀ t ∈ queries (coinHashes coins) computation,
      viewHashes (spongePerm (coinKeys keys₀ π seed coins) π) t = coinHashes coins t := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
    intro _ _ t ht
    rw [queries_pure] at ht
    exact absurd ht List.not_mem_nil
  | query_bind t next ih =>
    intro hview hideal
    rw [queries_query_bind] at hview hideal ⊢
    have hid := queryReplay_of_idealRecords π coins (idealHistory_cells_nodup π seed coins hclean)
      t (hideal t List.mem_cons_self).1 (hideal t List.mem_cons_self).2
    have hagree :
        viewHashes (spongePerm (coinKeys keys₀ π seed coins) π) t = coinHashes coins t := by
      rcases queryReplay_of_consistent π (consistent_idealHistory keys₀ π seed coins hclean)
        (length_idealHistory_lt keys₀ π seed coins hclean) t (hview t List.mem_cons_self) with
        ⟨hok, -⟩ | ⟨proposal, herr, -⟩
      · rw [hok] at hid
        exact Except.ok.inj hid
      · rw [herr] at hid
        exact absurd hid (by simp)
    rw [hagree] at hview
    intro t' ht'
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact hagree
    · exact ih _ (fun t'' h ↦ hview t'' (List.mem_cons_of_mem _ h))
        (fun t'' h ↦ hideal t'' (List.mem_cons_of_mem _ h)) t' ht'

/-- **The table's hashes agree with the ideal answers on the honest queries.** -/
theorem viewHashes_eq_coinHashes_honest {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) :
    viewHashes (spongePerm (coinKeys keys₀ π seed coins) π) t = coinHashes coins t :=
  viewHashes_eq_coinHashes keys₀ π seed coins hclean (honestCallsOf seed)
    (fun _ ht' ↦ length_roundsOf_le_maxRounds _ π seed ht')
    (fun t' ht' ↦ ⟨idealRoundCount_le_maxRounds π seed coins ht',
      fun _ h ↦ List.mem_flatMap.2 ⟨t', ht', h⟩⟩) t ht

/-- The agreement at the honest queries, at the two tables. -/
theorem hashes_coinTable_of_mem {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinSeeded seed coins).hashes
      (honestCallsOf (coinSeeded seed coins).seed)) :
    (decomposedTable (coinTable keys₀ π seed coins)).hashes t =
      (coinSeeded seed coins).hashes t :=
  viewHashes_eq_coinHashes_honest keys₀ π seed coins hclean ht

/-- **The honest queries of the coins' table are the honest queries under the ideal answers.** -/
theorem queries_honestCallsOf_coinTable :
    queries (decomposedTable (coinTable keys₀ π seed coins)).hashes
        (honestCallsOf (decomposedTable (coinTable keys₀ π seed coins)).seed) =
      queries (coinSeeded seed coins).hashes (honestCallsOf (coinSeeded seed coins).seed) :=
  queries_eq_of_forall_mem_queries _ _ _ fun _ ht ↦
    hashes_coinTable_of_mem keys₀ π seed coins hclean ht

/-- **The keys of the coins' table are the keys of the ideal answers.** -/
theorem keys_coinTable :
    (decomposedTable (coinTable keys₀ π seed coins)).publicKey =
        (coinSeeded seed coins).publicKey ∧
      (decomposedTable (coinTable keys₀ π seed coins)).secretKey =
        (coinSeeded seed coins).secretKey := by
  have hkeygen : ∀ t ∈ queries (coinSeeded seed coins).hashes
      (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _),
      t ∈ queries (coinSeeded seed coins).hashes (honestCallsOf (coinSeeded seed coins).seed) := by
    intro t ht
    unfold honestCallsOf
    rw [queries_bind]
    exact List.mem_append_left _ ht
  have h : (decomposedTable (coinTable keys₀ π seed coins)).run
      (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _) =
      (coinSeeded seed coins).run (Seeded.keygenFromSeed seed) := by
    unfold SeededHashes.run
    rw [simulateQ_eq_of_forall_mem_queries (coinSeeded seed coins).hashes
      (decomposedTable (coinTable keys₀ π seed coins)).hashes
      (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _) fun t ht ↦
        hashes_coinTable_of_mem keys₀ π seed coins hclean (hkeygen t ht)]
  have h' : ((decomposedTable (coinTable keys₀ π seed coins)).publicKey,
      (decomposedTable (coinTable keys₀ π seed coins)).secretKey) =
      ((coinSeeded seed coins).publicKey, (coinSeeded seed coins).secretKey) :=
    (decomposedTable (coinTable keys₀ π seed coins)).run_keygenFromSeed.symm.trans
      (h.trans (coinSeeded seed coins).run_keygenFromSeed)
  exact Prod.mk.inj h'

theorem honestPool_coinTable :
    honestPool (decomposedTable (coinTable keys₀ π seed coins)) =
      honestPool (coinSeeded seed coins) := by
  unfold honestPool
  rw [queries_honestCallsOf_coinTable keys₀ π seed coins hclean]

/-- **The honest values of the coins' table are the honest values of the ideal answers.** -/
theorem honestValues_coinTable :
    honestValues (decomposedTable (coinTable keys₀ π seed coins)) =
      honestValues (coinSeeded seed coins) := by
  unfold honestValues
  rw [honestPool_coinTable keys₀ π seed coins hclean]
  refine List.map_congr_left fun input hin ↦ congrArg (Prod.mk input) ?_
  unfold SeededHashes.keccakValue
  rw [hashes_coinTable_of_mem keys₀ π seed coins hclean
    (mem_queries_honestCallsOf_of_mem_honestPool _ hin)]

/-- **The honest SHAKE256 calls of the coins' table are those of the ideal answers.** -/
theorem honestShakes_coinTable :
    honestShakes (decomposedTable (coinTable keys₀ π seed coins)) =
      honestShakes (coinSeeded seed coins) := by
  unfold honestShakes
  rw [queries_honestCallsOf_coinTable keys₀ π seed coins hclean]
  refine List.map_congr_left fun call hcall ↦ ?_
  obtain ⟨t, ht, hcall⟩ := List.mem_filterMap.1 hcall
  cases t with
  | inl _ => exact absurd hcall (by simp [shakeCallOf])
  | inr call' =>
    simp only [shakeCallOf, Option.some.injEq] at hcall
    subst hcall
    obtain ⟨input, read⟩ := call'
    refine congrArg (Prod.mk _) ?_
    unfold SeededHashes.shakeValue
    rw [hashes_coinTable_of_mem keys₀ π seed coins hclean ht]

/-- **The honest answers alone of the coins' table are those of the ideal answers.** -/
theorem honestSeeded_coinTable :
    honestSeeded (decomposedTable (coinTable keys₀ π seed coins)) =
      honestSeeded (coinSeeded seed coins) := by
  unfold honestSeeded
  rw [queries_honestCallsOf_coinTable keys₀ π seed coins hclean, SeededHashes.mk.injEq]
  refine ⟨funext fun t ↦ ?_, rfl⟩
  split_ifs with ht
  · exact hashes_coinTable_of_mem keys₀ π seed coins hclean ht
  · rfl

/-- **The ports of a round of the coins' table are the ports of its ideal records**, and its
sponge leaves the round at the ideal state, when the records are in the ideal history. -/
theorem roundPorts_eq_idealRound (index : CoinSlot) (state : SpongeState) (block : RateBits)
    (hmem : ∀ record ∈ idealRound π coins index state block, record ∈ idealHistory π seed coins) :
    roundPorts (coinKeys keys₀ π seed coins) π (state.1 + block, state.2) =
        (idealRound π coins index state block).map recordPort ∧
      absorbStep (spongePerm (coinKeys keys₀ π seed coins) π) state block =
        idealStateAfter coins index := by
  have hvalue : ∀ record ∈ idealRound π coins index state block,
      record.value = tableOfKeys (coinKeys keys₀ π seed coins) record.1.cell := fun record h ↦
    value_honestExploration _ π seed maxVisits
      (by
        rw [honestExploration_coinTable_eq_idealHistory keys₀ π seed coins hclean]
        exact hmem _ h)
  have h₁ : (coinKeys keys₀ π seed coins).capacityKeyIn (state.1 + block) =
      coins ⟨.capacityKeyIn, index⟩ + -state.2 :=
    (hvalue ⟨⟨.capacityKeyIn, (index, state.1 + block)⟩, Equiv.addRight (-state.2),
      coins ⟨.capacityKeyIn, index⟩ + -state.2⟩
      (by unfold idealRound; exact List.mem_cons_self ..)).symm
  have h₂ : (coinKeys keys₀ π seed coins).capacityKeyOut
      (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1 =
      coins ⟨.capacityKeyOut, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2 :=
    (hvalue ⟨⟨.capacityKeyOut, (index,
        (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1)⟩,
      Equiv.addRight
        (-(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2),
      coins ⟨.capacityKeyOut, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2⟩ (by
      unfold idealRound
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm
  have h₃ : (coinKeys keys₀ π seed coins).rateKey
      ((π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2 +
        (coins ⟨.capacityKeyOut, index⟩ +
          -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2)) =
      coins ⟨.rateKey, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1 :=
    (hvalue ⟨⟨.rateKey, (index,
        (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2 +
          (coins ⟨.capacityKeyOut, index⟩ +
            -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2))⟩,
      Equiv.addRight
        (-(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1),
      coins ⟨.rateKey, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1⟩ (by
      unfold idealRound
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).symm
  refine ⟨?_, ?_⟩
  · unfold roundPorts roundCapacityOut roundPair
    dsimp only
    rw [h₁, h₂, h₃]
    rfl
  · unfold absorbStep
    rw [spongePerm_apply]
    dsimp only
    rw [h₁, h₂, h₃]
    unfold idealStateAfter
    ext1 <;> simp only <;> abel

/-- **The ports of the rounds of an absorption at the coins' table are the ports of its ideal
records**, when the records are in the ideal history. -/
theorem flatMap_roundPorts_eq_idealAbsorb (input : HashInput) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits),
      round + blocks.length ≤ maxRounds →
      (∀ record ∈ idealAbsorb π coins input state round blocks,
        record ∈ idealHistory π seed coins) →
      (absorbRoundsFrom (spongePerm (coinKeys keys₀ π seed coins) π) state blocks).flatMap
          (roundPorts (coinKeys keys₀ π seed coins) π) =
        (idealAbsorb π coins input state round blocks).map recordPort
  | _, _, [], _, _ => rfl
  | state, round, block :: rest, hle, hmem => by
    have hround : round < maxRounds := by
      rw [List.length_cons] at hle
      omega
    rw [idealAbsorb, dite_eq_left hround] at hmem ⊢
    obtain ⟨hports, hstate⟩ := roundPorts_eq_idealRound keys₀ π seed coins hclean
      (coinIndexOf input round hround) state block fun record h ↦
        hmem record (List.mem_append_left _ h)
    rw [absorbRoundsFrom, List.flatMap_cons, hports, List.map_append, hstate]
    exact congrArg _ (flatMap_roundPorts_eq_idealAbsorb input _ (round + 1) rest
      (by rw [List.length_cons] at hle; omega) fun record h ↦
        hmem record (List.mem_append_right _ h))

/-- **The program ports of a pool input at the coins' table are its ideal ports.** -/
theorem inputPorts_coinTable {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins)) :
    inputPorts (coinKeys keys₀ π seed coins) π input = idealPorts π coins input := by
  have ht := mem_queries_honestCallsOf_of_mem_honestPool (coinSeeded seed coins) hin
  unfold inputPorts idealPorts absorbRounds
  exact flatMap_roundPorts_eq_idealAbsorb keys₀ π seed coins hclean input 0 0
    (blocks padFirst input)
    (by rw [Nat.zero_add]; exact idealRoundCount_le_maxRounds π seed coins ht)
    fun _ h ↦ List.mem_flatMap.2 ⟨.inl input, ht, h⟩

/-- **The batches of the coins' table are the batches of the ideal data.** -/
theorem batchPorts_coinTable :
    batchPorts (coinTable keys₀ π seed coins) =
      batchPortsOf (honestSeeded (coinSeeded seed coins)) (idealPorts π coins) := by
  rw [batchPorts, disclosureTable, honestSeeded_coinTable keys₀ π seed coins hclean]
  refine batchPortsOf_congr _ fun input hin ↦ ?_
  rw [honestPool_honestSeeded] at hin
  exact inputPorts_coinTable keys₀ π seed coins hclean hin

/-- **Clean coins make the hardwired data of their table the ideal data.** -/
theorem tableData_coinTable :
    tableData (coinTable keys₀ π seed coins) = coinData π seed coins := by
  obtain ⟨hpublic, hsecret⟩ := keys_coinTable keys₀ π seed coins hclean
  unfold tableData coinData
  rw [hpublic, hsecret, honestValues_coinTable keys₀ π seed coins hclean,
    honestShakes_coinTable keys₀ π seed coins hclean,
    batchPorts_coinTable keys₀ π seed coins hclean]
  rfl

end clean

end leanSphincs.Quantum
