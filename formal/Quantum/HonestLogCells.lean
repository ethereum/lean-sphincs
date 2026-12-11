module

public import Quantum.GameKeyFree
public import Quantum.IndexUniqueness
public import Quantum.HybridTables

@[expose] public section

/-!
# The honest log of the coins' table and the squeeze table

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6), the free-key route at the
coins. Under clean coins the honest log of the coins' table (`honestLog`, the table the hybrid
starts from) holds exactly the cells of the ideal history, with the values of its records
(`honestLog_coinKeys_cell_eq_none_iff`, `honestLog_coinKeys_capacityKeyIn_of_mem`). So the
honest log and the squeeze table differ within the hidden cells of the free-key route: the cells
of the ideal history other than the squeeze cells (`squeezeHidden`,
`differWithin_honestLog_squeezeTable`), which is what the hybrid between the two table runtimes
asks (`Quantum/HybridTables.lean`).

Clean coins are also **separated** (`Separated`): the squeeze cells of distinct squeeze slots are
distinct, no squeeze cell is a `capacityKeyIn` cell of the Keccak-256 pool, and no squeeze slot
is a slot of a round of the pool. These conditions look at the rate and `capacityKeyOut` coins
only, so they survive a change of the `capacityKeyIn` coin of a squeeze slot
(`separated_setKeyIn`), unlike cleanliness; they are what the averaging of the squeeze keys
asks.

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## Records and their sponge cells -/

/-- The sponge cell of a record. -/
def recordCell (record : Record CoinIndex SpongeKind.Cell SpongeKind.Val) :
    SpongeCell RateBits CapacityBits :=
  spongeCellOf record.1.cell

theorem cell_recordPort (record : Record CoinIndex SpongeKind.Cell SpongeKind.Val) :
    (recordPort record).cell = recordCell record := by
  obtain ⟨⟨kind, index, cell⟩, encoding, value⟩ := record
  cases kind <;> rfl

theorem kindCellOf_recordCell (record : Record CoinIndex SpongeKind.Cell SpongeKind.Val) :
    kindCellOf (recordCell record) = record.1.cell :=
  spongeCellEquiv.left_inv _

theorem cell_capacityKeyIn_eq_fst (register : SpongeDatabaseRegister RateBits CapacityBits)
    (b : RateBits) : register.cell (.capacityKeyIn b) = register.1 b :=
  rfl

theorem cell_capacityKeyOut_eq (register : SpongeDatabaseRegister RateBits CapacityBits)
    (r : RateBits) : register.cell (.capacityKeyOut r) = register.2.1 r :=
  rfl

theorem cell_rateKey_eq (register : SpongeDatabaseRegister RateBits CapacityBits)
    (c : CapacityBits) : register.cell (.rateKey c) = register.2.2 c :=
  rfl

theorem tableOfKeys_capacityKeyIn (keys : SpongeKeys RateBits CapacityBits) (b : RateBits) :
    tableOfKeys keys ⟨.capacityKeyIn, b⟩ = keys.capacityKeyIn b :=
  rfl

theorem keyValue_capacityKeyIn (keys : SpongeKeys RateBits CapacityBits) (b : RateBits) :
    keyValue keys (.capacityKeyIn b) = keys.capacityKeyIn b :=
  rfl

theorem value_mk (visit : Visit CoinIndex SpongeKind.Cell) (encoding : visit.1.Val ≃ visit.1.Val)
    (v : visit.1.Val) :
    Record.value (⟨visit, encoding, v⟩ : Record CoinIndex SpongeKind.Cell SpongeKind.Val) = v :=
  rfl

/-- Two members of distinct lists of a nodup flattening have distinct images. -/
theorem ne_of_nodup_flatMap {α β γ : Type*} {l : List α} {f : α → List β} {g : β → γ}
    (h : ((l.flatMap f).map g).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y)
    {b b' : β} (hb : b ∈ f x) (hb' : b' ∈ f y) : g b ≠ g b' := by
  rw [List.map_flatMap] at h
  obtain ⟨-, hpair⟩ := List.nodup_flatMap.1 h
  clear h
  intro heq
  induction hpair with
  | nil => exact List.not_mem_nil hx
  | cons hrel _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact hxy rfl
    · exact hrel y hy' (List.mem_map.2 ⟨b, hb, rfl⟩) (List.mem_map.2 ⟨b', hb', heq.symm⟩)
    · exact hrel x hx' (List.mem_map.2 ⟨b', hb', rfl⟩) (List.mem_map.2 ⟨b, hb, heq⟩)
    · exact ih hx' hy'

/-! ## The cells of the ideal records are the cells of the rounds -/

section clean

variable (keys₀ : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)
  (seed : MasterSeed) (coins : Coins) (hclean : Clean π seed coins)
include hclean

/-- The cells of the ideal records of an absorption are the cells of its rounds at the coins'
table, when the records are in the ideal history. -/
theorem cells_idealAbsorb_eq (input : HashInput) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits),
      round + blocks.length ≤ maxRounds →
      (∀ record ∈ idealAbsorb π coins input state round blocks,
        record ∈ idealHistory π seed coins) →
      (idealAbsorb π coins input state round blocks).map recordCell =
        (absorbInputs (spongePerm (coinKeys keys₀ π seed coins) π) state blocks).flatMap
          (roundCells (coinKeys keys₀ π seed coins) π)
  | _, _, [], _, _ => rfl
  | state, round, block :: rest, hle, hmem => by
    have hround : round < maxRounds := by
      rw [List.length_cons] at hle
      omega
    rw [idealAbsorb, dite_eq_left hround] at hmem ⊢
    obtain ⟨hports, hstate⟩ := roundPorts_eq_idealRound keys₀ π seed coins hclean
      (coinIndexOf input round hround) state block fun record h ↦
        hmem record (List.mem_append_left _ h)
    rw [absorbInputs, List.flatMap_cons, List.map_append, hstate,
      cells_idealAbsorb_eq input _ (round + 1) rest
        (by rw [List.length_cons] at hle; omega)
        fun record h ↦ hmem record (List.mem_append_right _ h)]
    refine congrArg (· ++ _) ?_
    have hcells : roundCells (coinKeys keys₀ π seed coins) π (state.1 + block, state.2) =
        (roundPorts (coinKeys keys₀ π seed coins) π (state.1 + block, state.2)).map
          ProgramPort.cell :=
      rfl
    rw [hcells, hports, List.map_map]
    exact List.map_congr_left fun record _ ↦ (cell_recordPort record).symm

/-- The cells of the ideal records of an honest query are the cells of its rounds at the coins'
table. -/
theorem cells_idealRecords_eq {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) :
    (idealRecords π coins t).map recordCell =
      (roundsOf (spongePerm (coinKeys keys₀ π seed coins) π) t).flatMap
        (roundCells (coinKeys keys₀ π seed coins) π) := by
  have hle := idealRoundCount_le_maxRounds π seed coins ht
  cases t with
  | inl input =>
    exact cells_idealAbsorb_eq keys₀ π seed coins hclean input 0 0 _
      (by rw [Nat.zero_add]; exact hle) fun record h ↦ List.mem_flatMap.2 ⟨.inl input, ht, h⟩
  | inr call =>
    exact cells_idealAbsorb_eq keys₀ π seed coins hclean call.1 0 0 _
      (by rw [Nat.zero_add, List.length_append, List.length_replicate]; exact hle)
      fun record h ↦ List.mem_flatMap.2 ⟨.inr call, ht, h⟩

/-- **A cell is a cell of a round of the honest calls at the coins' table iff it is a cell of
the ideal history.** -/
theorem mem_honestRoundSet_coinKeys_iff (round : SpongeState) :
    round ∈ honestRoundSet (decomposedTable (coinKeys keys₀ π seed coins, π, seed)) ↔
      ∃ t ∈ queries (coinHashes coins) (honestCallsOf seed),
        round ∈ roundsOf (spongePerm (coinKeys keys₀ π seed coins) π) t := by
  have hq := queries_honestCallsOf_coinTable keys₀ π seed coins hclean
  rw [coinTable_eq] at hq
  simp only [honestRoundSet, Set.mem_ofPred_eq]
  rw [hq, decomposedTable_view]
  exact Iff.rfl

theorem exists_round_iff_mem_cells (c : SpongeCell RateBits CapacityBits) :
    (∃ round ∈ honestRoundSet (decomposedTable (coinKeys keys₀ π seed coins, π, seed)),
        c ∈ roundCells (coinKeys keys₀ π seed coins) π round) ↔
      kindCellOf c ∈ History.cells (idealHistory π seed coins) := by
  simp only [mem_honestRoundSet_coinKeys_iff keys₀ π seed coins hclean, History.cells,
    idealHistory, List.map_flatMap, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨round, ⟨t, ht, hround⟩, hc⟩
    have hmem : c ∈ (idealRecords π coins t).map recordCell := by
      rw [cells_idealRecords_eq keys₀ π seed coins hclean ht]
      exact List.mem_flatMap.2 ⟨round, hround, hc⟩
    obtain ⟨record, hrec, hrc⟩ := List.mem_map.1 hmem
    exact ⟨t, ht, record, hrec, by rw [← hrc, kindCellOf_recordCell]⟩
  · rintro ⟨t, ht, record, hrec, hcell⟩
    have hmem : c ∈ (idealRecords π coins t).map recordCell :=
      List.mem_map.2 ⟨record, hrec, by
        rw [recordCell, hcell]
        exact spongeCellEquiv.right_inv c⟩
    rw [cells_idealRecords_eq keys₀ π seed coins hclean ht] at hmem
    obtain ⟨round, hround, hc⟩ := List.mem_flatMap.1 hmem
    exact ⟨round, ⟨t, ht, hround⟩, hc⟩

/-- **The honest log of the coins' table is empty exactly off the cells of the ideal
history.** -/
theorem honestLog_coinKeys_cell_eq_none_iff (c : SpongeCell RateBits CapacityBits) :
    (honestLog (coinKeys keys₀ π seed coins, π, seed)).cell c = none ↔
      kindCellOf c ∉ History.cells (idealHistory π seed coins) := by
  rw [honestLog, cell_cellsOf, ← exists_round_iff_mem_cells keys₀ π seed coins hclean]
  by_cases h : ∃ round ∈ honestRoundSet (decomposedTable (coinKeys keys₀ π seed coins, π, seed)),
    c ∈ roundCells (coinKeys keys₀ π seed coins) π round
  · rw [ite_eq_left h]
    exact ⟨fun hs ↦ absurd hs (Option.some_ne_none _), fun hn ↦ absurd h hn⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- **The honest log of the coins' table holds a `capacityKeyIn` record of the ideal history
with its value.** -/
theorem honestLog_coinKeys_capacityKeyIn_of_mem {b : RateBits} {slot : CoinSlot}
    {encoding : CapacityBits ≃ CapacityBits} {v : CapacityBits}
    (hrec : (⟨⟨.capacityKeyIn, (slot, b)⟩, encoding, v⟩ :
      Record CoinIndex SpongeKind.Cell SpongeKind.Val) ∈ idealHistory π seed coins) :
    (honestLog (coinKeys keys₀ π seed coins, π, seed)).1 b = some v := by
  have hcell : (honestLog (coinKeys keys₀ π seed coins, π, seed)).cell (.capacityKeyIn b) =
      some (keyValue (coinKeys keys₀ π seed coins) (.capacityKeyIn b)) := by
    rw [honestLog, cell_cellsOf, ite_eq_left ((exists_round_iff_mem_cells keys₀ π seed coins hclean
      (.capacityKeyIn b)).2 (List.mem_map.2 ⟨_, hrec, rfl⟩))]
  have hval := value_honestExploration (coinKeys keys₀ π seed coins) π seed maxVisits
    (by rw [honestExploration_coinTable_eq_idealHistory keys₀ π seed coins hclean]; exact hrec)
  rw [value_mk, tableOfKeys_capacityKeyIn] at hval
  rw [← cell_capacityKeyIn_eq_fst, hcell, keyValue_capacityKeyIn, hval]

end clean

/-! ## Separated coins -/

/-- **Separated coins**: the squeeze cells of distinct squeeze slots are distinct, no squeeze
cell is a `capacityKeyIn` cell of the Keccak-256 pool, and no squeeze slot is a slot of a round
of the pool. -/
structure Separated (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) : Prop where
  injOn : ∀ slot ∈ squeezeSlots seed coins, ∀ slot' ∈ squeezeSlots seed coins,
    squeezeCell coins slot = squeezeCell coins slot' → slot = slot'
  cells : ∀ slot ∈ squeezeSlots seed coins, squeezeCell coins slot ∉ keccakKeyInCells π seed coins
  slots : ∀ slot ∈ squeezeSlots seed coins, ∀ input ∈ honestPool (coinSeeded seed coins),
    ∀ round < (blocks padFirst input).length, ∀ h : round < maxRounds,
      coinIndexOf input round h ≠ slot

section separated

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- The call of a squeeze slot is an honest SHAKE256 query. -/
theorem exists_shake_of_mem_squeezeSlots {slot : CoinSlot}
    (hslot : slot ∈ squeezeSlots seed coins) :
    ∃ call : HashInput × ShakeRead, (.inr call : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) ∧
      (⟨⟨.capacityKeyIn, (slot, squeezeCell coins slot)⟩,
        Equiv.addRight (-coins ⟨.capacityKeyOut, prevSlot slot⟩), squeezeKey coins slot⟩ :
          Record CoinIndex SpongeKind.Cell SpongeKind.Val) ∈ idealRecords π coins (.inr call) := by
  obtain ⟨call, hcall, k, hk, h, rfl⟩ := (mem_squeezeSlots_iff seed coins slot).1 hslot
  obtain ⟨t, ht, hcall⟩ := List.mem_filterMap.1 hcall
  refine ⟨call, ?_, squeezeRecord_mem_idealRecords π coins hk h⟩
  cases t with
  | inl _ => exact absurd hcall (by simp [shakeCallOf])
  | inr call' =>
    cases Option.some.inj hcall
    exact ht

/-- A `capacityKeyIn` cell of the Keccak-256 pool is the cell of a `capacityKeyIn` record of a
pool input. -/
theorem exists_record_of_mem_keccakKeyInCells {b : RateBits}
    (hb : b ∈ keccakKeyInCells π seed coins) :
    ∃ input ∈ honestPool (coinSeeded seed coins), ∃ index encoding v,
      (⟨⟨.capacityKeyIn, (index, b)⟩, encoding, v⟩ :
        Record CoinIndex SpongeKind.Cell SpongeKind.Val) ∈ idealRecords π coins (.inl input) := by
  obtain ⟨input, hin, hmem⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hb)
  obtain ⟨record, hrec, hcell⟩ := List.mem_filterMap.1 hmem
  obtain ⟨⟨kind, index, cell⟩, encoding, v⟩ := record
  cases kind with
  | capacityKeyIn =>
    obtain rfl := Option.some.inj hcell
    exact ⟨input, hin, index, encoding, v, hrec⟩
  | capacityKeyOut => exact absurd hcell (by simp [keyInCellOf])
  | rateKey => exact absurd hcell (by simp [keyInCellOf])

section ofClean

variable (hclean : Clean π seed coins)
include hclean

theorem squeezeCell_injOn_of_clean : ∀ slot ∈ squeezeSlots seed coins,
    ∀ slot' ∈ squeezeSlots seed coins, squeezeCell coins slot = squeezeCell coins slot' →
      slot = slot' := by
  intro slot hslot slot' hslot' heq
  obtain ⟨call, ht, hrec⟩ := exists_shake_of_mem_squeezeSlots π seed coins hslot
  obtain ⟨call', ht', hrec'⟩ := exists_shake_of_mem_squeezeSlots π seed coins hslot'
  have hnodup : ((idealHistory π seed coins).map fun record ↦ record.1.cell).Nodup :=
    idealHistory_cells_nodup π seed coins hclean
  have h := List.inj_on_of_nodup_map hnodup (List.mem_flatMap.2 ⟨_, ht, hrec⟩)
    (List.mem_flatMap.2 ⟨_, ht', hrec'⟩)
    (show (⟨.capacityKeyIn, squeezeCell coins slot⟩ : Σ k, SpongeKind.Cell k) =
      ⟨.capacityKeyIn, squeezeCell coins slot'⟩ by rw [heq])
  have hvisit := (Sigma.mk.inj_iff.1 h).1
  exact (Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hvisit).2)).1

theorem squeezeCell_not_mem_keccakKeyInCells_of_clean : ∀ slot ∈ squeezeSlots seed coins,
    squeezeCell coins slot ∉ keccakKeyInCells π seed coins := by
  intro slot hslot hb
  obtain ⟨call, ht, hrec⟩ := exists_shake_of_mem_squeezeSlots π seed coins hslot
  obtain ⟨input, hin, index, encoding, v, hrec'⟩ :=
    exists_record_of_mem_keccakKeyInCells π seed coins hb
  have hnodup : (((queries (coinHashes coins) (honestCallsOf seed)).flatMap
      (idealRecords π coins)).map fun record ↦ record.1.cell).Nodup :=
    idealHistory_cells_nodup π seed coins hclean
  have hin' : (.inl input : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) :=
    mem_queries_honestCallsOf_of_mem_honestPool (coinSeeded seed coins) hin
  exact ne_of_nodup_flatMap hnodup hin' ht Sum.inl_ne_inr hrec' hrec rfl

theorem squeezeSlot_ne_keccakSlot_of_clean : ∀ slot ∈ squeezeSlots seed coins,
    ∀ input ∈ honestPool (coinSeeded seed coins), ∀ round < (blocks padFirst input).length,
      ∀ h : round < maxRounds, coinIndexOf input round h ≠ slot := by
  intro slot hslot input hin round hround h heq
  obtain ⟨call, ht, hrec⟩ := exists_shake_of_mem_squeezeSlots π seed coins hslot
  have hrec' := keyIn_record_mem_idealAbsorb π coins input 0 0 (blocks padFirst input) round
    hround round h (Nat.zero_add _)
  have hnodup : (((queries (coinHashes coins) (honestCallsOf seed)).flatMap
      (idealRecords π coins)).map fun record ↦ record.1.index).Nodup :=
    indices_idealHistory_nodup π seed coins hclean
  have hin' : (.inl input : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) :=
    mem_queries_honestCallsOf_of_mem_honestPool (coinSeeded seed coins) hin
  refine ne_of_nodup_flatMap hnodup hin' ht Sum.inl_ne_inr hrec' hrec ?_
  show (⟨.capacityKeyIn, coinIndexOf input round h⟩ : Σ k, CoinIndex k) = ⟨.capacityKeyIn, slot⟩
  rw [heq]

/-- **Clean coins are separated.** -/
theorem separated_of_clean : Separated π seed coins where
  injOn := squeezeCell_injOn_of_clean π seed coins hclean
  cells := squeezeCell_not_mem_keccakKeyInCells_of_clean π seed coins hclean
  slots := squeezeSlot_ne_keccakSlot_of_clean π seed coins hclean

end ofClean

/-- The `capacityKeyIn` cells of the pool do not change with the `capacityKeyIn` coin of a
squeeze slot of separated coins. -/
theorem keccakKeyInCells_setKeyIn (hsep : Separated π seed coins) {s : CoinSlot}
    (hs : s ∈ squeezeSlots seed coins) (v : CapacityBits) :
    keccakKeyInCells π seed (setKeyIn coins s v) = keccakKeyInCells π seed coins := by
  unfold keccakKeyInCells
  rw [coinSeeded_setKeyIn]
  congr 1
  refine List.flatMap_congr fun input hin ↦ ?_
  rw [idealRecords_inl_setKeyIn π coins s v input fun round hround h ↦
    hsep.slots s hs input hin round hround h]

/-- **Separation survives a change of the `capacityKeyIn` coin of a squeeze slot.** -/
theorem separated_setKeyIn (hsep : Separated π seed coins) {s : CoinSlot}
    (hs : s ∈ squeezeSlots seed coins) (v : CapacityBits) :
    Separated π seed (setKeyIn coins s v) where
  injOn slot hslot slot' hslot' heq := by
    rw [squeezeSlots_setKeyIn] at hslot hslot'
    rw [squeezeCell_setKeyIn, squeezeCell_setKeyIn] at heq
    exact hsep.injOn slot hslot slot' hslot' heq
  cells slot hslot := by
    rw [squeezeSlots_setKeyIn] at hslot
    rw [squeezeCell_setKeyIn, keccakKeyInCells_setKeyIn π seed coins hsep hs]
    exact hsep.cells slot hslot
  slots slot hslot input hin := by
    rw [squeezeSlots_setKeyIn] at hslot
    rw [coinSeeded_setKeyIn] at hin
    exact hsep.slots slot hslot input hin

end separated

/-! ## The hidden cells of the free-key route -/

/-- **The hidden cells of the free-key route**: the cells of the ideal history other than the
squeeze cells. -/
def squeezeHidden (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) :
    HiddenCells RateBits CapacityBits where
  capacityKeyIn := {b | ⟨.capacityKeyIn, b⟩ ∈ History.cells (idealHistory π seed coins) ∧
    b ∉ squeezeCells seed coins}
  capacityKeyOut := {r | ⟨.capacityKeyOut, r⟩ ∈ History.cells (idealHistory π seed coins)}
  rateKey := {c | ⟨.rateKey, c⟩ ∈ History.cells (idealHistory π seed coins)}

section differ

variable (keys₀ : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)
  (seed : MasterSeed) (coins : Coins) (hclean : Clean π seed coins)
include hclean

/-- The honest log of the coins' table holds the squeeze key at a squeeze cell. -/
theorem honestLog_coinKeys_squeezeCell {slot : CoinSlot} (hslot : slot ∈ squeezeSlots seed coins) :
    (honestLog (coinKeys keys₀ π seed coins, π, seed)).1 (squeezeCell coins slot) =
      some (squeezeKey coins slot) :=
  honestLog_coinKeys_capacityKeyIn_of_mem keys₀ π seed coins hclean
    (squeezeRecord_mem_idealHistory π seed coins hslot)

omit hclean in
/-- The squeeze table holds nothing off the squeeze cells. -/
theorem squeezeTable_fst_of_not_mem {b : RateBits} (hb : b ∉ squeezeCells seed coins) :
    (squeezeTable seed coins).1 b = none := by
  show (if b ∈ squeezeCells seed coins then some (squeezeKeyAt seed coins b)
    else (emptyHardwiredCells RateBits CapacityBits).1 b) = none
  rw [ite_eq_right hb]
  exact cell_emptyHardwiredCells (.capacityKeyIn b)

omit hclean in
/-- The squeeze table holds the squeeze key at a squeeze cell, when the squeeze cells of distinct
squeeze slots are distinct. -/
theorem squeezeTable_fst_squeezeCell
    (hinj : ∀ slot ∈ squeezeSlots seed coins, ∀ slot' ∈ squeezeSlots seed coins,
      squeezeCell coins slot = squeezeCell coins slot' → slot = slot')
    {slot : CoinSlot} (hslot : slot ∈ squeezeSlots seed coins) :
    (squeezeTable seed coins).1 (squeezeCell coins slot) = some (squeezeKey coins slot) := by
  show (if squeezeCell coins slot ∈ squeezeCells seed coins then
    some (squeezeKeyAt seed coins (squeezeCell coins slot))
    else (emptyHardwiredCells RateBits CapacityBits).1 (squeezeCell coins slot)) = _
  rw [ite_eq_left (show squeezeCell coins slot ∈ squeezeCells seed coins from
    Finset.mem_image_of_mem _ hslot), squeezeKeyAt_squeezeCell seed coins hinj hslot]

omit hclean in
theorem squeezeTable_snd (b : RateBits) (c : CapacityBits) :
    (squeezeTable seed coins).2.1 b = none ∧ (squeezeTable seed coins).2.2 c = none :=
  ⟨cell_emptyHardwiredCells (.capacityKeyOut b), cell_emptyHardwiredCells (.rateKey c)⟩

/-- **The honest log of the coins' table and the squeeze table differ within the hidden cells of
the free-key route.** -/
theorem differWithin_honestLog_squeezeTable :
    (honestLog (coinKeys keys₀ π seed coins, π, seed)).DifferWithin (squeezeTable seed coins)
      (squeezeHidden π seed coins) := by
  have hsep := separated_of_clean π seed coins hclean
  refine ⟨fun b hne ↦ ?_, fun r hne ↦ ?_, fun c hne ↦ ?_⟩
  · by_cases hb : b ∈ squeezeCells seed coins
    · exfalso
      obtain ⟨slot, hslot, rfl⟩ := Finset.mem_image.1 hb
      exact hne ((honestLog_coinKeys_squeezeCell keys₀ π seed coins hclean hslot).trans
        (squeezeTable_fst_squeezeCell seed coins hsep.injOn hslot).symm)
    · refine ⟨?_, hb⟩
      rw [squeezeTable_fst_of_not_mem seed coins hb] at hne
      by_contra hnot
      have h := (honestLog_coinKeys_cell_eq_none_iff keys₀ π seed coins hclean
        (.capacityKeyIn b)).2 hnot
      rw [cell_capacityKeyIn_eq_fst] at h
      exact hne h
  · rw [(squeezeTable_snd seed coins r 0).1] at hne
    by_contra hnot
    have h := (honestLog_coinKeys_cell_eq_none_iff keys₀ π seed coins hclean
      (.capacityKeyOut r)).2 hnot
    rw [cell_capacityKeyOut_eq] at h
    exact hne h
  · rw [(squeezeTable_snd seed coins 0 c).2] at hne
    by_contra hnot
    have h := (honestLog_coinKeys_cell_eq_none_iff keys₀ π seed coins hclean
      (.rateKey c)).2 hnot
    rw [cell_rateKey_eq] at h
    exact hne h

/-- The honest log of the coins' table and the squeeze table differ within the hidden cells. -/
theorem differWithin_honestLog_coinTable_squeezeTable :
    (honestLog (coinTable keys₀ π seed coins)).DifferWithin (squeezeTable seed coins)
      (squeezeHidden π seed coins) := by
  rw [coinTable_eq]
  exact differWithin_honestLog_squeezeTable keys₀ π seed coins hclean

end differ

end leanSphincs.Quantum
