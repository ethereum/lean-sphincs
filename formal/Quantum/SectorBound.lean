module

public import Quantum.CellSources
public import Quantum.IdealPublic
public import Quantum.SqueezeHybrid
public import Quantum.PurifiedDomainLazy
public import Quantum.NonHeads
public import Quantum.BitGame
public import Quantum.TupleSources

@[expose] public section

/-!
# The adaptive bound of the sector weights

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6): the sector weights of the
free-key route (`sectorWeight`, `Quantum/SqueezeHybrid.lean`) summed over the coins. At
admissible coins (`Admissible`: separated, with distinct indices, good fibres of the inner
permutation and the non-head condition of `Quantum/NonHeads.lean`), the sector set of a call
is split into the inputs at a head cell (`headSet`, the first blocks of the honest queries: the
seed-keyed cells of the seed derivations and the payload-keyed cells of the Keccak-256 inputs,
whose sources lie outside the coins) and the rest at an ideal public state (`sourcedSet`), by
`queryWeight_purified_coinData_eq_public`
(`sectorWeight_le_sourced_add_head`). The sources of the rest are the coins of
`Quantum/CellSources.lean`, taken bit by bit: the adaptive view lemma at the bit level
(`sum_queryWeight_adaptive_le_tuple`) at the purified programmed runtime, with the lazy sampling
of the game by the parameter-aware bit label of the hardwired cells
(`lazilySampledOn_purified_coinBitsAt`), bounds their weights summed over the coins by
`sourceRate K` per coin (`sum_sourcedWeight_le`). A source coin is no base coin, and its bits lie
in the label of no programmed cell (`exists_source_of_mem_sourcedSet`): under the non-head
condition a programmed cell carrying the parameter is the head block of a public pool input,
whose own coins are those of the source's query only if the query is that input (distinct
indices, and then the cell would be programmed), and whose payload bits are owned by positions
while a source's bits have no owner (a `capacityKeyIn` or `capacityKeyOut` coin, or the rate
coin of a round before the last). So the sector weights at admissible coins sum to at most
`sourceRate K` per coin plus the head weights (`sum_sectorWeight_le`).

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Quantum Matrix Finset
open leanSphincs.Keccak (padFirst shakePadFirst)
open scoped Kronecker ENNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable [Params]

namespace SufCma

/-! ## The cell a call looks at -/

/-- The cell the input of a sponge or read port looks at; none for a program port. -/
def inputCell : ∀ port : HardwiredSpec.Port,
    HardwiredSpec.In port × PurifiedState → Option (SpongeCell RateBits CapacityBits)
  | .inl (.inl .capacityKeyIn), p => some (.capacityKeyIn p.1.1)
  | .inl (.inl .capacityKeyOut), p => some (.capacityKeyOut p.1.1)
  | .inl (.inl .rateKey), p => some (.rateKey p.1.1)
  | .inl (.inr (.readCapacityKeyIn block _)), _ => some (.capacityKeyIn block)
  | .inl (.inr (.readCapacityKeyOut rateMid _)), _ => some (.capacityKeyOut rateMid)
  | .inl (.inr (.readRateKey capacity _)), _ => some (.rateKey capacity)
  | .inr _, _ => none

/-- A cell among hidden cells. -/
def hiddenHas (hidden : HiddenCells RateBits CapacityBits) :
    SpongeCell RateBits CapacityBits → Prop
  | .capacityKeyIn block => block ∈ hidden.capacityKeyIn
  | .capacityKeyOut rateMid => rateMid ∈ hidden.capacityKeyOut
  | .rateKey capacity => capacity ∈ hidden.rateKey

/-- **The purified hidden sets, by the cell the call looks at**: the cell is hidden and not
hardwired. -/
theorem mem_hiddenPurified_iff (hidden : HiddenCells RateBits CapacityBits)
    (port : HardwiredSpec.Port) (p : HardwiredSpec.In port × PurifiedState) :
    p ∈ hiddenPurified hidden port ↔
      ∃ cell, inputCell port p = some cell ∧ hiddenHas hidden cell ∧ p.2.2.1.cell cell = none := by
  rcases port with ((_ | _ | _) | (⟨block, update⟩ | ⟨rateMid, update⟩ | ⟨capacity, update⟩)) |
    program
  · exact ⟨fun h ↦ ⟨_, rfl, h.1, h.2⟩, fun ⟨_, hc, h₁, h₂⟩ ↦ by cases hc; exact ⟨h₁, h₂⟩⟩
  · exact ⟨fun h ↦ ⟨_, rfl, h.1, h.2⟩, fun ⟨_, hc, h₁, h₂⟩ ↦ by cases hc; exact ⟨h₁, h₂⟩⟩
  · exact ⟨fun h ↦ ⟨_, rfl, h.1, h.2⟩, fun ⟨_, hc, h₁, h₂⟩ ↦ by cases hc; exact ⟨h₁, h₂⟩⟩
  · exact ⟨fun h ↦ ⟨_, rfl, h.1, h.2⟩, fun ⟨_, hc, h₁, h₂⟩ ↦ by cases hc; exact ⟨h₁, h₂⟩⟩
  · exact ⟨fun h ↦ ⟨_, rfl, h.1, h.2⟩, fun ⟨_, hc, h₁, h₂⟩ ↦ by cases hc; exact ⟨h₁, h₂⟩⟩
  · exact ⟨fun h ↦ ⟨_, rfl, h.1, h.2⟩, fun ⟨_, hc, h₁, h₂⟩ ↦ by cases hc; exact ⟨h₁, h₂⟩⟩
  · exact ⟨fun h ↦ (Set.notMem_empty _ h).elim, fun ⟨_, hc, _⟩ ↦ by cases hc⟩

theorem spongeCellOf_kindCellOf (cell : SpongeCell RateBits CapacityBits) :
    spongeCellOf (kindCellOf cell) = cell := by
  cases cell <;> rfl

/-- The sector sets of a program port are empty. -/
theorem sectorOn_hiddenPurified_inr (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (coins : Coins) (program : ProgramPort RateBits CapacityBits) :
    sectorOn (squeezeSlots seed coins) (fun c ↦ hiddenPurified (squeezeHidden π seed c)) coins
      (.inr program) = ∅ :=
  Set.eq_empty_of_forall_notMem fun p hp ↦
    Set.notMem_empty (p.1, p.2.2) (show (p.1, p.2.2) ∈ (∅ : Set _) from hp)

/-! ## Admissible coins -/

/-- **Admissible coins**: separated, with distinct indices, good fibres of the inner permutation
bounded by `K` and the non-head condition. -/
def Admissible (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) (K : ℕ) : Prop :=
  Separated π seed coins ∧ IndicesNodup seed coins ∧ GoodHonestFibers π seed coins K ∧
    GoodNonHeads π coins

open scoped Classical in
/-- A rate coin among the source values of a cell is read by no answer. -/
theorem unread_of_mem_sourceValues (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (coins : Coins) (keys : KeyTriple RateBits CapacityBits) (K : ℕ)
    (cell : SpongeCell RateBits CapacityBits) (s : CoinSlot) {v : RateBits}
    (h : v ∈ sourceValues π seed coins keys K cell ⟨.rateKey, s⟩) : Unread seed coins s := by
  cases cell with
  | capacityKeyIn x =>
    by_contra hs
    change v ∈ (if Unread seed coins s then _ else (∅ : Finset RateBits)) at h
    rw [ite_eq_right hs] at h
    exact Finset.notMem_empty _ h
  | capacityKeyOut y => exact absurd h (Finset.notMem_empty _)
  | rateKey capacity => exact absurd h (Finset.notMem_empty _)

/-- The ideal records of a Keccak-256 input do not change with the `capacityKeyIn` coins of
slots outside its rounds. -/
theorem idealRecords_inl_setKeysOn (π : Equiv.Perm SpongeState) (coins : Coins)
    (f : CoinSlot → CapacityBits) (input : HashInput) (Q : Finset CoinSlot)
    (hQ : ∀ s ∈ Q, ∀ round < (blocks padFirst input).length, ∀ h : round < maxRounds,
      coinIndexOf input round h ≠ s) :
    idealRecords π (setKeysOn Q coins f) (.inl input) = idealRecords π coins (.inl input) := by
  induction Q using Finset.induction_on with
  | empty => rw [setKeysOn_empty]
  | insert s Q hs ih =>
    rw [setKeysOn_insert hs, idealRecords_inl_setKeyIn π _ s _ input
      (hQ s (Finset.mem_insert_self s Q))]
    exact ih fun s' hs' ↦ hQ s' (Finset.mem_insert_of_mem hs')

/-! ## The sector sets split -/

section sets

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **The coins a basis state is measured at**: the coins of the sum with the `capacityKeyIn`
coins of the squeeze slots read off the keys the state carries at the squeeze cells. -/
noncomputable def coinsAt (s : PurifiedState) : Coins :=
  setKeysOn (squeezeSlots seed coins) coins fun slot ↦
    s.1.1 (squeezeCell coins slot) + coins ⟨.capacityKeyOut, prevSlot slot⟩

theorem reconstructed_coinsAt (s : PurifiedState) :
    Reconstructed seed coins s.1 (coinsAt seed coins s) :=
  reconstructed_setKeysOn seed coins s.1

/-- The input of a call looks at a head cell. -/
def IsHead (port : HardwiredSpec.Port) (p : HardwiredSpec.In port × PurifiedState) : Prop :=
  ∃ block ∈ headCells seed coins, inputCell port p = some (.capacityKeyIn block)

/-- The sector sets of the free-key route (`sectorWeight`). -/
noncomputable def sectorSetOf (port : HardwiredSpec.Port) :
    Set (HardwiredSpec.In port × PurifiedState) :=
  sectorOn (squeezeSlots seed coins) (fun c ↦ hiddenPurified (squeezeHidden π seed c)) coins port

theorem sectorSetOf_inr (program : ProgramPort RateBits CapacityBits) :
    sectorSetOf π seed coins (.inr program) = ∅ :=
  sectorOn_hiddenPurified_inr π seed coins program

/-- **The sourced sets**: the sector sets at admissible coins, at the ideal public states, off
the head cells. -/
def sourcedSet (K : ℕ) (port : HardwiredSpec.Port) : Set (HardwiredSpec.In port × PurifiedState) :=
  {p | Admissible π seed coins K ∧ p ∈ sectorSetOf π seed coins port ∧
    p.2 ∈ idealPublicStates π seed coins ∧ ¬ IsHead seed coins port p}

theorem sourcedSet_inr (K : ℕ) (program : ProgramPort RateBits CapacityBits) :
    sourcedSet π seed coins K (.inr program) = ∅ :=
  Set.eq_empty_of_forall_notMem fun p hp ↦ by
    have h := hp.2.1
    rw [sectorSetOf_inr] at h
    exact h

/-- **The head sets**: the sector sets at the head cells. -/
def headSet (port : HardwiredSpec.Port) : Set (HardwiredSpec.In port × PurifiedState) :=
  {p | p ∈ sectorSetOf π seed coins port ∧ IsHead seed coins port p}

variable (A : SchemeAdversary)

/-- **The head weight** of a call: the weight of the head set. -/
noncomputable def headWeight (j : ℕ) : ℝ≥0∞ :=
  (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()).queryWeight .instruments
    (fun port ↦ diagonalMass (headSet π seed coins port))
    (hardwiredGame (coinData π seed coins) A)
    ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) j

/-- The weight of the sourced sets of a call. -/
noncomputable def sourcedWeight (K : ℕ) (j : ℕ) : ℝ≥0∞ :=
  (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()).queryWeight .instruments
    (fun port ↦ diagonalMass (sourcedSet π seed coins K port))
    (hardwiredGame (coinData π seed coins) A)
    ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) j

/-- The initial state of the purified programmed runtime of the game is positive
semidefinite. -/
theorem posSemidef_init_purified :
    ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix).PosSemidef :=
  ((SubState.basis ()).prod (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()).init).posSemidef

/-- The initial state has trace at most one. -/
theorem ofReal_trace_init_purified_le_one :
    ENNReal.ofReal (Complex.re (Matrix.trace ((SubState.basis ()).matrix ⊗ₖ
      (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix))) ≤ 1 :=
  (ENNReal.ofReal_le_ofReal (SubState.trace_re_le_one ((SubState.basis ()).prod
    (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init))).trans_eq ENNReal.ofReal_one

open scoped Classical in
/-- **The sector weight at admissible coins is at most the sourced weight plus the head
weight.** -/
theorem sectorWeight_le_sourced_add_head (K : ℕ) (j : ℕ) :
    (if Admissible π seed coins K then sectorWeight π seed A coins j else 0) ≤
      sourcedWeight π seed coins A K j +
        (if Admissible π seed coins K then headWeight π seed coins A j else 0) := by
  by_cases hadm : Admissible π seed coins K
  · rw [ite_eq_left hadm, ite_eq_left hadm]
    unfold sectorWeight sourcedWeight headWeight
    rw [queryWeight_purified_coinData_eq_public π seed coins _ A _ (fun port hport ↦ by
      rcases port with sponge | program
      · exact absurd rfl hport
      · exact sectorOn_hiddenPurified_inr π seed coins program)]
    refine (queryWeight_mono _ _ (fun port σ _ ↦ (diagonalMass_mono ?_ σ).trans
      (diagonalMass_union_le _ _ σ)) _ (posSemidef_init_purified) j).trans
      (queryWeight_add _ _ _ _ _ _ j).le
    rintro p ⟨hp, hpub⟩
    by_cases hhead : IsHead seed coins port p
    · exact Or.inr ⟨hp, hhead⟩
    · exact Or.inl ⟨hadm, hp, hpub, hhead⟩
  · rw [ite_eq_right hadm, ite_eq_right hadm]
    exact zero_le

end sets

/-! ## The adaptive bound of the sourced weights -/

section adaptive

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary) (K : ℕ)

/-- The candidates for a coin's value under which a call looks at a hidden cell of the coin's
round: the source values of the cell the call looks at, at the keys the state carries. -/
noncomputable def candidates (port : HardwiredSpec.Port) (p : HardwiredSpec.In port × PurifiedState)
    (name : CoinName) (coins : Coins) : Finset (SpongeKind.Val name.1) :=
  match inputCell port p with
  | some cell => sourceValues π seed coins p.2.1 K cell name
  | none => ∅

/-- The candidates do not change with the coin itself. -/
theorem candidates_update (port : HardwiredSpec.Port) (p : HardwiredSpec.In port × PurifiedState)
    (name : CoinName) (coins : Coins) (value : SpongeKind.Val name.1) :
    candidates π seed K port p name (Function.update coins name value) =
      candidates π seed K port p name coins := by
  unfold candidates
  rcases hcell : inputCell port p with _ | cell
  · rfl
  · obtain ⟨kind, s⟩ := name
    cases kind with
    | capacityKeyIn => exact sourceValues_setKeyIn π seed coins p.2.1 K cell s value
    | capacityKeyOut => exact sourceValues_setKeyOut π seed coins p.2.1 K cell s value
    | rateKey => exact sourceValues_setRateKey π seed coins p.2.1 K cell s value

/-- The candidates over all coin names weigh at most the source rate. -/
theorem sum_card_candidates_le (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × PurifiedState) (coins : Coins) :
    ∑ name ∈ (Finset.univ : Finset CoinName),
      ((candidates π seed K port p name coins).card : ℝ≥0∞) *
        (Fintype.card (SpongeKind.Val name.1) : ℝ≥0∞)⁻¹ ≤ sourceRate K := by
  unfold candidates
  rcases hcell : inputCell port p with _ | cell
  · simp
  · exact sum_card_sourceValues_le π seed coins p.2.1 K cell

/-! ## The sources at the bit level -/

/-- The bits of two coins are the same only for one coin. -/
theorem nameBits_injective : Function.Injective nameBits := fun name name' h ↦ by
  have hpos : 0 < name.1.bits := by
    obtain ⟨kind, _⟩ := name
    cases kind <;> simp [SpongeKind.bits, capacityBits, rateBits]
  have hmem : (⟨name, ⟨0, hpos⟩⟩ : BitSlot) ∈ nameBits name' := by
    rw [← h]
    exact (mem_nameBits _ _).2 rfl
  exact (mem_nameBits _ _).1 hmem

instance instDecidableEqBitSlotSector : DecidableEq BitSlot := inferInstance

/-- **The sources of every call**: the bits of each coin. Irreducible, so that nothing unfolds
the image over the coin names. -/
@[irreducible] noncomputable def nameSources : Finset (Finset BitSlot) :=
  (Finset.univ : Finset CoinName).image nameBits

theorem mem_nameSources (name : CoinName) : nameBits name ∈ nameSources := by
  unfold nameSources
  rw [Finset.mem_image]
  exact ⟨name, by simp only [Finset.mem_univ], rfl⟩

open scoped Classical in
/-- **The admissible tuples at a set of bits**: when the set is the bits of a coin, the tuples
the candidates of the coin spell; none otherwise. -/
noncomputable def nameTuples (baseBits : (s : bitsOf base) → ZMod 2) (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × PurifiedState) (S : Finset BitSlot) (bits : BitSlot → ZMod 2) :
    Finset ((s : S) → ZMod 2) :=
  Finset.univ.filter fun tuple ↦ ∃ name, nameBits name = S ∧
    ∃ v ∈ candidates π seed K port p name (toCoins (updateOn (bitsOf base) bits baseBits)),
      tuple = restrictOn S (coinBit (Function.update
        (toCoins (updateOn (bitsOf base) bits baseBits)) name v))

/-- The coins of the bits updated on the bits of a coin are the coins updated at the coin. -/
theorem toCoins_updateOn_nameBits (baseBits : (s : bitsOf base) → ZMod 2)
    (bits : BitSlot → ZMod 2) (name : CoinName) (tuple : (s : nameBits name) → ZMod 2) :
    toCoins (updateOn (bitsOf base) (updateOn (nameBits name) bits tuple) baseBits) =
      Function.update (toCoins (updateOn (bitsOf base) bits baseBits)) name
        (toCoins (updateOn (bitsOf base) (updateOn (nameBits name) bits tuple) baseBits) name) := by
  symm
  refine Function.update_eq_iff.2 ⟨rfl, fun name' hne ↦ ?_⟩
  simp only [toCoins]
  congr 1
  funext i
  by_cases hb : (⟨name', i⟩ : BitSlot) ∈ bitsOf base
  · rw [updateOn_apply_of_mem _ _ _ hb, updateOn_apply_of_mem _ _ _ hb]
  · rw [updateOn_apply_of_notMem _ _ _ hb, updateOn_apply_of_notMem _ _ _ hb,
      updateOn_apply_of_notMem _ _ _ fun h ↦ hne ((mem_nameBits _ _).1 h)]

/-- The admissible tuples do not change with the bits of the set. -/
theorem nameTuples_updateOn (baseBits : (s : bitsOf base) → ZMod 2) (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × PurifiedState) (S : Finset BitSlot) (bits : BitSlot → ZMod 2)
    (tuple : (s : S) → ZMod 2) :
    nameTuples π seed K baseBits port p S (updateOn S bits tuple) =
      nameTuples π seed K baseBits port p S bits := by
  unfold nameTuples
  refine Finset.filter_congr fun t _ ↦ exists_congr fun name ↦ and_congr_right fun hS ↦ ?_
  subst hS
  rw [toCoins_updateOn_nameBits baseBits bits name tuple, candidates_update]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Function.update_idem]

/-- The admissible tuples at the bits of a coin are spelled by its candidates. -/
theorem nameTuples_subset (baseBits : (s : bitsOf base) → ZMod 2) (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × PurifiedState) (name : CoinName) (bits : BitSlot → ZMod 2) :
    nameTuples π seed K baseBits port p (nameBits name) bits ⊆
      (candidates π seed K port p name (toCoins (updateOn (bitsOf base) bits baseBits))).image
        fun v ↦ restrictOn (nameBits name) (coinBit (Function.update
          (toCoins (updateOn (bitsOf base) bits baseBits)) name v)) := by
  intro tuple htuple
  unfold nameTuples at htuple
  obtain ⟨-, name', hS, v, hv, rfl⟩ := Finset.mem_filter.1 htuple
  obtain rfl := nameBits_injective hS
  exact Finset.mem_image.2 ⟨v, hv, rfl⟩

/-- The tuples at the bits of a coin are as many as the values of the coin. -/
theorem card_tuples_nameBits (name : CoinName) :
    Fintype.card ((s : nameBits name) → ZMod 2) = Fintype.card (SpongeKind.Val name.1) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_nameBits]
  obtain ⟨kind, _⟩ := name
  cases kind
  · exact card_capacityBits.symm
  · exact card_capacityBits.symm
  · exact card_rateBits.symm

open scoped Classical in
/-- **The admissible tuples over all sources weigh at most the source rate.** -/
theorem sum_card_nameTuples_le (baseBits : (s : bitsOf base) → ZMod 2)
    (port : HardwiredSpec.Port) (p : HardwiredSpec.In port × PurifiedState)
    (bits : BitSlot → ZMod 2) :
    ∑ S ∈ nameSources, ((nameTuples π seed K baseBits port p S bits).card : ℝ≥0∞) *
      (Fintype.card ((s : S) → ZMod 2) : ℝ≥0∞)⁻¹ ≤ sourceRate K := by
  unfold nameSources
  rw [Finset.sum_image fun name _ name' _ h ↦ nameBits_injective h]
  refine (Finset.sum_le_sum fun name _ ↦ ?_).trans
    (sum_card_candidates_le π seed K port p (toCoins (updateOn (bitsOf base) bits baseBits)))
  rw [card_tuples_nameBits]
  refine mul_le_mul' (Nat.cast_le.2 ?_) le_rfl
  exact (Finset.card_le_card (nameTuples_subset π seed K baseBits port p name bits)).trans
    Finset.card_image_le

open scoped Classical in
/-- **Every input of a sourced set has a source at the bit level**: the bits of an undisclosed
coin of its query (no base coin, and in the label of no programmed cell) on which the bits spell
a candidate. -/
theorem exists_source_of_mem_sourcedSet (baseBits : (s : bitsOf base) → ZMod 2)
    (bits : BitSlot → ZMod 2) (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × PurifiedState)
    (hp : p ∈ sourcedSet π seed (toCoins (updateOn (bitsOf base) bits baseBits)) K port) :
    ∃ S ∈ nameSources, (∀ s ∈ S, s ∉ coinBitsAt (baseParameter seed baseBits) p.2.2.1) ∧
      restrictOn S bits ∈ nameTuples π seed K baseBits port p S bits := by
  set coins := toCoins (updateOn (bitsOf base) bits baseBits) with hcoins
  obtain ⟨⟨hsep, hnodup, hfib, hgood⟩, hsector, ⟨log, hW⟩, hhead⟩ := hp
  have hc := reconstructed_coinsAt seed coins p.2
  obtain ⟨cell, hcell, hhas, hnone⟩ := (mem_hiddenPurified_iff _ port p).1 hsector
  -- the cell is a cell of the ideal history at the reconstructed coins
  have hmem : kindCellOf cell ∈ History.cells (idealHistory π seed (coinsAt seed coins p.2)) := by
    cases cell with
    | capacityKeyIn block => exact hhas.1
    | capacityKeyOut rateMid => exact hhas
    | rateKey capacity => exact hhas
  obtain ⟨record, hrec, hreccell⟩ := List.mem_map.1 hmem
  have hsq : ∀ s ∈ squeezeSlots seed coins,
      record.1.cell ≠ ⟨.capacityKeyIn, squeezeCell coins s⟩ := by
    intro s hs heq
    rw [hreccell] at heq
    cases cell with
    | capacityKeyIn block =>
      have hblock : block = squeezeCell coins s := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
      refine hhas.2 ?_
      show block ∈ squeezeCells seed (coinsAt seed coins p.2)
      rw [hc.squeezeCells_eq]
      exact Finset.mem_image.2 ⟨s, hs, hblock.symm⟩
    | capacityKeyOut rateMid => exact SpongeKind.noConfusion (Sigma.mk.inj_iff.1 heq).1
    | rateKey capacity => exact SpongeKind.noConfusion (Sigma.mk.inj_iff.1 heq).1
  have hhd : ∀ block ∈ headCells seed coins, record.1.cell ≠ ⟨.capacityKeyIn, block⟩ := by
    intro block hblock heq
    rw [hreccell] at heq
    cases cell with
    | capacityKeyIn block' =>
      have hb : block' = block := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
      exact hhead ⟨block, hblock, by rw [hcell, hb]⟩
    | capacityKeyOut rateMid => exact SpongeKind.noConfusion (Sigma.mk.inj_iff.1 heq).1
    | rateKey capacity => exact SpongeKind.noConfusion (Sigma.mk.inj_iff.1 heq).1
  have hcelleq : spongeCellOf record.1.cell = cell := by
    rw [hreccell, spongeCellOf_kindCellOf]
  have hsrc := exists_source' π hnodup hc hfib hrec hsq hhd hcelleq
  obtain ⟨t, ht, hrect, name, hown, hval⟩ := hsrc
  obtain ⟨kind, round, rfl⟩ := (mem_ownCoins_iff _ _ name).1 hown
  have hkind : kind ≠ .rateKey ∨
      Unread seed coins (slotFields (inputOf' t), round, occurrenceOf (inputOf' t)) := by
    cases kind with
    | capacityKeyIn => exact Or.inl (by simp)
    | capacityKeyOut => exact Or.inl (by simp)
    | rateKey => exact Or.inr (unread_of_mem_sourceValues π seed coins p.2.1 K cell _ hval)
  -- a rate coin among the sources: a round before the last of a Keccak-256 query
  have hrate : kind = .rateKey → ∃ (input : HashInput) (domain : HashDomain)
      (payload : HashInput), t = .inl input ∧ domain.InRange ∧
        input = tweakableHashInput (coinSeeded seed coins).parameter domain payload ∧
        round.val < lastRound domain := by
    intro hk
    subst hk
    have hunread :
        Unread seed coins (slotFields (inputOf' t), round, occurrenceOf (inputOf' t)) := by
      rcases hkind with hk' | h
      · exact absurd rfl hk'
      · exact h
    have hlt := hunread t ht rfl rfl
    rcases t with input | ⟨input, read⟩
    · have hpool : input ∈ honestPool (coinSeeded seed coins) :=
        List.mem_filterMap.2 ⟨_, ht, rfl⟩
      obtain ⟨domain, payload, hrange, hlen, rfl⟩ := exists_tweakable_of_mem_honestPool _ hpool
      refine ⟨_, domain, payload, rfl, hrange, rfl, ?_⟩
      have h := hlt
      simp only [readStart, length_blocks_tweakableHashInput _ _ hlen, Nat.add_sub_cancel] at h
      exact h
    · exfalso
      obtain ⟨parameter, domain, rfl, -⟩ := exists_keygenHashInput_read_of_mem_queries coins seed ht
      have h0 : readStart (.inr (keygenHashInput parameter domain seed, read)) = 0 := by
        show (blocks shakePadFirst _).length - 1 = 0
        rw [blocks_of_lt _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide)]
        rfl
      rw [h0] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
  -- the source is no base coin
  have hbase : (⟨kind, (slotFields (inputOf' t), round, occurrenceOf (inputOf' t))⟩ : CoinName) ∉
      base := by
    intro hb
    have hk := kind_eq_rateKey_of_mem_base hb
    obtain ⟨input, domain, payload, rfl, hrange, rfl, hlt⟩ := hrate hk
    subst hk
    simp only [inputOf', slotFields_tweakableHashInput] at hb
    exact rateKey_notMem_base hrange hlt round.isLt _ hb
  refine ⟨nameBits ⟨kind, (slotFields (inputOf' t), round, occurrenceOf (inputOf' t))⟩,
    mem_nameSources _, ?_, ?_⟩
  · -- the bits of the source lie in the label of no programmed cell
    intro s hs hlabel
    have hs1 := (mem_nameBits _ _).1 hs
    rcases (mem_cellsLabel _ _ s).1 hlabel with hb | ⟨block, hprog, hblock⟩
    · refine hbase ?_
      rw [← hs1]
      exact (mem_bitsOf _ _).1 hb
    by_cases hcar : CarriesParameter (baseParameter seed baseBits) block
    · rw [cellBitsAt_of_carries hcar] at hblock
      obtain ⟨input', hin', hpub', port', hport', hcell'⟩ := (hW (.capacityKeyIn block)).1 hprog
      have hP : baseParameter seed baseBits = (coinSeeded 0 coins).parameter := by
        rw [← parameter_updateOn seed baseBits bits, parameter_coinSeeded_seed]
      rw [hP] at hcar
      have hin0 : input' ∈ honestPool (coinSeeded 0 coins) := by
        rw [honestPool_coinSeeded_seed coins 0 seed]
        exact hin'
      obtain rfl := hgood input' hin0 port' hport' block hcell' hcar
      obtain ⟨domain', hrange', hfields', hslot⟩ := (mem_cellBits _ _).1 hblock
      rw [cellFields_headBlock_of_mem_honestPool _ hin'] at hfields'
      rw [cellOccurrence_headBlock_of_mem_honestPool _ hin'] at hslot
      unfold slotBits at hslot
      rcases Finset.mem_union.1 hslot with hown' | hpay
      · -- the own bits of the input: the query is the input, and its cell is programmed
        have hown'' : (⟨kind, (slotFields (inputOf' t), round, occurrenceOf (inputOf' t))⟩ :
            CoinName) ∈ ownCoins (hashDomainFields domain') (occurrenceOf input') := by
          rw [← hs1]
          exact (mem_bitsOf _ _).1 hown'
        obtain ⟨hf, ho⟩ := fields_eq_of_mem_ownCoins hown hown''
        have hq' := mem_queries_honestCallsOf_of_mem_honestPool _ hin'
        obtain rfl : t = .inl input' :=
          query_eq_of_fields_eq hnodup ht hq' (by rw [hf, hfields']; rfl) ho
        have hports : idealPorts π (coinsAt seed coins p.2) input' = idealPorts π coins input' :=
          congrArg _ (idealRecords_inl_setKeysOn π coins _ input' _ fun s hs round hround h ↦
            hsep.slots s hs input' hin' round hround h)
        refine absurd hnone ((hW cell).2 ⟨input', hin', hpub', recordPort record, ?_, ?_⟩)
        · rw [← hports]
          exact List.mem_map.2 ⟨record, hrect, rfl⟩
        · rw [cell_recordPort, recordCell, hcelleq]
      · -- a payload bit of the input: owned by a position, while the source's bits have no owner
        have hpos : ∃ q, PositionInRange q ∧ s ∈ positionBits q := by
          rcases SeededHashes.poolInput_of_mem_honestPool (coinSeeded seed coins) hin' with
            ⟨domain'', hs'', hinput⟩ | ⟨lay, tree, leaf, counter, -, -, -, hinput⟩
          · have hd : ∀ lay tree leaf, domain'' ≠ .encoding lay tree leaf :=
              fun lay tree leaf h ↦ by
                subst h
                exact hs''
            have hfd : hashDomainFields domain' = hashDomainFields domain'' := by
              rw [hfields', hinput]
              exact slotFields_tweakableHashInput _ _ _
            have hdd : domain' = domain'' := by
              have h1 := domainOfFields_hashDomainFields domain' hrange'
              rw [hfd, domainOfFields_hashDomainFields domain''
                (SeededHashes.inRange_of_inTable hs'')] at h1
              exact (Option.some.inj h1).symm
            subst hdd
            obtain ⟨q, -, hq, hsq⟩ := exists_of_mem_payloadBits hs'' (payloadIn_true hd) hpay
            exact ⟨q, hq, hsq⟩
          · have hfd : hashDomainFields domain' = hashDomainFields (.encoding lay tree leaf) := by
              rw [hfields', hinput]
              exact slotFields_tweakableHashInput _ _ _
            have hdd : domain' = .encoding lay tree leaf := by
              have h1 := domainOfFields_hashDomainFields domain' hrange'
              rw [hfd, domainOfFields_hashDomainFields (.encoding lay tree leaf) trivial] at h1
              exact (Option.some.inj h1).symm
            subst hdd
            exact ⟨_, keyMessagePosition_inRange lay tree leaf, hpay⟩
        obtain ⟨q, hq, hsq⟩ := hpos
        have howner := ownerOf_of_mem_positionBits hq hsq
        obtain ⟨sname, i⟩ := s
        simp only at hs1
        subst hs1
        cases kind with
        | capacityKeyIn => exact Option.some_ne_none q (howner.symm.trans rfl)
        | capacityKeyOut => exact Option.some_ne_none q (howner.symm.trans rfl)
        | rateKey =>
          obtain ⟨input, domain, payload, rfl, hrange, rfl, hlt⟩ := hrate rfl
          have hnone' : ownerOf ⟨⟨.rateKey, (slotFields (inputOf' (.inl
              (tweakableHashInput (coinSeeded seed coins).parameter domain payload))), round,
                occurrenceOf (inputOf' (.inl (tweakableHashInput
                  (coinSeeded seed coins).parameter domain payload))))⟩, i⟩ = none := by
            show coinOwner _ _ = none
            simp only [coinOwner, inputOf', slotFields_tweakableHashInput,
              domainOfFields_hashDomainFields domain hrange]
            split_ifs with h1 h2
            · exact absurd h2 (ne_of_lt hlt)
            · rfl
            · rfl
          rw [hnone'] at howner
          exact Option.some_ne_none q howner.symm
    · rw [cellBitsAt_of_not_carries hcar] at hblock
      exact Finset.notMem_empty _ hblock
  · -- the bits spell the coin's value, a candidate
    unfold nameTuples
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, _, rfl, coins _, ?_, ?_⟩
    · unfold candidates
      rw [hcell]
      exact hval
    · rw [Function.update_eq_self]
      funext s
      show bits s.1 = coinBit coins s.1
      rw [hcoins, coinBit_toCoins, updateOn_apply_of_notMem]
      intro hb
      have h1 := (mem_bitsOf _ _).1 hb
      rw [(mem_nameBits _ _).1 s.2] at h1
      exact hbase h1

open scoped Classical in
/-- **The sourced weights at a fixed assignment of the base, summed over the bits**: at most
the source rate per assignment of the bits. -/
theorem sum_sourcedWeight_updateOn_le (baseBits : (s : bitsOf base) → ZMod 2) (j : ℕ) :
    ∑ bits : BitSlot → ZMod 2,
        sourcedWeight π seed (toCoins (updateOn (bitsOf base) bits baseBits)) A K j ≤
      sourceRate K * Fintype.card (BitSlot → ZMod 2) := by
  have h := sum_queryWeight_adaptive_le_tuple (Slot := BitSlot) (Value := fun _ ↦ ZMod 2)
    (purifiedHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits) ())
    .instruments (fun s ↦ coinBitsAt (baseParameter seed baseBits) s.2.1)
    (bitsGameAt π seed A baseBits)
    (fun _ ↦ (SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix)
    (fun _ ↦ posSemidef_init_purified) j (fun port ↦ port.isLeft = true)
    (lazilySampledOn_purified_coinBitsAt _ π seed A baseBits _ j)
    (fun bits port ↦ sourcedSet π seed (toCoins (updateOn (bitsOf base) bits baseBits)) K port)
    (fun bits port hport ↦ by
      rcases port with sponge | program
      · exact absurd rfl hport
      · exact sourcedSet_inr π seed _ K program)
    (fun _ _ ↦ nameSources) (nameTuples π seed K baseBits)
    (fun port p S bits tuple ↦ nameTuples_updateOn π seed K baseBits port p S bits tuple)
    (fun bits port p hp ↦ exists_source_of_mem_sourcedSet π seed K baseBits bits port p hp)
    (sourceRate K) (fun port p bits ↦ sum_card_nameTuples_le π seed K baseBits port p bits)
  unfold bitsGameAt bitsGame at h
  unfold sourcedWeight
  refine h.trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' le_rfl ofReal_trace_init_purified_le_one).trans_eq (mul_one _))

/-- **The adaptive bound of the sourced weights**: summed over the coins, the sourced weights of
the `j`-th call are at most `sourceRate K` per coin. -/
theorem sum_sourcedWeight_le (j : ℕ) :
    ∑ coins, sourcedWeight π seed coins A K j ≤ sourceRate K * Fintype.card Coins := by
  rw [Fintype.card_congr coinsBitsEquiv, ← Fintype.sum_equiv coinsBitsEquiv.symm
    (fun bits ↦ sourcedWeight π seed (toCoins bits) A K j) _ fun _ ↦ rfl]
  exact sum_le_of_sum_updateOn_le (bitsOf base) _ _ fun baseBits ↦
    sum_sourcedWeight_updateOn_le π seed A K baseBits j

open scoped Classical in
/-- **The sector weights at admissible coins**: summed over the coins, at most `sourceRate K`
per coin plus the head weights. -/
theorem sum_sectorWeight_le (j : ℕ) :
    ∑ coins, (if Admissible π seed coins K then sectorWeight π seed A coins j else 0) ≤
      sourceRate K * Fintype.card Coins +
        ∑ coins, (if Admissible π seed coins K then headWeight π seed coins A j else 0) :=
  calc ∑ coins, (if Admissible π seed coins K then sectorWeight π seed A coins j else 0)
      ≤ ∑ coins, (sourcedWeight π seed coins A K j +
          if Admissible π seed coins K then headWeight π seed coins A j else 0) :=
        Finset.sum_le_sum fun coins _ ↦ sectorWeight_le_sourced_add_head π seed coins A K j
    _ = ∑ coins, sourcedWeight π seed coins A K j +
          ∑ coins, (if Admissible π seed coins K then headWeight π seed coins A j else 0) :=
        Finset.sum_add_distrib
    _ ≤ sourceRate K * Fintype.card Coins +
          ∑ coins, (if Admissible π seed coins K then headWeight π seed coins A j else 0) :=
        add_le_add (sum_sourcedWeight_le π seed A K j) le_rfl

end adaptive

end SufCma

end leanSphincs.Quantum
