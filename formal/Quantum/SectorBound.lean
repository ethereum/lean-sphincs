module

public import Quantum.CellSources
public import Quantum.IdealPublic
public import Quantum.SqueezeHybrid
public import Quantum.PurifiedDomainLazy

@[expose] public section

/-!
# The adaptive bound of the sector weights

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6): the sector weights of the
free-key route (`sectorWeight`, `Quantum/SqueezeHybrid.lean`) summed over the coins. At
admissible coins (`Admissible`: separated, with distinct indices, good fibres of the inner
permutation and good labels), the sector set of a call is split into the inputs at a head cell
(`headSet`, the first blocks of the honest queries: the seed-keyed cells of the seed derivations
and the payload-keyed cells of the Keccak-256 inputs, whose sources lie outside the coins) and
the rest at an ideal public state (`sourcedSet`), by `queryWeight_purified_coinData_eq_public`
(`sectorWeight_le_sourced_add_head`). The sources of the rest are the coins of
`Quantum/CellSources.lean`: the adaptive view lemma (`sum_queryWeight_adaptive_le`) at the
purified programmed runtime, with the lazy sampling of the game by the label of the hardwired
cells, bounds their weights summed over the coins by `sourceRate K` per coin
(`sum_queryWeight_sourcedSet_le`), so the sector weights at admissible coins sum to at most
`sourceRate K` per coin plus the head weights (`sum_sectorWeight_le`).

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Quantum Matrix Finset
open leanSphincs.Keccak (padFirst)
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

/-- **Good labels**: no source coin of an honest query (its `capacityKeyIn` and
`capacityKeyOut` coins, and the rate coins no answer reads) is a base coin or lies in the label
of a `capacityKeyIn` cell of the ideal records of another pool input. -/
def GoodLabels (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) : Prop :=
  ∀ t ∈ queries (coinHashes coins) (honestCallsOf seed), ∀ name : CoinName,
    name ∈ ownCoins (slotFields (inputOf' t)) (occurrenceOf (inputOf' t)) →
    (name.1 ≠ .rateKey ∨ Unread seed coins name.2) →
    name ∉ base ∧ ∀ input ∈ honestPool (coinSeeded seed coins),
      (.inl input : SchemeHashSpec.Domain) ≠ t →
      ∀ port ∈ idealPorts π coins input, ∀ block, port.cell = .capacityKeyIn block →
        name ∉ cellLabel block

/-- **Admissible coins**: separated, with distinct indices, good fibres of the inner permutation
bounded by `K` and good labels. -/
def Admissible (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) (K : ℕ) : Prop :=
  Separated π seed coins ∧ IndicesNodup seed coins ∧ GoodHonestFibers π seed coins K ∧
    GoodLabels π seed coins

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

/-- **Every input of a sourced set names a source**: an undisclosed coin of its query whose value
lies among the candidates. -/
theorem exists_source_of_mem_sourcedSet (coins : Coins) (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × PurifiedState) (hp : p ∈ sourcedSet π seed coins K port) :
    ∃ name ∈ (Finset.univ : Finset CoinName), name ∉ coinLabel p.2.2.1 ∧
      coins name ∈ candidates π seed K port p name coins := by
  obtain ⟨⟨hsep, hnodup, hfib, hlab⟩, hsector, ⟨log, hW⟩, hhead⟩ := hp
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
  refine ⟨name, ?_, ?_, ?_⟩
  · simp only [Finset.mem_univ]
  · -- the source is undisclosed: not a base coin, and in no label of a programmed cell
    have hkind : name.1 ≠ .rateKey ∨ Unread seed coins name.2 := by
      obtain ⟨kind, s⟩ := name
      cases kind with
      | capacityKeyIn => exact Or.inl (by simp)
      | capacityKeyOut => exact Or.inl (by simp)
      | rateKey => exact Or.inr (unread_of_mem_sourceValues π seed coins p.2.1 K cell s hval)
    obtain ⟨hbase, hcells⟩ := hlab t ht name hown hkind
    intro hlabel
    rcases (mem_coinLabel _ name).1 hlabel with hb | ⟨block, hprog, hname⟩
    · exact hbase hb
    · obtain ⟨input, hin, hpub, port', hport', hcell'⟩ :=
        (hW (.capacityKeyIn block)).1 hprog
      refine hcells input hin ?_ port' hport' block hcell' hname
      rintro rfl
      -- the query is a public pool input: its cell would be programmed
      have hports : idealPorts π (coinsAt seed coins p.2) input = idealPorts π coins input :=
        congrArg _ (idealRecords_inl_setKeysOn π coins _ input _ fun s hs round hround h ↦
          hsep.slots s hs input hin round hround h)
      refine absurd hnone ((hW cell).2 ⟨input, hin, hpub, recordPort record, ?_, ?_⟩)
      · rw [← hports]
        exact List.mem_map.2 ⟨record, hrect, rfl⟩
      · rw [cell_recordPort, recordCell, hcelleq]
  · unfold candidates
    rw [hcell]
    exact hval

/-- **The adaptive bound of the sourced weights**: summed over the coins, the sourced weights of
the `j`-th call are at most `sourceRate K` per coin. -/
theorem sum_sourcedWeight_le (j : ℕ) :
    ∑ coins, sourcedWeight π seed coins A K j ≤ sourceRate K * Fintype.card Coins := by
  have h := sum_queryWeight_adaptive_le (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
    (fun s : PurifiedState ↦ coinLabel s.2.1)
    (fun coins : Coins ↦ hardwiredGame (coinData π seed coins) A)
    (fun _ ↦ (SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix)
    (fun _ ↦ posSemidef_init_purified) j (fun port ↦ port.isLeft = true)
    (lazilySampledOn_purifiedHardwiredRuntime_domain .instruments
      (emptyHardwiredCells RateBits CapacityBits) coinLabel (fun _ _ ↦ coinLabel_mono) base
      base_subset_coinLabel () (fun coins ↦ hardwiredGame (coinData π seed coins) A) _
      (fun _ hbase _ _ hagree ↦ agreeUntil_hardwiredGame hbase π seed hagree A) j)
    (fun coins ↦ sourcedSet π seed coins K)
    (fun coins port hport ↦ by
      rcases port with sponge | program
      · exact absurd rfl hport
      · exact sourcedSet_inr π seed coins K program)
    (fun _ _ ↦ (Finset.univ : Finset CoinName)) (candidates π seed K)
    (fun port p name coins value ↦ candidates_update π seed K port p name coins value)
    (fun coins port p hp ↦ exists_source_of_mem_sourcedSet π seed K coins port p hp)
    (sourceRate K) (fun port p coins ↦ sum_card_candidates_le π seed K port p coins)
  refine h.trans (mul_le_mul' le_rfl ?_)
  refine (Finset.sum_le_sum fun _ _ ↦ ofReal_trace_init_purified_le_one).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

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
