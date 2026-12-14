module

public import Quantum.CallsWithinAt
public import Quantum.HeadSourceLabel
public import Quantum.HeadWeight
public import Quantum.IdealValues

@[expose] public section

/-!
# The head calls of the ideal game: undisclosed capacity coins or a programmed path

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the sources of the program flips
(`quantum-security/OPEN-DECISIONS.md` §2). The flips of a signing path are charged at its head
call by the head sets (`pathHeadSet`, `Quantum/HeadWeight.lean`) keyed by the parameter-aware
bit label of the head block. Averaging them over a capacity coin of the path needs that coin to
be undisclosed at the head call (`Quantum/HeadSourceLabel.lean`). This file restricts the head
sets to the states where the capacity coins of the label are undisclosed, and shows that the
ideal game makes its head calls at states where the restriction loses nothing.

* **The capacity part of a label** (`capPart`) and **the undisclosed states** (`disjSet`).
* **The head invariant** (`headInv`): at a `capacityKeyIn` program port, the capacity part of the
  cell's label is undisclosed, or the state is in no head set of that label.
* **Paths already programmed** (`notMem_pathSet_of_holds`): from a state where every cell of a
  path holds its port's value, no flip set of the path is reached, for flip sets of states whose
  cell does not hold the value yet.
* **The labels of head blocks** (`eq_of_cellBits_headBlock_eq`): two pool inputs whose head blocks
  have the same bit label are equal.
* **The game within the head invariant** (`callsWithinAt_hardwiredGameOutcome`): from the pool
  cells of the empty transcript, every head call of the outcome of the ideal game is made inside
  the head invariant; so the head weights equal their restrictions to the undisclosed states
  (`totalWeight_headFamily_eq_disjSet`).

**Status.** No security theorem is proved here.
-/

open Matrix Finset
open scoped ENNReal ComplexOrder Kronecker
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-! ## The capacity part of a label -/

/-- **The capacity part of a bit label**: its bits of capacity coins. -/
def capPart (ℒ : Finset BitSlot) : Finset BitSlot :=
  ℒ.filter fun slot ↦ slot.1.1 ≠ .rateKey

@[simp] theorem capPart_empty : capPart ∅ = ∅ := by
  simp [capPart]

/-- **The states where the capacity part of a label is undisclosed** by the parameter-aware bit
label of the hardwired cells. -/
def disjSet (parameter : PublicParameter) (ℒ : Finset BitSlot) :
    Set (HardwiredRegister RateBits CapacityBits Unit) :=
  {s | Disjoint (capPart ℒ) (coinBitsAt parameter s.2.1)}

theorem disjSet_empty (parameter : PublicParameter) : disjSet parameter ∅ = Set.univ := by
  ext s
  simp [disjSet]

/-! ## The labels of head blocks -/

/-- A capacity bit of the label of a pool input's head block is a bit of one of the input's own
capacity coins. -/
theorem exists_coinIndexOf_of_mem_capPart (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) {slot : BitSlot}
    (hslot : slot ∈ capPart (cellBits (headBlock input))) :
    ∃ (kind : SpongeKind) (r : ℕ) (hr : r < maxRounds), kind ≠ .rateKey ∧
      slot.1 = ⟨kind, coinIndexOf input r hr⟩ := by
  rw [capPart, Finset.mem_filter] at hslot
  obtain ⟨hslot, hkind⟩ := hslot
  obtain ⟨domain, payload, hrange, hlen, rfl⟩ := exists_tweakable_of_mem_honestPool L hin
  rw [cellBits_headBlock_eq _ hrange hlen] at hslot
  unfold slotBits at hslot
  rcases Finset.mem_union.1 hslot with hslot | hslot
  · rw [mem_bitsOf] at hslot
    unfold ownCoins at hslot
    obtain ⟨⟨kind, round⟩, -, hname⟩ := Finset.mem_image.1 hslot
    refine ⟨kind, round.val, round.isLt, ?_, ?_⟩
    · rw [← hname] at hkind
      exact hkind
    · rw [← hname]
      simp only [coinIndexOf, slotFields_tweakableHashInput]
  · exact absurd (kind_eq_rateKey_of_mem_payloadBits hslot) hkind

/-- The `capacityKeyIn` coin of round `0` of a pool input has its bits in the capacity part of
the label of the input's head block. -/
theorem nameBits_capacityKeyIn_subset_capPart (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) :
    nameBits ⟨.capacityKeyIn, coinIndexOf input 0 (Nat.succ_pos _)⟩ ⊆
      capPart (cellBits (headBlock input)) := by
  intro slot hslot
  rw [mem_nameBits] at hslot
  rw [capPart, Finset.mem_filter]
  refine ⟨?_, by rw [hslot]; exact (by decide : SpongeKind.capacityKeyIn ≠ .rateKey)⟩
  obtain ⟨domain, payload, hrange, hlen, rfl⟩ := exists_tweakable_of_mem_honestPool L hin
  rw [cellBits_headBlock_eq _ hrange hlen]
  refine ownBits_subset_slotBits _ _ ?_
  rw [mem_bitsOf, hslot]
  simpa only [coinIndexOf, slotFields_tweakableHashInput] using
    mem_ownCoins (hashDomainFields domain) _ .capacityKeyIn ⟨0, Nat.succ_pos _⟩

/-- **Two pool inputs whose head blocks have the same bit label are equal**: the label holds the
`capacityKeyIn` coin of round `0` of each, at its index; distinct honest indices. -/
theorem eq_of_cellBits_headBlock_eq (coins : Coins) {input input' : HashInput}
    (hin : input ∈ honestPool (coinSeeded 0 coins))
    (hin' : input' ∈ honestPool (coinSeeded 0 coins))
    (h : cellBits (headBlock input) = cellBits (headBlock input')) : input = input' := by
  have hpos : 0 < SpongeKind.capacityKeyIn.bits := by
    show 0 < capacityBits
    unfold capacityBits
    omega
  let slot : BitSlot := ⟨⟨.capacityKeyIn, coinIndexOf input 0 (Nat.succ_pos _)⟩, ⟨0, hpos⟩⟩
  have hslot : slot ∈ capPart (cellBits (headBlock input')) := by
    rw [← h]
    exact nameBits_capacityKeyIn_subset_capPart _ hin ((mem_nameBits _ _).2 rfl)
  obtain ⟨kind, r, hr, -, hname⟩ := exists_coinIndexOf_of_mem_capPart _ hin' hslot
  have hfields : slotFields input = slotFields input' :=
    congrArg (fun name : CoinName ↦ name.2.1) hname
  have hocc : occurrenceOf input = occurrenceOf input' :=
    congrArg (fun name : CoinName ↦ name.2.2.2) hname
  have heq := query_eq_of_fields_eq (indicesNodup 0 coins)
    (inl_mem_queries_of_mem_honestPool coins hin) (inl_mem_queries_of_mem_honestPool coins hin')
    hfields hocc
  rwa [Sum.inl.injEq] at heq

/-! ## Paths already programmed -/

/-- **A programmed path reaches no flip set**: from a state where every cell of a path holds its
port's value, no pulled-back set of the path is reached, for sets of states whose cell does not
hold the port's value yet. -/
theorem notMem_pathSet_of_holds
    (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))
    (hX : ∀ port s, s ∈ X port → s.2.1.cell port.cell ≠ some port.value) :
    ∀ (path : List (ProgramPort RateBits CapacityBits))
      (s : HardwiredRegister RateBits CapacityBits Unit),
      (∀ port ∈ path, s.2.1.cell port.cell = some port.value) → ∀ i, s ∉ pathSet X path i
  | [], _, _, _ => fun h ↦ h
  | port :: rest, s, hs, 0 => fun h ↦ hX port s h (hs port List.mem_cons_self)
  | port :: rest, s, hs, i + 1 => by
    show hardwiredProgramMove port.cell port.value s ∉ pathSet X rest i
    refine notMem_pathSet_of_holds X hX rest _ (fun port' hport' ↦ ?_) i
    show (s.2.1.setCell port.cell (some port.value)).cell port'.cell = some port'.value
    have h₁ := hs port List.mem_cons_self
    rw [← h₁, SpongeDatabaseRegister.setCell_cell_self]
    exact hs port' (List.mem_cons_of_mem _ hport')

/-! ## The head invariant -/

section invariant

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
  (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))

/-- **The head ports**: the `capacityKeyIn` program ports. -/
def HeadPort : HardwiredSpec.Port → Prop
  | .inr (.programCapacityKeyIn _ _) => True
  | _ => False

/-- **The head invariant**: at a `capacityKeyIn` program port, the capacity part of the
parameter-aware label of its cell is undisclosed, or the state is in no head set of that label;
no condition at the other ports. -/
noncomputable def headInv : HardwiredSpec.Port → Set (HardwiredRegister RateBits CapacityBits Unit)
  | .inr (.programCapacityKeyIn b _) =>
    disjSet (coinSeeded seed coins).parameter (cellBitsAt (coinSeeded seed coins).parameter b) ∪
      {s | ∀ i, s ∉ pathHeadSet (cellBitsAt (coinSeeded seed coins).parameter) π seed coins X i
        (cellBitsAt (coinSeeded seed coins).parameter b)}
  | _ => Set.univ

/-- The head block of a pool input carries the parameter. -/
theorem carriesParameter_headBlock_of_mem {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins)) :
    CarriesParameter (coinSeeded seed coins).parameter (headBlock input) := by
  obtain ⟨domain, payload, -, -, rfl⟩ := exists_tweakable_of_mem_honestPool _ hin
  exact carriesParameter_headBlock _ domain payload

/-- **A head call of a pool input is within the head invariant** at hardwired cells whose
programmed cells are the cells of the ideal ports of the pool inputs satisfying a predicate, with
ideal values, under the non-head condition and distinct cells in the ideal history, for flip sets
of states whose cell does not hold the port's value yet. If the input satisfies the predicate,
its path is programmed and reaches no flip set; otherwise every programmed cell is another
input's, and the input's capacity coins are undisclosed. -/
theorem mem_headInv_head (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    (hX : ∀ port s, s ∈ X port → s.2.1.cell port.cell ≠ some port.value)
    (P : HashInput → Prop) {W : HardwiredCells RateBits CapacityBits}
    (hW : ∀ cell, W.cell cell ≠ none ↔ ∃ t ∈ honestPool (coinSeeded seed coins), P t ∧
      ∃ port ∈ idealPorts π coins t, port.cell = cell)
    (hval : IdealValued π seed coins W) {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins)) (v : CapacityBits)
    (s : HardwiredRegister RateBits CapacityBits Unit) (hs : s.2.1 = W) :
    s ∈ headInv π seed coins X (.inr (.programCapacityKeyIn (headBlock input) v)) := by
  have hpar : (coinSeeded 0 coins).parameter = (coinSeeded seed coins).parameter :=
    parameter_coinSeeded_seed coins 0 seed
  have hpool : honestPool (coinSeeded seed coins) = honestPool (coinSeeded 0 coins) :=
    honestPool_coinSeeded_seed coins seed 0
  have hlab : ∀ {t : HashInput}, t ∈ honestPool (coinSeeded seed coins) →
      cellBitsAt (coinSeeded seed coins).parameter (headBlock t) = cellBits (headBlock t) :=
    fun ht ↦ cellBitsAt_of_carries (carriesParameter_headBlock_of_mem seed coins ht)
  by_cases hP : P input
  · refine Or.inr fun i hmem ↦ ?_
    obtain ⟨D, D', t, ht, hl, hpath⟩ := hmem
    have ht' := batchInputs_subset_honestPool _ _ _ ht
    rw [hlab ht', hlab hin] at hl
    obtain rfl := eq_of_cellBits_headBlock_eq coins (hpool ▸ ht') (hpool ▸ hin) hl
    refine notMem_pathSet_of_holds X hX _ s (fun port hport ↦ ?_) i hpath
    rw [hs]
    exact hval.cell_eq_value π seed coins hnodup hin hport ((hW _).2 ⟨t, hin, hP, port, hport, rfl⟩)
  · refine Or.inl ?_
    show Disjoint (capPart (cellBitsAt (coinSeeded seed coins).parameter (headBlock input)))
      (coinBitsAt (coinSeeded seed coins).parameter s.2.1)
    rw [hlab hin, hs, ← hpar]
    refine Finset.disjoint_left.2 fun slot hslot hlabel ↦ ?_
    obtain ⟨kind, r, hr, hkind, hname⟩ := exists_coinIndexOf_of_mem_capPart _ hin hslot
    have hdisj := disjoint_nameBits_capacity_coinBitsAt π coins hgood (hpool ▸ hin)
      (W := W) (fun cell hcell ↦ by
        obtain ⟨t, ht, hPt, port, hport, hc⟩ := (hW cell).1 hcell
        exact ⟨t, hpool ▸ ht, fun h ↦ hP (h ▸ hPt), port, hport, hc⟩) hkind hr
    exact Finset.disjoint_left.1 hdisj ((mem_nameBits _ _).2 hname) hlabel

end invariant

/-! ## The ports of a path have distinct cells -/

section cells

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **The ports of a pool input's path have distinct cells** when the ideal history's cells are
distinct: the path's records are a part of the history. -/
theorem nodup_cells_idealPorts (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {input : HashInput} (hin : input ∈ honestPool (coinSeeded seed coins)) :
    ((idealPorts π coins input).map ProgramPort.cell).Nodup := by
  have hsub : List.Sublist (idealRecords π coins (.inl input)) (idealHistory π seed coins) := by
    unfold idealHistory
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem
      (List.mem_map_of_mem (mem_honestQueries_of_mem_honestPool seed coins hin))
  have h₁ : ((idealRecords π coins (.inl input)).map fun record ↦ record.1.cell).Nodup :=
    (hsub.map _).nodup hnodup
  have h₂ : ((idealRecords π coins (.inl input)).map recordCell).Nodup := by
    refine List.Nodup.of_map kindCellOf ?_
    rw [List.map_map]
    convert h₁ using 2
    funext record
    exact kindCellOf_recordCell record
  unfold idealPorts
  rw [List.map_map]
  convert h₂ using 2
  funext record
  exact cell_recordPort record

/-- **The later ports of a pool input's path are within the head invariant everywhere**: a later
`capacityKeyIn` cell of the path is not the head block's (distinct cells), so it does not carry
the parameter (the non-head condition) and its label is empty. -/
theorem mem_headInv_tail
    (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))
    (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup) {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins)) {head : ProgramPort RateBits CapacityBits}
    {tail : List (ProgramPort RateBits CapacityBits)}
    (hpath : idealPorts π coins input = head :: tail) {port : ProgramPort RateBits CapacityBits}
    (hport : port ∈ tail) (s : HardwiredRegister RateBits CapacityBits Unit) :
    s ∈ headInv π seed coins X (.inr port) := by
  cases port with
  | programCapacityKeyIn b v =>
    refine Or.inl ?_
    have hpool : honestPool (coinSeeded seed coins) = honestPool (coinSeeded 0 coins) :=
      honestPool_coinSeeded_seed coins seed 0
    have hcarry : ¬ CarriesParameter (coinSeeded seed coins).parameter b := by
      intro hc
      rw [← parameter_coinSeeded_seed coins 0 seed] at hc
      have hb := hgood input (hpool ▸ hin) _ (hpath ▸ List.mem_cons_of_mem _ hport) b rfl hc
      obtain ⟨rest, hrest⟩ := idealPorts_eq_cons π coins input
      rw [hpath] at hrest
      obtain ⟨rfl, -⟩ := List.cons.inj hrest
      have hnd := nodup_cells_idealPorts π seed coins hnodup hin
      rw [hpath, List.map_cons, List.nodup_cons] at hnd
      refine hnd.1 (List.mem_map.2 ⟨_, hport, ?_⟩)
      show SpongeCell.capacityKeyIn b = SpongeCell.capacityKeyIn (headBlock input)
      rw [hb]
    show s ∈ disjSet _ _
    rw [cellBitsAt_of_not_carries hcarry, disjSet_empty]
    trivial
  | programCapacityKeyOut _ _ => trivial
  | programRateKey _ _ => trivial

end cells

/-! ## The programmed runtime of the ideal game within the head invariant -/

section game

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
  (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))

/-- **The cells of the ideal ports of the pool inputs satisfying a predicate**, with ideal
values. -/
def PoolCells (P : HashInput → Prop) (W : HardwiredCells RateBits CapacityBits) : Prop :=
  (∀ cell, W.cell cell ≠ none ↔ ∃ t ∈ honestPool (coinSeeded seed coins), P t ∧
    ∃ port ∈ idealPorts π coins t, port.cell = cell) ∧ IdealValued π seed coins W

/-- A program of the programmed runtime calling only sponge and read ports keeps a property of
the hardwired cells; it makes no head call. -/
theorem callsWithinAt_spongeOrRead (S : Set (HardwiredCells RateBits CapacityBits))
    {W : QReg → Type} {A : QReg} {x : QuantumComp LocalSig.instruments.{0} HardwiredSpec W A}
    (hx : CallsOnly spongeOrRead x) :
    CallsWithinAt (programmedRuntime RateBits CapacityBits ()) HeadPort
      (headInv π seed coins X) {s : HardwiredRegister RateBits CapacityBits Unit | s.2.1 ∈ S} x
      (fun _ _ ↦ {s : HardwiredRegister RateBits CapacityBits Unit | s.2.1 ∈ S}) :=
  callsWithinAt_of_callsOnly spongeOrRead _
    (fun port hport ↦ by
      cases port with
      | inl _ => exact id
      | inr port => exact absurd hport (not_spongeOrRead_inr port))
    (fun port hport r _ hσ ↦ by
      cases port with
      | inl port => exact querySupportedOn_programmedRuntime_step_inl () port r S hσ
      | inr port => exact absurd hport (not_spongeOrRead_inr port)) hx

/-- A program call from hardwired cells in `S` sets its cell in some cells of `S`, within the
head invariant when its states are. -/
theorem callsWithinAt_programCall {B : QReg} (S : Set (HardwiredCells RateBits CapacityBits))
    (port : ProgramPort RateBits CapacityBits)
    (hInv : ∀ s : HardwiredRegister RateBits CapacityBits Unit, s.2.1 ∈ S →
      s ∈ headInv π seed coins X (.inr port)) :
    CallsWithinAt (programmedRuntime RateBits CapacityBits ()) HeadPort
      (headInv π seed coins X) {s : HardwiredRegister RateBits CapacityBits Unit | s.2.1 ∈ S}
      (programCall (B := B) port)
      (fun _ _ ↦ {s : HardwiredRegister RateBits CapacityBits Unit |
        ∃ W ∈ S, s.2.1 = W.setCell port.cell (some port.value)}) := by
  refine callsWithinAt_bind₂ (callsWithinAt_query₂ _ _ _ _ _ (fun _ s hs ↦ hInv s hs)
    fun r _ hσ ↦ querySupportedOn_programmedRuntime_step_inr () port r S hσ) fun _ ↦ ?_
  exact callsWithinAt_bind₂ (callsWithinAt_act _ _) fun _ ↦ callsWithinAt_pure₂ _ _ _ subset_rfl

/-- The program calls of a list of ports within the head invariant everywhere, from hardwired
cells in `S`, end at the cells of `S` programmed by the ports. -/
theorem callsWithinAt_programCalls {B : QReg} :
    ∀ (ports : List (ProgramPort RateBits CapacityBits))
      (S : Set (HardwiredCells RateBits CapacityBits)),
      (∀ port ∈ ports, ∀ s, s ∈ headInv π seed coins X (.inr port)) →
      CallsWithinAt (programmedRuntime RateBits CapacityBits ()) HeadPort
        (headInv π seed coins X) {s : HardwiredRegister RateBits CapacityBits Unit | s.2.1 ∈ S}
        (programCalls (B := B) ports)
        (fun _ _ ↦ {s : HardwiredRegister RateBits CapacityBits Unit |
          ∃ W ∈ S, s.2.1 = programmed W ports})
  | [], S, _ => by
    rw [programCalls]
    exact callsWithinAt_pure₂ _ _ _ fun s hs ↦ ⟨s.2.1, hs, rfl⟩
  | port :: rest, S, hInv => by
    rw [programCalls]
    refine callsWithinAt_bind₂ (callsWithinAt_programCall π seed coins X S port
      fun s _ ↦ hInv port List.mem_cons_self s) fun _ ↦ ?_
    refine (callsWithinAt_programCalls rest
      {W' | ∃ W ∈ S, W' = W.setCell port.cell (some port.value)}
      fun p hp ↦ hInv p (List.mem_cons_of_mem _ hp)).mono (fun s hs ↦ hs) fun _ _ s hs ↦ ?_
    obtain ⟨W', ⟨W, hW, rfl⟩, hs⟩ := hs
    exact ⟨W, hW, by rw [hs, programmed_cons]⟩

/-- **The program calls of a list of pool inputs are within the head invariant**, from the cells
of the ideal ports of the pool inputs satisfying a predicate, with ideal values, to the cells of
those and of the list's inputs: at each input's head call the head invariant holds
(`mem_headInv_head`), the later calls of its path are within it everywhere
(`mem_headInv_tail`). -/
theorem callsWithinAt_programCalls_flatMap (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    (hX : ∀ port s, s ∈ X port → s.2.1.cell port.cell ≠ some port.value) {B : QReg} :
    ∀ (inputs : List HashInput) (P : HashInput → Prop),
      (∀ input ∈ inputs, input ∈ honestPool (coinSeeded seed coins)) →
      CallsWithinAt (programmedRuntime RateBits CapacityBits ()) HeadPort
        (headInv π seed coins X)
        {s : HardwiredRegister RateBits CapacityBits Unit | PoolCells π seed coins P s.2.1}
        (programCalls (B := B) (inputs.flatMap (idealPorts π coins)))
        (fun _ _ ↦ {s : HardwiredRegister RateBits CapacityBits Unit |
          PoolCells π seed coins (fun t ↦ P t ∨ t ∈ inputs) s.2.1})
  | [], P, _ => by
    rw [List.flatMap_nil, programCalls]
    refine callsWithinAt_pure₂ _ _ _ fun s hs ↦ ⟨fun cell ↦ ?_, hs.2⟩
    rw [hs.1 cell]
    simp
  | input :: rest, P, hin => by
    have hinput := hin input List.mem_cons_self
    obtain ⟨tail, htail⟩ := idealPorts_eq_cons π coins input
    rw [List.flatMap_cons, programCalls_append, htail, programCalls]
    rw [QuantumComp₂.bind_assoc]
    refine callsWithinAt_bind₂ (callsWithinAt_programCall π seed coins X
      {W | PoolCells π seed coins P W} _ fun s hs ↦ ?_) fun _ ↦ ?_
    · exact mem_headInv_head π seed coins X hgood hnodup hX P hs.1 hs.2 hinput _ s rfl
    refine callsWithinAt_bind₂ ((callsWithinAt_programCalls π seed coins X tail
      {W' | ∃ W ∈ {W | PoolCells π seed coins P W}, W' = W.setCell
        (ProgramPort.programCapacityKeyIn (headBlock input)
          (coins ⟨.capacityKeyIn, coinIndexOf input 0 (Nat.succ_pos _)⟩)).cell
        (some (ProgramPort.programCapacityKeyIn (headBlock input)
          (coins ⟨.capacityKeyIn, coinIndexOf input 0 (Nat.succ_pos _)⟩)).value)}
      fun port hport s ↦ mem_headInv_tail π seed coins X hgood hnodup hinput htail hport s).mono
        (fun s hs ↦ hs) fun _ _ s hs ↦ hs)
      fun _ ↦ ?_
    refine (callsWithinAt_programCalls_flatMap hgood hnodup hX rest
      (fun t ↦ P t ∨ t = input) fun t ht ↦ hin t (List.mem_cons_of_mem _ ht)).mono ?_ ?_
    · rintro s ⟨W', ⟨W, hW, rfl⟩, hs⟩
      have hprog : s.2.1 = programmed W (idealPorts π coins input) := by
        rw [hs, htail, programmed_cons]
      refine ⟨fun cell ↦ ?_, ?_⟩
      · rw [hprog, cell_programmed_ne_none_iff, hW.1 cell]
        constructor
        · rintro (⟨t, ht, hPt, port, hport, hc⟩ | ⟨port, hport, hc⟩)
          · exact ⟨t, ht, Or.inl hPt, port, hport, hc⟩
          · exact ⟨input, hinput, Or.inr rfl, port, hport, hc⟩
        · rintro ⟨t, ht, hPt | rfl, port, hport, hc⟩
          · exact Or.inl ⟨t, ht, hPt, port, hport, hc⟩
          · exact Or.inr ⟨port, hport, hc⟩
      · rw [hprog]
        exact idealValued_programmed π seed coins _ (fun port hport ↦ ⟨input, hinput, hport⟩)
          hW.2
    · intro _ _ s hs
      refine ⟨fun cell ↦ ?_, hs.2⟩
      rw [hs.1 cell]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨t, ht, (hPt | rfl) | hrest, port, hport, hc⟩
        · exact ⟨t, ht, Or.inl hPt, port, hport, hc⟩
        · exact ⟨t, ht, Or.inr (Or.inl rfl), port, hport, hc⟩
        · exact ⟨t, ht, Or.inr (Or.inr hrest), port, hport, hc⟩
      · rintro ⟨t, ht, hPt | rfl | hrest, port, hport, hc⟩
        · exact ⟨t, ht, Or.inl (Or.inl hPt), port, hport, hc⟩
        · exact ⟨t, ht, Or.inl (Or.inr rfl), port, hport, hc⟩
        · exact ⟨t, ht, Or.inr hrest, port, hport, hc⟩

/-- The register states whose hardwired cells are the cells of the ideal ports of the pool inputs
public at the transcript `log`, with ideal values. -/
def poolAt (log : SigningLog Message SigningAnswer) :
    Set (HardwiredRegister RateBits CapacityBits Unit) :=
  {s | PoolCells π seed coins
    ((coinSeeded seed coins).PublicInput (disclosedLog (coinSeeded seed coins) log)) s.2.1}

/-- The register states of `poolAt` at some transcript. -/
def poolStates : Set (HardwiredRegister RateBits CapacityBits Unit) :=
  {s | ∃ log : SigningLog Message SigningAnswer, s ∈ poolAt π seed coins log}

/-- **A signing request is within the head invariant**, from the pool cells of the transcript to
those of the transcript extended by the request and its answer. -/
theorem callsWithinAt_hardwiredSigningAnswer (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    (hX : ∀ port s, s ∈ X port → s.2.1.cell port.cell ≠ some port.value)
    (lr : LoggedRequest) (E : QReg) {A : QReg} (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    CallsWithinAt (programmedRuntime RateBits CapacityBits ()) HeadPort
      (headInv π seed coins X) (poolAt π seed coins lr.1)
      (hardwiredSigningAnswer (coinData π seed coins) lr E ℓ)
      (fun _ l ↦ poolAt π seed coins (lr.1 ++ [⟨lr.2, l.2⟩])) := by
  unfold hardwiredSigningAnswer
  refine callsWithinAt_bind₂ (callsWithinAt_act _ _) fun _ ↦ ?_
  refine callsWithinAt_bind₂ (T := fun _ _ ↦ poolAt π seed coins lr.1) ?_ fun digest ↦ ?_
  · exact callsWithinAt_spongeOrRead π seed coins X {W | PoolCells π seed coins
      ((coinSeeded seed coins).PublicInput (disclosedLog (coinSeeded seed coins) lr.1)) W}
      (callsOnly_spongeOrRead_digestReads (coinData π seed coins) lr.2)
  rw [coinData_batch]
  refine callsWithinAt_bind₂ (callsWithinAt_programCalls_flatMap π seed coins X hgood hnodup hX
    _ _ fun t ht ↦ batchInputs_subset_honestPool _ _ _ ht) fun _ ↦ ?_
  refine callsWithinAt_pure₂ _ _ _ fun s hs ↦ ⟨fun cell ↦ ?_, hs.2⟩
  rw [hs.1 cell]
  simp only [(coinSeeded seed coins).publicInput_iff_of_subset
    (disclosedLog_subset_append _ lr.1 [⟨lr.2, signAnswerOf (coinData π seed coins) digest⟩])]

/-- **The challenged adversary is within the head invariant**, from the pool cells of any
transcript. -/
theorem callsWithinAt_hardwiredChallenged (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    (hX : ∀ port s, s ∈ X port → s.2.1.cell port.cell ≠ some port.value) {α : Type} :
    ∀ {A B : QReg} (y : QComp SchemeSpec A B α) (plain : SigningLog Message (Option Signature))
      (log : SigningLog Message SigningAnswer),
      CallsWithinAt (programmedRuntime RateBits CapacityBits ()) HeadPort
        (headInv π seed coins X) (poolAt π seed coins log)
        (hardwiredChallenged (coinData π seed coins)
          (logRequests₂ (withSigningLogFrom plain y) log))
        (fun _ _ ↦ poolStates π seed coins) := by
  intro A B y
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    intro plain log
    rw [logRequests₂_withSigningLogFrom_pure, hardwiredChallenged_pure_data]
    exact callsWithinAt_pure₂ _ _ _ fun s hs ↦ ⟨log, hs⟩
  | primBind A B o k ih =>
    intro plain log
    rw [logRequests₂_withSigningLogFrom_primBind, hardwiredChallenged_primBind_data]
    exact .primBind _ _ _ _ fun b ↦ ih b plain log
  | queryBind A B i E ℓ k ih =>
    cases i with
    | permutation p =>
      intro plain log
      rw [logRequests₂_withSigningLogFrom_permutation, hardwiredChallenged_permutation₂_data]
      refine callsWithinAt_bind₂ (T := fun _ _ ↦ poolAt π seed coins log) ?_
        fun _ ↦ ih () plain log
      exact callsWithinAt_spongeOrRead π seed coins X {W | PoolCells π seed coins
        ((coinSeeded seed coins).PublicInput (disclosedLog (coinSeeded seed coins) log)) W}
        (callsOnly_spongeOrRead_liftedCall _ p E ℓ)
    | signing r =>
      intro plain log
      rw [logRequests₂_withSigningLogFrom_signing, hardwiredChallenged_signing_data]
      refine callsWithinAt_bind₂
        (callsWithinAt_hardwiredSigningAnswer π seed coins X hgood hnodup hX (log, r) E ℓ)
        fun a ↦ ?_
      exact ih a.1 (plain ++ [⟨r, a.1⟩]) (log ++ [⟨r, a⟩])

/-- **The outcome of the ideal game is within the head invariant**, from the pool cells of the
empty transcript. -/
theorem callsWithinAt_hardwiredGameOutcome (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    (hX : ∀ port s, s ∈ X port → s.2.1.cell port.cell ≠ some port.value)
    (A : SchemeAdversary) :
    CallsWithinAt (programmedRuntime RateBits CapacityBits ()) HeadPort
      (headInv π seed coins X) (poolAt π seed coins [])
      (hardwiredGameOutcome (coinData π seed coins) A) (fun _ _ ↦ poolStates π seed coins) := by
  let _ : ShakeTable := shakeTableOfView π
  rw [hardwiredGameOutcome, coinData_inner, coinData_publicKey]
  refine callsWithinAt_bind₂
    (callsWithinAt_hardwiredChallenged π seed coins X hgood hnodup hX
      (A (coinSeeded seed coins).publicKey) [] []) fun run ↦ ?_
  refine callsWithinAt_bind₂ (T := fun _ _ ↦ poolStates π seed coins) ?_ fun _ ↦ ?_
  · exact callsWithinAt_spongeOrRead π seed coins X {W | ∃ log : SigningLog Message SigningAnswer,
      PoolCells π seed coins
        ((coinSeeded seed coins).PublicInput (disclosedLog (coinSeeded seed coins) log)) W}
      (callsOnly_spongeOrRead_verifyReads π _ _ _)
  exact callsWithinAt_pure₂ _ _ _ subset_rfl

/-- The initial state of the programmed runtime is at the pool cells of the empty transcript. -/
theorem querySupportedOn_init_poolAt {A : Type} [Fintype A] [DecidableEq A]
    (ρ : Matrix A A ℂ) :
    QuerySupportedOn (fun q : A × HardwiredRegister RateBits CapacityBits Unit ↦ q.2)
      (poolAt π seed coins []) (ρ ⊗ₖ (programmedRuntime RateBits CapacityBits ()).init.matrix) := by
  show QuerySupportedOn _ _ (ρ ⊗ₖ (SubState.basis (hardwiredStart
    (emptyHardwiredCells RateBits CapacityBits) ())).matrix)
  rw [SubState.matrix_basis]
  exact querySupportedOn_kronecker_single ρ
    ⟨idealPublic_nil π seed coins, idealValued_empty π seed coins⟩

/-- **The head weights of the ideal game are their restrictions to the undisclosed states**: the
head call of a cell is made at a state of the head invariant, where a state of a head set of the
cell's label has the capacity part of that label undisclosed. -/
theorem totalWeight_headFamily_eq_disjSet (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    (hX : ∀ port s, s ∈ X port → s.2.1.cell port.cell ≠ some port.value)
    (A : SchemeAdversary) (i : Fin (3 * maxRounds)) :
    (programmedRuntime RateBits CapacityBits ()).totalWeight .instruments
        (fun port ↦ diagonalMass (headFamily (fun b ↦ pathHeadSet
          (cellBitsAt (coinSeeded seed coins).parameter) π seed coins X i
          (cellBitsAt (coinSeeded seed coins).parameter b)) port))
        (hardwiredGameOutcome (coinData π seed coins) A)
        ((SubState.basis ()).matrix ⊗ₖ (programmedRuntime RateBits CapacityBits ()).init.matrix) =
      (programmedRuntime RateBits CapacityBits ()).totalWeight .instruments
        (fun port ↦ diagonalMass (headFamily (fun b ↦ pathHeadSet
          (cellBitsAt (coinSeeded seed coins).parameter) π seed coins X i
          (cellBitsAt (coinSeeded seed coins).parameter b) ∩
            disjSet (coinSeeded seed coins).parameter
              (cellBitsAt (coinSeeded seed coins).parameter b)) port))
        (hardwiredGameOutcome (coinData π seed coins) A)
        ((SubState.basis ()).matrix ⊗ₖ (programmedRuntime RateBits CapacityBits ()).init.matrix) :=
  totalWeight_eq_of_callsWithinAt .instruments _ _
    (fun port hport σ hσ ↦ by
      cases port with
      | inl _ => exact absurd hport id
      | inr port =>
        cases port with
        | programCapacityKeyIn b v =>
          rw [diagonalMass_inter_of_supportedOn _ hσ,
            diagonalMass_inter_of_supportedOn (headFamily _ (.inr (.programCapacityKeyIn b v))) hσ]
          congr 1
          ext p
          simp only [headFamily, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hp, hinv⟩
            refine ⟨⟨hp, ?_⟩, hinv⟩
            rcases hinv with hd | hn
            · exact hd
            · exact absurd hp (hn i)
          · rintro ⟨⟨hp, -⟩, hinv⟩
            exact ⟨hp, hinv⟩
        | programCapacityKeyOut _ _ => exact absurd hport id
        | programRateKey _ _ => exact absurd hport id)
    (fun port hport σ ↦ by
      cases port with
      | inl _ => rfl
      | inr port =>
        cases port with
        | programCapacityKeyIn _ _ => exact absurd trivial hport
        | programCapacityKeyOut _ _ => rfl
        | programRateKey _ _ => rfl)
    (callsWithinAt_hardwiredGameOutcome π seed coins X hgood hnodup hX A)
    (querySupportedOn_init_poolAt π seed coins _)

end game

end leanSphincs.Quantum

end
