module

public import Quantum.ReadAgreement

@[expose] public section

/-!
# The hardwired values are the ideal records' values

Slice S4 of `quantum-security/qrpm-design.md` (§7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2). The ideal public cells (`IdealPublic`) say which
cells the ideal game has hardwired; this file says what they hold.

* **Ideal values** (`IdealValued`): every hardwired cell holds the value of an ideal program
  port of a pool input at that cell. The empty cells have ideal values, and programming an
  ideal port of a pool input keeps them (`idealValued_empty`, `idealValued_setCell`,
  `idealValued_programmed`); the batches of the ideal data program only such ports, so the
  ideal game ends at states with ideal values (`callsWithin_purified_hardwiredGameOutcome_valued`).
* **The ideal ports are consistent** when the ideal history's cells are distinct
  (`idealPorts_eq_of_cell_eq`, the condition counted by `fraction_not_cellsNodup_le`): two ideal
  ports of pool inputs at one cell are the same port, as both come from records of the ideal
  history. So at ideal values every hardwired cell of an ideal port holds that port's value
  (`IdealValued.cell_eq_value`).
* **The final states of the game** (`winFreeMass_eq_valued`, `cell_eq_value_of_mem_winValuedSet`):
  the mass of a win outside `H` is its mass at ideal public states with ideal values and an
  agreeing read log, and there, with distinct cells in the ideal history, every cell of an
  ideal port of a pool input of the verifier's trace holds the port's value, in the register
  and, when logged, in the verifier's read log.

**Status.** The union view's answer at a pool input of the trace is not yet shown to be the coin
hash, and the classification of `win ∧ ¬H` is a later part. No security theorem is proved here.
-/

open Matrix Finset
open scoped Kronecker ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-! ## Ideal values -/

section values

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **Ideal values**: every hardwired cell holds the value of an ideal program port of a pool
input at that cell. -/
def IdealValued (W : HardwiredCells RateBits CapacityBits) : Prop :=
  ∀ cell, W.cell cell ≠ none →
    ∃ input ∈ honestPool (coinSeeded seed coins), ∃ port ∈ idealPorts π coins input,
      port.cell = cell ∧ W.cell port.cell = some port.value

theorem idealValued_empty : IdealValued π seed coins (emptyHardwiredCells RateBits CapacityBits) :=
  fun cell h ↦ absurd (cell_emptyHardwiredCells cell) h

/-- Programming an ideal port of a pool input keeps ideal values. -/
theorem idealValued_setCell {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealValued π seed coins W) {port : ProgramPort RateBits CapacityBits}
    (hport : ∃ input ∈ honestPool (coinSeeded seed coins), port ∈ idealPorts π coins input) :
    IdealValued π seed coins (W.setCell port.cell (some port.value)) := by
  intro cell hcell
  by_cases h : port.cell = cell
  · obtain ⟨input, hin, hmem⟩ := hport
    exact ⟨input, hin, port, hmem, h, SpongeDatabaseRegister.cell_setCell_self _ _ _⟩
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ (Ne.symm h)] at hcell
    obtain ⟨input, hin, port', hmem, hcell', hvalue⟩ := hW cell hcell
    refine ⟨input, hin, port', hmem, hcell', ?_⟩
    rw [SpongeDatabaseRegister.cell_setCell_of_ne _ (by rw [hcell']; exact Ne.symm h)]
    exact hvalue

/-- **Programming ideal ports of pool inputs keeps ideal values.** -/
theorem idealValued_programmed :
    ∀ (ports : List (ProgramPort RateBits CapacityBits)) {W : HardwiredCells RateBits CapacityBits},
      (∀ port ∈ ports, ∃ input ∈ honestPool (coinSeeded seed coins),
        port ∈ idealPorts π coins input) →
      IdealValued π seed coins W → IdealValued π seed coins (programmed W ports)
  | [], _, _, hW => hW
  | port :: rest, _, hports, hW => by
    rw [programmed_cons]
    exact idealValued_programmed rest (fun p hp ↦ hports p (List.mem_cons_of_mem _ hp))
      (idealValued_setCell π seed coins hW (hports port List.mem_cons_self))

/-- **The batch of a request keeps ideal values.** -/
theorem idealValued_batch (log : SigningLog Message SigningAnswer) (message : Message)
    (answer : SigningAnswer) {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealValued π seed coins W) :
    IdealValued π seed coins (programmed W ((coinData π seed coins).batch log message answer)) := by
  rw [coinData_batch]
  refine idealValued_programmed π seed coins _ (fun port hport ↦ ?_) hW
  obtain ⟨input, hbatch, hmem⟩ := List.mem_flatMap.1 hport
  exact ⟨input, batchInputs_subset_honestPool _ _ _ hbatch, hmem⟩

/-- The register states with ideal values. -/
def idealValuedStates : Set PurifiedState := {s | IdealValued π seed coins s.2.1}

theorem idealValuedStates_cells :
    ∀ s ∈ idealValuedStates π seed coins, ∀ s' : PurifiedState, s'.2.1 = s.2.1 →
      s' ∈ idealValuedStates π seed coins :=
  fun _ hs _ h ↦ by
    show IdealValued π seed coins _
    rw [h]
    exact hs

end values

/-! ## The ideal game keeps ideal values -/

section game

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- A signing request keeps ideal values. -/
theorem callsWithin_purified_hardwiredSigningAnswer_valued
    (T : HardwiredCells RateBits CapacityBits) (lr : LoggedRequest) (E : QReg) {A : QReg}
    (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead Set.univ
      (idealValuedStates π seed coins) (hardwiredSigningAnswer (coinData π seed coins) lr E ℓ)
      (fun _ _ ↦ idealValuedStates π seed coins) := by
  unfold hardwiredSigningAnswer
  refine callsWithin_bind₂ (callsWithin_act _ _) fun _ ↦ ?_
  refine callsWithin_bind₂ (T := fun _ _ ↦ idealValuedStates π seed coins)
    (callsWithin_purified_spongeOrRead T (idealValuedStates π seed coins)
      (idealValuedStates_cells π seed coins) (Set.subset_univ _)
      (callsOnly_spongeOrRead_digestReads (coinData π seed coins) lr.2))
    fun digest ↦ ?_
  refine callsWithin_bind₂ (callsWithin_purified_programCalls T _
    {W | IdealValued π seed coins W}) fun _ ↦ ?_
  refine callsWithin_pure₂ _ _ _ fun s hs ↦ ?_
  obtain ⟨W, hW, hs⟩ := hs
  show IdealValued π seed coins s.2.1
  rw [hs]
  exact idealValued_batch π seed coins lr.1 lr.2 _ hW

/-- The challenged adversary keeps ideal values. -/
theorem callsWithin_purified_hardwiredChallenged_valued (T : HardwiredCells RateBits CapacityBits)
    {α : Type} :
    ∀ {A B : QReg} (y : QComp SchemeSpec A B α) (plain : SigningLog Message (Option Signature))
      (log : SigningLog Message SigningAnswer),
      CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead Set.univ
        (idealValuedStates π seed coins)
        (hardwiredChallenged (coinData π seed coins)
          (logRequests₂ (withSigningLogFrom plain y) log))
        (fun _ _ ↦ idealValuedStates π seed coins) := by
  intro A B y
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    intro plain log
    rw [logRequests₂_withSigningLogFrom_pure, hardwiredChallenged_pure_data]
    exact callsWithin_pure₂ _ _ _ subset_rfl
  | primBind A B o k ih =>
    intro plain log
    rw [logRequests₂_withSigningLogFrom_primBind, hardwiredChallenged_primBind_data]
    exact .primBind _ _ _ _ fun b ↦ ih b plain log
  | queryBind A B i E ℓ k ih =>
    cases i with
    | permutation p =>
      intro plain log
      rw [logRequests₂_withSigningLogFrom_permutation, hardwiredChallenged_permutation₂_data]
      exact callsWithin_bind₂ (T := fun _ _ ↦ idealValuedStates π seed coins)
        (callsWithin_purified_spongeOrRead T (idealValuedStates π seed coins)
          (idealValuedStates_cells π seed coins) (Set.subset_univ _)
          (callsOnly_spongeOrRead_liftedCall _ p E ℓ))
        fun _ ↦ ih () plain log
    | signing r =>
      intro plain log
      rw [logRequests₂_withSigningLogFrom_signing, hardwiredChallenged_signing_data]
      refine callsWithin_bind₂
        (callsWithin_purified_hardwiredSigningAnswer_valued π seed coins T (log, r) E ℓ)
        fun a ↦ ?_
      exact ih a.1 (plain ++ [⟨r, a.1⟩]) (log ++ [⟨r, a⟩])

/-- **The outcome of the ideal game keeps ideal values**, from the empty cells. -/
theorem callsWithin_purified_hardwiredGameOutcome_valued (T : HardwiredCells RateBits CapacityBits)
    (A : SchemeAdversary) :
    CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead Set.univ
      (idealValuedStates π seed coins) (hardwiredGameOutcome (coinData π seed coins) A)
      (fun _ _ ↦ idealValuedStates π seed coins) := by
  let _ : ShakeTable := shakeTableOfView π
  rw [hardwiredGameOutcome, coinData_inner, coinData_publicKey]
  refine callsWithin_bind₂
    (callsWithin_purified_hardwiredChallenged_valued π seed coins T
      (A (coinSeeded seed coins).publicKey) [] []) fun run ↦ ?_
  refine callsWithin_bind₂ (T := fun _ _ ↦ idealValuedStates π seed coins)
    (callsWithin_purified_spongeOrRead T (idealValuedStates π seed coins)
      (idealValuedStates_cells π seed coins) (Set.subset_univ _)
      (callsOnly_spongeOrRead_verifyReads π _ _ _)) fun _ ↦ ?_
  exact callsWithin_pure₂ _ _ _ subset_rfl

/-- The initial state of the purified runtime has ideal values. -/
theorem querySupportedOn_init_idealValued (T : HardwiredCells RateBits CapacityBits) :
    QuerySupportedOn (fun m : QReg.of Unit × PurifiedState ↦ m.2) (idealValuedStates π seed coins)
      ((SubState.basis ()).matrix ⊗ₖ
        (purifiedHardwiredRuntime RateBits CapacityBits T ()).init.matrix) :=
  querySupportedOn_init_purifiedHardwiredRuntime T () _ fun s hs ↦ by
    show IdealValued π seed coins s.2.1
    rw [congrArg Prod.fst hs]
    exact idealValued_empty π seed coins

end game

/-! ## The ideal ports are consistent -/

section consistent

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- The Keccak-256 query of a pool input is an honest query. -/
theorem mem_honestQueries_of_mem_honestPool {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins)) :
    (.inl input : SchemeHashSpec.Domain) ∈ honestQueries seed coins := by
  obtain ⟨t, ht, hkeccak⟩ := List.mem_filterMap.1 hin
  rw [mem_honestQueries]
  cases t with
  | inl input' =>
    cases hkeccak
    exact ht
  | inr _ => cases hkeccak

/-- The records of an ideal port of a pool input are records of the ideal history. -/
theorem exists_record_of_mem_idealPorts {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins)) {port : ProgramPort RateBits CapacityBits}
    (hport : port ∈ idealPorts π coins input) :
    ∃ record ∈ idealHistory π seed coins, recordPort record = port := by
  obtain ⟨record, hrecord, rfl⟩ := List.mem_map.1 hport
  exact ⟨record, List.mem_flatMap.2 ⟨_, mem_honestQueries_of_mem_honestPool seed coins hin,
    hrecord⟩, rfl⟩

/-- **Two ideal ports of pool inputs at one cell are the same port**, when the ideal history's
cells are distinct. -/
theorem idealPorts_eq_of_cell_eq (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {input input' : HashInput} (hin : input ∈ honestPool (coinSeeded seed coins))
    (hin' : input' ∈ honestPool (coinSeeded seed coins))
    {port port' : ProgramPort RateBits CapacityBits} (hport : port ∈ idealPorts π coins input)
    (hport' : port' ∈ idealPorts π coins input') (hcell : port.cell = port'.cell) :
    port = port' := by
  obtain ⟨record, hrecord, rfl⟩ := exists_record_of_mem_idealPorts π seed coins hin hport
  obtain ⟨record', hrecord', rfl⟩ := exists_record_of_mem_idealPorts π seed coins hin' hport'
  rw [cell_recordPort, cell_recordPort] at hcell
  have hcells : record.1.cell = record'.1.cell := by
    rw [← kindCellOf_recordCell, ← kindCellOf_recordCell, hcell]
  rw [List.inj_on_of_nodup_map hnodup hrecord hrecord' hcells]

/-- **At ideal values every hardwired cell of an ideal port holds the port's value**, when the
ideal history's cells are distinct. -/
theorem IdealValued.cell_eq_value {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealValued π seed coins W)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup) {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins)) {port : ProgramPort RateBits CapacityBits}
    (hport : port ∈ idealPorts π coins input) (hcell : W.cell port.cell ≠ none) :
    W.cell port.cell = some port.value := by
  obtain ⟨input', hin', port', hport', hcell', hvalue⟩ := hW port.cell hcell
  rw [idealPorts_eq_of_cell_eq π seed coins hnodup hin' hin hport' hport hcell'] at hvalue
  exact hvalue

end consistent

/-! ## The final states of the ideal game -/

section final

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) (A : SchemeAdversary)

omit [Params] in
theorem querySupportedOn_inter {M X : Type*} {q : M → X} {S S' : Set X} {ρ : Matrix M M ℂ}
    (h : QuerySupportedOn q S ρ) (h' : QuerySupportedOn q S' ρ) :
    QuerySupportedOn q (S ∩ S') ρ :=
  fun m m' hm ↦ ⟨⟨(h m m' hm).1, (h' m m' hm).1⟩, ⟨(h m m' hm).2, (h' m m' hm).2⟩⟩

/-- The final states of a win outside `H` at ideal public states with ideal values and an
agreeing read log. -/
def winValuedSet (p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u) :
    Set (p.1 × PurifiedState) :=
  winFreeSet π seed coins p ∩ {a | a.2 ∈ (idealPublicStates π 0 coins ∩
    readStates π (emptyHardwiredCells RateBits CapacityBits) (coinData π seed coins).publicKey
      p.2.2) ∩ idealValuedStates π 0 coins}

/-- **The mass of a win outside `H` is its mass at ideal public states with ideal values and an
agreeing read log.** -/
theorem winFreeMass_eq_valued :
    winFreeMass π seed A coins =
      finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
        (winValuedSet π seed coins) := by
  unfold winFreeMass finalMass winValuedSet
  rw [coinData_seed coins seed 0 π]
  refine tsum_congr fun p ↦ ?_
  have h := querySupportedOn_run_branch_of_runsWithin _ .instruments
    (runsWithin_purified_hardwiredGameOutcome π 0 coins
      (emptyHardwiredCells RateBits CapacityBits) A)
    (querySupportedOn_init_idealPublicAt π 0 coins (emptyHardwiredCells RateBits CapacityBits)) p
  have h' := querySupportedOn_run_branch_of_callsWithin _ .instruments
    (callsWithin_purified_hardwiredGameOutcome_valued π 0 coins
      (emptyHardwiredCells RateBits CapacityBits) A)
    (querySupportedOn_init_idealValued π 0 coins (emptyHardwiredCells RateBits CapacityBits)) p
  dsimp only
  exact diagonalMass_inter_of_supportedOn _ (querySupportedOn_inter h h')

/-- **At a final state of a win outside `H` with ideal values and an agreeing read log, every
cell of an ideal port of a pool input of the verifier's trace holds the port's value**, in the
register and, when logged, in the read log: under the non-head condition and with distinct
cells in the ideal history. -/
theorem cell_eq_value_of_mem_winValuedSet (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p)
    {t : HashInput} (ht : t ∈ verifierTrace π (coinData π seed coins).publicKey p.2.2)
    (hin : t ∈ honestPool (coinSeeded 0 coins)) {port : ProgramPort RateBits CapacityBits}
    (hport : port ∈ idealPorts π coins t) :
    a.2.2.1.cell port.cell = some port.value ∧
      ∀ value, p.2.2.2.2.1.cell port.cell = some value → value = port.value := by
  obtain ⟨hwin, ⟨hpublic, hagree, -, -⟩, hvalued⟩ := ha
  have hne := cells_programmed_of_mem_winFreeSet π seed coins hgood ⟨hwin, hpublic⟩ ht hin port
    hport
  have hvalued' : IdealValued π seed coins a.2.2.1 := by
    intro cell hcell
    obtain ⟨input, hinput, port', hport', hcell', hvalue⟩ := hvalued cell hcell
    exact ⟨input, by rwa [honestPool_coinSeeded_seed coins seed 0], port', hport', hcell',
      hvalue⟩
  have hin' : t ∈ honestPool (coinSeeded seed coins) := by
    rwa [honestPool_coinSeeded_seed coins seed 0]
  have hcell := hvalued'.cell_eq_value π seed coins hnodup hin' hport hne
  exact ⟨hcell, fun value hlog ↦ hagree.eq_of_cell_eq_some hcell hlog⟩

end final

end leanSphincs.Quantum

end
