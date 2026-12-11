module

public import Quantum.PurifiedLazy
public import Quantum.PublicWeight
public import Quantum.GameAgreement

@[expose] public section

/-!
# The ideal game within the ideal public cells, at the purified runtime

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part, for the free-key route.
`Quantum/GameSupport.lean` keeps the game against the hardwired challenger of a decomposed
table within the public cells of the transcript, at the programmed runtime. The adaptive bound
of the sector weights is taken at the purified programmed runtime against the ideal data
(`coinData`), whose batches program the ideal ports, so the same is needed there: the ideal
public cells of a transcript (`IdealPublic`: a table whose programmed cells are the cells of the
ideal records of the pool inputs public after the transcript, a property of the table rather than
one table, so that no order of the ports matters), the steps of the purified runtime (a sponge or
read port keeps the hardwired cells, a program port sets its cell), the batch of a request
programming the ideal public cells of the transcript into those of the transcript extended
(`idealPublic_batch`), and the game within them (`callsWithin_purified_hardwiredGame`): every
sponge or read call of the game against the ideal data is made at an ideal public state. The
weight of a set of inputs along the game is then its weight at the ideal public states
(`queryWeight_purified_coinData_eq_public`).

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Quantum Matrix
open scoped Kronecker

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## The purified runtime: the hardwired cells along a step -/

section purified

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **A sponge or read port of the purified runtime keeps the hardwired cells.** -/
theorem querySupportedOn_purifiedHardwiredRuntime_step_inl (T : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort ⊕ ReadPort Rate Capacity Memory)
    (r : (hardwiredSpec Rate Capacity Memory).Result (.inl port))
    (S : Set (HardwiredCells Rate Capacity))
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In (.inl port) ×
      QReg.of (PurifiedRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In (.inl port) ×
        QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In (.inl port) ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory | s.2.1 ∈ S} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out (.inl port) ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory | s.2.1 ∈ S}
      (((purifiedHardwiredRuntime Rate Capacity T memory₀).step (.inl port)).branch r σ) := by
  rw [purifiedHardwiredRuntime_branch]
  refine hσ.conj fun p p' hK hp' ↦ ?_
  rcases port with port | port
  · have heq : p.2 = p'.2 := purifiedHardwiredSponge_U_apply_ne_zero_eq T memory₀ port hK
    show p.2.2.1 ∈ S
    rw [congrArg (fun q ↦ q.2.1) heq]
    exact hp'
  · show p.2.2.1 ∈ S
    rw [purifiedHardwiredReadKraus_apply_ne_zero_eq T port r hK]
    exact hp'

/-- **A program port of the purified runtime sets its cell.** -/
theorem querySupportedOn_purifiedHardwiredRuntime_step_inr (T : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : ProgramPort Rate Capacity)
    (r : (hardwiredSpec Rate Capacity Memory).Result (.inr port))
    (S : Set (HardwiredCells Rate Capacity))
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In (.inr port) ×
      QReg.of (PurifiedRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In (.inr port) ×
        QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In (.inr port) ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory | s.2.1 ∈ S} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out (.inr port) ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory |
        ∃ W ∈ S, s.2.1 = W.setCell port.cell (some port.value)}
      (((purifiedHardwiredRuntime Rate Capacity T memory₀).step (.inr port)).branch r σ) := by
  rw [purifiedHardwiredRuntime_branch]
  exact hσ.conj fun p p' hK hp' ↦ ⟨p'.2.2.1, hp', purifiedProgramKraus_apply_ne_zero_eq port r hK⟩

/-- A product with a basis state on the last factor is supported where that factor is the
basis element. -/
theorem querySupportedOn_kronecker_kronecker_single {A K D : Type} [Fintype A] [Fintype K]
    [Fintype D] [DecidableEq D] (ρ : Matrix A A ℂ) (σ : Matrix K K ℂ) {S : Set D} {d : D}
    (hd : d ∈ S) :
    QuerySupportedOn (fun m : A × (K × D) ↦ m.2.2) S (ρ ⊗ₖ (σ ⊗ₖ Matrix.single d d (1 : ℂ))) := by
  intro p p' hp
  rw [kroneckerMap_apply, kroneckerMap_apply] at hp
  have h := right_ne_zero_of_mul (right_ne_zero_of_mul hp)
  rw [Matrix.single_apply] at h
  split_ifs at h with he
  · exact ⟨show p.2.2 ∈ S from he.1 ▸ hd, show p'.2.2 ∈ S from he.2 ▸ hd⟩
  · exact absurd rfl h

/-- **The initial state of the purified runtime has the empty hardwired cells.** -/
theorem querySupportedOn_init_purifiedHardwiredRuntime (T : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {A : Type} [Fintype A] (ρ : Matrix A A ℂ)
    {S : Set (PurifiedRegister Rate Capacity Memory)}
    (hS : ∀ s : PurifiedRegister Rate Capacity Memory,
      s.2 = (emptyHardwiredCells Rate Capacity, memory₀) → s ∈ S) :
    QuerySupportedOn (fun m : A × PurifiedRegister Rate Capacity Memory ↦ m.2) S
      (ρ ⊗ₖ (purifiedHardwiredRuntime Rate Capacity T memory₀).init.matrix) := by
  show QuerySupportedOn _ S (ρ ⊗ₖ ((spongePurified Rate Capacity).init.prod
    (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀))).matrix)
  rw [SubState.matrix_prod, SubState.matrix_basis]
  have h := querySupportedOn_kronecker_kronecker_single ρ (spongePurified Rate Capacity).init.matrix
    (show (emptyHardwiredCells Rate Capacity, memory₀) ∈
      {f : FixedRegister Rate Capacity Memory | f = (emptyHardwiredCells Rate Capacity, memory₀)}
      from rfl)
  exact fun m m' hm ↦ ⟨hS _ (h m m' hm).1, hS _ (h m m' hm).2⟩

end purified

/-! ## The purified runtime of the game -/

namespace SufCma

variable [Params]

/-- The register of the purified runtime of the game: a key triple beside the hardwired cells
and the trivial memory. -/
abbrev PurifiedState : Type := PurifiedRegister RateBits CapacityBits Unit

section calls

variable {Inv : Set PurifiedState}

/-- A program of the purified runtime calling only sponge and read ports keeps a set of states
closed under the hardwired cells, from inside the invariant. -/
theorem callsWithin_purified_spongeOrRead (T : HardwiredCells RateBits CapacityBits)
    (S : Set PurifiedState)
    (hcells : ∀ s ∈ S, ∀ s' : PurifiedState, s'.2.1 = s.2.1 → s' ∈ S) (hS : S ⊆ Inv)
    {W : QReg → Type} {A : QReg} {x : QuantumComp LocalSig.instruments.{0} HardwiredSpec W A}
    (hx : CallsOnly spongeOrRead x) :
    CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead Inv S x
      (fun _ _ ↦ S) :=
  callsWithin_of_callsOnly spongeOrRead _ hS
    (fun port hport r _ hσ ↦ by
      cases port with
      | inl port =>
        refine (querySupportedOn_purifiedHardwiredRuntime_step_inl T () port r
          {W | ∃ s ∈ S, s.2.1 = W} (hσ.mono fun s hs ↦ ⟨s, hs, rfl⟩)).mono ?_
        rintro s ⟨s', hs', heq⟩
        exact hcells s' hs' s heq.symm
      | inr port => exact absurd hport (not_spongeOrRead_inr port)) hx

/-- A program call from hardwired cells in `S` sets its cell in some cells of `S`; it is not
charged. -/
theorem callsWithin_purified_programCall (T : HardwiredCells RateBits CapacityBits) {B : QReg}
    (S : Set (HardwiredCells RateBits CapacityBits))
    (port : ProgramPort RateBits CapacityBits) :
    CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead Inv
      {s : PurifiedState | s.2.1 ∈ S} (programCall (B := B) port)
      (fun _ _ ↦ {s : PurifiedState | ∃ W ∈ S, s.2.1 = W.setCell port.cell (some port.value)}) := by
  have hquery : CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead Inv
      {s : PurifiedState | s.2.1 ∈ S}
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := HardwiredSpec) (.inr port) B
        (unitSplit B port))
      (fun _ _ ↦ {s : PurifiedState | ∃ W ∈ S, s.2.1 = W.setCell port.cell (some port.value)}) :=
    callsWithin_query₂ _ _ _ _ _ (fun h ↦ absurd h (not_spongeOrRead_inr port)) fun r _ hσ ↦
      querySupportedOn_purifiedHardwiredRuntime_step_inr T () port r S hσ
  refine callsWithin_bind₂ hquery fun _ ↦ ?_
  exact callsWithin_bind₂ (callsWithin_act _ _) fun _ ↦ callsWithin_pure₂ _ _ _ subset_rfl

/-- **The program calls of a list of ports** from hardwired cells in `S` end at the cells of
`S` programmed by the ports; none is charged. -/
theorem callsWithin_purified_programCalls (T : HardwiredCells RateBits CapacityBits) {B : QReg} :
    ∀ (ports : List (ProgramPort RateBits CapacityBits))
      (S : Set (HardwiredCells RateBits CapacityBits)),
      CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead Inv
        {s : PurifiedState | s.2.1 ∈ S} (programCalls (B := B) ports)
        (fun _ _ ↦ {s : PurifiedState | ∃ W ∈ S, s.2.1 = programmed W ports})
  | [], S => by
    rw [programCalls]
    exact callsWithin_pure₂ _ _ _ fun s hs ↦ ⟨s.2.1, hs, rfl⟩
  | port :: rest, S => by
    rw [programCalls]
    refine callsWithin_bind₂ (callsWithin_purified_programCall T S port) fun _ ↦ ?_
    refine (callsWithin_purified_programCalls T rest
      {W' | ∃ W ∈ S, W' = W.setCell port.cell (some port.value)}).mono subset_rfl
      fun _ _ s hs ↦ ?_
    obtain ⟨W', ⟨W, hW, hW'⟩, hs⟩ := hs
    exact ⟨W, hW, by rw [hs, hW', programmed_cons]⟩

end calls

/-! ## The ideal public cells -/

section publicCells

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **The ideal public cells of a set of disclosed positions**: a table whose programmed cells
are exactly the cells of the ideal records of the pool inputs public at `D`. -/
def IdealPublic (D : Set ValuePosition) (W : HardwiredCells RateBits CapacityBits) : Prop :=
  ∀ cell, W.cell cell ≠ none ↔
    ∃ input ∈ honestPool (coinSeeded seed coins), (coinSeeded seed coins).PublicInput D input ∧
      ∃ port ∈ idealPorts π coins input, port.cell = cell

/-- The programmed cells after a list of ports: those before, and the ports' cells. -/
theorem cell_programmed_ne_none_iff :
    ∀ (ports : List (ProgramPort RateBits CapacityBits)) (W : HardwiredCells RateBits CapacityBits)
      (cell : SpongeCell RateBits CapacityBits),
      (programmed W ports).cell cell ≠ none ↔
        W.cell cell ≠ none ∨ ∃ port ∈ ports, port.cell = cell
  | [], W, cell => by simp
  | port :: rest, W, cell => by
    rw [programmed_cons, cell_programmed_ne_none_iff rest]
    by_cases h : port.cell = cell
    · subst h
      simp [SpongeDatabaseRegister.cell_setCell_self]
    · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ (Ne.symm h)]
      simp [h]

/-- **The batch from `D` to `D'` programs ideal public cells at `D` into ideal public cells at
`D'`.** -/
theorem idealPublic_programmed {D D' : Set ValuePosition} (hD : D ⊆ D')
    {W : HardwiredCells RateBits CapacityBits} (hW : IdealPublic π seed coins D W) :
    IdealPublic π seed coins D' (programmed W
      (((coinSeeded seed coins).batchInputs D D').flatMap (idealPorts π coins))) := by
  unfold IdealPublic
  intro cell
  rw [cell_programmed_ne_none_iff, hW cell]
  simp only [List.mem_flatMap]
  constructor
  · rintro (⟨input, hin, hpub, hport⟩ | ⟨port, ⟨input, hbatch, hport⟩, hcell⟩)
    · exact ⟨input, hin, (coinSeeded seed coins).publicInput_mono hD hpub, hport⟩
    · exact ⟨input, batchInputs_subset_honestPool _ _ _ hbatch,
        ((coinSeeded seed coins).publicInput_iff_of_subset hD input).2 (Or.inr hbatch),
        port, hport, hcell⟩
  · rintro ⟨input, hin, hpub, port, hport, hcell⟩
    rcases ((coinSeeded seed coins).publicInput_iff_of_subset hD input).1 hpub with hD0 | hbatch
    · exact Or.inl ⟨input, hin, hD0, port, hport, hcell⟩
    · exact Or.inr ⟨port, ⟨input, hbatch, hport⟩, hcell⟩

/-- At the empty transcript the empty cells are ideal public cells. -/
theorem idealPublic_nil :
    IdealPublic π seed coins (disclosedLog (coinSeeded seed coins) [])
      (emptyHardwiredCells RateBits CapacityBits) := by
  unfold IdealPublic
  intro cell
  rw [cell_emptyHardwiredCells, disclosedLog_nil]
  simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
  exact fun input _ hpub ↦ absurd hpub (not_publicInput_rootPosition _ input)

/-- **The batch of a request programs the ideal public cells of the transcript into those of
the transcript extended by the request.** -/
theorem idealPublic_batch (log : SigningLog Message SigningAnswer) (message : Message)
    (answer : SigningAnswer) {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealPublic π seed coins (disclosedLog (coinSeeded seed coins) log) W) :
    IdealPublic π seed coins (disclosedLog (coinSeeded seed coins) (log ++ [⟨message, answer⟩]))
      (programmed W ((coinData π seed coins).batch log message answer)) := by
  rw [coinData_batch]
  exact idealPublic_programmed π seed coins (disclosedLog_subset_append _ log _) hW

/-- The register states whose hardwired cells are ideal public cells of the transcript `log`. -/
def idealPublicAt (log : SigningLog Message SigningAnswer) : Set PurifiedState :=
  {s | IdealPublic π seed coins (disclosedLog (coinSeeded seed coins) log) s.2.1}

/-- **The ideal public states**: those of some transcript. -/
def idealPublicStates : Set PurifiedState :=
  {s | ∃ log : SigningLog Message SigningAnswer, s ∈ idealPublicAt π seed coins log}

theorem idealPublicAt_subset_idealPublicStates (log : SigningLog Message SigningAnswer) :
    idealPublicAt π seed coins log ⊆ idealPublicStates π seed coins :=
  fun _ hs ↦ ⟨log, hs⟩

theorem idealPublicAt_cells (log : SigningLog Message SigningAnswer) :
    ∀ s ∈ idealPublicAt π seed coins log, ∀ s' : PurifiedState, s'.2.1 = s.2.1 →
      s' ∈ idealPublicAt π seed coins log :=
  fun _ hs _ h ↦ by
    show IdealPublic π seed coins _ _
    rw [h]
    exact hs

theorem idealPublicStates_cells :
    ∀ s ∈ idealPublicStates π seed coins, ∀ s' : PurifiedState, s'.2.1 = s.2.1 →
      s' ∈ idealPublicStates π seed coins :=
  fun _ ⟨log, hs⟩ _ h ↦ ⟨log, idealPublicAt_cells π seed coins log _ hs _ h⟩

end publicCells

/-! ## The ideal game within the ideal public cells -/

section game

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- A permutation call of the adversary at any data: the simulated call, then the rest. -/
theorem hardwiredChallenged_permutation₂_data {A B : QReg} {α : Type} (Δ : HardwiredData)
    (p : PermutationPort) (E : QReg) (ℓ : A ≃ LoggedSpec.In (AdversaryPort.permutation p) × E)
    (k : Unit → QComp LoggedSpec (QReg.of (LoggedSpec.Out (AdversaryPort.permutation p) × E)) B α) :
    hardwiredChallenged Δ (QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ k) =
      QuantumComp₂.bind (liftedCall Δ.inner p E ℓ) fun _ ↦ hardwiredChallenged Δ (k ()) := by
  rw [hardwiredChallenged_permutation_data]
  congr 1

/-- **A signing request** from the ideal public cells of the transcript: the signer's reads keep
them, the batch moves them to the ideal public cells of the transcript extended by the request
and its answer. -/
theorem callsWithin_purified_hardwiredSigningAnswer (T : HardwiredCells RateBits CapacityBits)
    (lr : LoggedRequest) (E : QReg) {A : QReg}
    (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead
      (idealPublicStates π seed coins) (idealPublicAt π seed coins lr.1)
      (hardwiredSigningAnswer (coinData π seed coins) lr E ℓ)
      (fun _ l ↦ idealPublicAt π seed coins (lr.1 ++ [⟨lr.2, l.2⟩])) := by
  unfold hardwiredSigningAnswer
  refine callsWithin_bind₂ (callsWithin_act _ _) fun _ ↦ ?_
  refine callsWithin_bind₂ (T := fun _ _ ↦ idealPublicAt π seed coins lr.1)
    (callsWithin_purified_spongeOrRead T (idealPublicAt π seed coins lr.1)
      (idealPublicAt_cells π seed coins lr.1)
      (idealPublicAt_subset_idealPublicStates π seed coins lr.1)
      (callsOnly_spongeOrRead_digestReads (coinData π seed coins) lr.2))
    fun digest ↦ ?_
  refine callsWithin_bind₂ (callsWithin_purified_programCalls T _
    {W | IdealPublic π seed coins (disclosedLog (coinSeeded seed coins) lr.1) W}) fun _ ↦ ?_
  refine callsWithin_pure₂ _ _ _ fun s hs ↦ ?_
  obtain ⟨W, hW, hs⟩ := hs
  show IdealPublic π seed coins _ s.2.1
  rw [hs]
  exact idealPublic_batch π seed coins lr.1 lr.2 _ hW

/-- **The challenged adversary** from the ideal public cells of any transcript: every sponge or
read call at an ideal public state, ending at one. -/
theorem callsWithin_purified_hardwiredChallenged (T : HardwiredCells RateBits CapacityBits)
    {α : Type} :
    ∀ {A B : QReg} (y : QComp SchemeSpec A B α) (plain : SigningLog Message (Option Signature))
      (log : SigningLog Message SigningAnswer),
      CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead
        (idealPublicStates π seed coins) (idealPublicAt π seed coins log)
        (hardwiredChallenged (coinData π seed coins)
          (logRequests₂ (withSigningLogFrom plain y) log))
        (fun _ _ ↦ idealPublicStates π seed coins) := by
  intro A B y
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    intro plain log
    rw [logRequests₂_withSigningLogFrom_pure, hardwiredChallenged_pure_data]
    exact callsWithin_pure₂ _ _ _ (idealPublicAt_subset_idealPublicStates π seed coins log)
  | primBind A B o k ih =>
    intro plain log
    rw [logRequests₂_withSigningLogFrom_primBind, hardwiredChallenged_primBind_data]
    exact .primBind _ _ _ _ fun b ↦ ih b plain log
  | queryBind A B i E ℓ k ih =>
    cases i with
    | permutation p =>
      intro plain log
      rw [logRequests₂_withSigningLogFrom_permutation, hardwiredChallenged_permutation₂_data]
      exact callsWithin_bind₂ (T := fun _ _ ↦ idealPublicAt π seed coins log)
        (callsWithin_purified_spongeOrRead T (idealPublicAt π seed coins log)
          (idealPublicAt_cells π seed coins log)
          (idealPublicAt_subset_idealPublicStates π seed coins log)
          (callsOnly_spongeOrRead_liftedCall _ p E ℓ))
        fun _ ↦ ih () plain log
    | signing r =>
      intro plain log
      rw [logRequests₂_withSigningLogFrom_signing, hardwiredChallenged_signing_data]
      refine callsWithin_bind₂
        (callsWithin_purified_hardwiredSigningAnswer π seed coins T (log, r) E ℓ) fun a ↦ ?_
      exact ih a.1 (plain ++ [⟨r, a.1⟩]) (log ++ [⟨r, a⟩])

/-- **The ideal game within the ideal public cells**: from the ideal public cells of the empty
transcript, every sponge or read call of the game against the ideal data is made at an ideal
public state, and the game ends at one. -/
theorem callsWithin_purified_hardwiredGame (T : HardwiredCells RateBits CapacityBits)
    (A : SchemeAdversary) :
    CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead
      (idealPublicStates π seed coins) (idealPublicAt π seed coins [])
      (hardwiredGame (coinData π seed coins) A) (fun _ _ ↦ idealPublicStates π seed coins) := by
  let _ : ShakeTable := shakeTableOfView π
  rw [hardwiredGame, coinData_inner, coinData_publicKey]
  refine callsWithin_bind₂
    (callsWithin_purified_hardwiredChallenged π seed coins T
      (A (coinSeeded seed coins).publicKey) [] []) fun run ↦ ?_
  refine callsWithin_bind₂ (T := fun _ _ ↦ idealPublicStates π seed coins)
    (callsWithin_purified_spongeOrRead T (idealPublicStates π seed coins)
      (idealPublicStates_cells π seed coins) subset_rfl
      (callsOnly_spongeOrRead_verifyReads π _ _ _)) fun _ ↦ ?_
  exact callsWithin_pure₂ _ _ _ subset_rfl

/-- The initial state of the purified runtime of the game is at the ideal public cells of the
empty transcript. -/
theorem querySupportedOn_init_idealPublicAt (T : HardwiredCells RateBits CapacityBits) :
    QuerySupportedOn (fun m : QReg.of Unit × PurifiedState ↦ m.2) (idealPublicAt π seed coins [])
      ((SubState.basis ()).matrix ⊗ₖ
        (purifiedHardwiredRuntime RateBits CapacityBits T ()).init.matrix) :=
  querySupportedOn_init_purifiedHardwiredRuntime T () _ fun s hs ↦ by
    show IdealPublic π seed coins _ s.2.1
    rw [congrArg Prod.fst hs]
    exact idealPublic_nil π seed coins

/-- **The weight of a set of inputs along the ideal game is its weight at the ideal public
states.** For weights vanishing at the program ports. -/
theorem queryWeight_purified_coinData_eq_public (T : HardwiredCells RateBits CapacityBits)
    (A : SchemeAdversary)
    (C : ∀ port : HardwiredSpec.Port, Set (HardwiredSpec.In port × PurifiedState))
    (hC : ∀ port, ¬ spongeOrRead port → C port = ∅) (j : ℕ) :
    (purifiedHardwiredRuntime RateBits CapacityBits T ()).queryWeight .instruments
        (fun port ↦ diagonalMass (C port)) (hardwiredGame (coinData π seed coins) A)
        ((SubState.basis ()).matrix ⊗ₖ
          (purifiedHardwiredRuntime RateBits CapacityBits T ()).init.matrix) j =
      (purifiedHardwiredRuntime RateBits CapacityBits T ()).queryWeight .instruments
        (fun port ↦ diagonalMass (C port ∩ {p | p.2 ∈ idealPublicStates π seed coins}))
        (hardwiredGame (coinData π seed coins) A)
        ((SubState.basis ()).matrix ⊗ₖ
          (purifiedHardwiredRuntime RateBits CapacityBits T ()).init.matrix) j :=
  queryWeight_eq_of_callsWithin .instruments _ _
    (fun port _ σ hσ ↦ diagonalMass_inter_of_supportedOn _ hσ)
    (fun port hport σ ↦ by rw [hC port hport, Set.empty_inter])
    (callsWithin_purified_hardwiredGame π seed coins T A)
    (querySupportedOn_init_idealPublicAt π seed coins T) j

end game

end SufCma

end leanSphincs.Quantum
