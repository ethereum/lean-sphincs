module

public import Quantum.ProgrammedGame
public import Quantum.IdealValues

@[expose] public section

/-!
# The hardwired values of the programmed game

Slice S5 of `quantum-security/qrpm-design.md` (§3.5), route (a) of
`quantum-security/OPEN-DECISIONS.md` §2, the register invariants of the programmed game
(`Quantum/ProgrammedGame.lean`): as the ideal game ends at states whose hardwired cells hold
ideal ports of pool inputs (`Quantum/IdealValues.lean`), the programmed game ends at states whose
hardwired cells hold ideal ports of pool inputs or of attempts of the programmed walk.

* **Valued by a set of ports** (`ValuedBy P W`): every hardwired cell holds the value of a port of
  `P` at that cell. The empty cells are valued by any set (`valuedBy_empty`), and programming
  ports of `P` keeps it (`valuedBy_programmed`).
* **The ports of the programmed game** (`ProgrammedPort`): an ideal port of a pool input, or a
  port of an attempt of the programmed walk at the public key.
* **The steps of the programmed challenger** (`programmedChallenged_pure`, `_primBind`,
  `_permutation`, `_signing`), as those of the hardwired challenger.
* **The programmed game keeps the values** (`callsWithin_purified_programmedGameOutcome_valued`):
  every sponge or read call is made at, and every leaf ends at, a state valued by the ports of the
  programmed game.

**Status.** The invariant; the ideal public cells of the transcript, the read agreement and the
reduction of a canonical opening to `CoverBad` in this game are later parts.
-/

open Matrix Finset
open scoped Kronecker ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma IPFunctor

variable [Params]

/-! ## Valued by a set of ports -/

section valued

/-- **Valued by a set of ports**: every hardwired cell holds the value of a port of `P` at that
cell. -/
def ValuedBy (P : ProgramPort RateBits CapacityBits → Prop)
    (W : HardwiredCells RateBits CapacityBits) : Prop :=
  ∀ cell, W.cell cell ≠ none → ∃ port, P port ∧ port.cell = cell ∧ W.cell port.cell = some port.value

theorem valuedBy_empty (P : ProgramPort RateBits CapacityBits → Prop) :
    ValuedBy P (emptyHardwiredCells RateBits CapacityBits) :=
  fun cell h ↦ absurd (cell_emptyHardwiredCells cell) h

/-- Programming a port of `P` keeps the values. -/
theorem valuedBy_setCell {P : ProgramPort RateBits CapacityBits → Prop}
    {W : HardwiredCells RateBits CapacityBits} (hW : ValuedBy P W)
    {port : ProgramPort RateBits CapacityBits} (hport : P port) :
    ValuedBy P (W.setCell port.cell (some port.value)) := by
  intro cell hcell
  by_cases h : port.cell = cell
  · exact ⟨port, hport, h, SpongeDatabaseRegister.cell_setCell_self _ _ _⟩
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ (Ne.symm h)] at hcell
    obtain ⟨port', hP, hcell', hvalue⟩ := hW cell hcell
    refine ⟨port', hP, hcell', ?_⟩
    rw [SpongeDatabaseRegister.cell_setCell_of_ne _ (by rw [hcell']; exact Ne.symm h)]
    exact hvalue

/-- **Programming ports of `P` keeps the values.** -/
theorem valuedBy_programmed {P : ProgramPort RateBits CapacityBits → Prop} :
    ∀ (ports : List (ProgramPort RateBits CapacityBits)) {W : HardwiredCells RateBits CapacityBits},
      (∀ port ∈ ports, P port) → ValuedBy P W → ValuedBy P (programmed W ports)
  | [], _, _, hW => hW
  | port :: rest, _, hports, hW => by
    rw [programmed_cons]
    exact valuedBy_programmed rest (fun p hp ↦ hports p (List.mem_cons_of_mem _ hp))
      (valuedBy_setCell hW (hports port List.mem_cons_self))

/-- The register states valued by `P`. -/
def valuedStates (P : ProgramPort RateBits CapacityBits → Prop) : Set PurifiedState :=
  {s | ValuedBy P s.2.1}

theorem valuedStates_cells (P : ProgramPort RateBits CapacityBits → Prop) :
    ∀ s ∈ valuedStates P, ∀ s' : PurifiedState, s'.2.1 = s.2.1 → s' ∈ valuedStates P :=
  fun _ hs _ h ↦ by
    show ValuedBy P _
    rw [h]
    exact hs

end valued

/-! ## The ports of the programmed game -/

/-- **The ports of the programmed game**: an ideal port of a pool input, or a port of an attempt of
the programmed walk at the public key. -/
def ProgrammedPort (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (port : ProgramPort RateBits CapacityBits) : Prop :=
  (∃ input ∈ honestPool (coinSeeded seed coins), port ∈ idealPorts π coins input) ∨
    ∃ message i j, port ∈ attemptPorts π coins (coinData π seed coins).publicKey message i j

/-! ## The steps of the programmed challenger -/

section challenger

variable {A B : QReg} {α : Type} (Δ : HardwiredData) (coins : Coins)

theorem programmedChallenged_pure (a : α) :
    programmedChallenged Δ coins (QuantumComp₂.pure a : QComp LoggedSpec A A α) =
      QuantumComp₂.pure a :=
  rfl

theorem programmedChallenged_primBind (o : LocalSig.instruments.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp LoggedSpec (LocalSig.instruments.next o b) B α) :
    programmedChallenged Δ coins (QuantumComp₂.primBind o k) =
      QuantumComp₂.primBind o fun b ↦ programmedChallenged Δ coins (k b) :=
  rfl

theorem programmedChallenged_permutation (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ LoggedSpec.In (AdversaryPort.permutation p) × E)
    (k : Unit → QComp LoggedSpec (QReg.of (LoggedSpec.Out (AdversaryPort.permutation p) × E)) B α) :
    programmedChallenged Δ coins (QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ k) =
      QuantumComp₂.bind (liftedCall Δ.inner p E ℓ) fun _ ↦ programmedChallenged Δ coins (k ()) := by
  have h : programmedChallenged Δ coins
      (QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ k) =
      (IFreeM.mapLens keyLens (simulatedCall.{0} Δ.inner p E ℓ)).bind fun _ leaf ↦
        leaf.1.symm ▸ programmedChallenged Δ coins (k ()) := by
    show QuantumComp.bind (hardwiredPermutationCall Δ.inner p E ℓ) _ = _
    rw [hardwiredPermutationCall_eq]
    exact QuantumComp.bind_assoc _ _ _
  rw [h]
  congr 1

theorem programmedChallenged_signing (lr : LoggedRequest) (E : QReg)
    (ℓ : A ≃ LoggedSpec.In (AdversaryPort.signing lr) × E)
    (k : SigningAnswer →
      QComp LoggedSpec (QReg.of (LoggedSpec.Out (AdversaryPort.signing lr) × E)) B α) :
    programmedChallenged Δ coins (QuantumComp₂.queryBind (AdversaryPort.signing lr) E ℓ k) =
      (programmedSigningAnswer Δ coins lr E ℓ).bind fun a ↦ programmedChallenged Δ coins (k a) := by
  refine (IFreeM.bind_assoc _ _ _).trans (congrArg (IFreeM.bind _) ?_)
  funext u l
  obtain ⟨rfl, a⟩ := l
  rfl

end challenger

/-! ## The programmed game keeps the values -/

section game

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- The walk ports of a request are ports of the programmed game. -/
theorem programmedPort_of_mem_requestPorts {lr : LoggedRequest}
    {port : ProgramPort RateBits CapacityBits}
    (h : port ∈ requestPorts π coins (coinData π seed coins).publicKey lr) :
    ProgrammedPort π seed coins port := by
  unfold requestPorts at h
  split_ifs at h with hlt
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
    exact Or.inr ⟨lr.2, _, j, hj⟩
  · exact absurd h List.not_mem_nil

/-- The batch ports of the ideal data are ports of the programmed game. -/
theorem programmedPort_of_mem_batch (log : SigningLog Message SigningAnswer) (message : Message)
    (answer : SigningAnswer) {port : ProgramPort RateBits CapacityBits}
    (h : port ∈ (coinData π seed coins).batch log message answer) :
    ProgrammedPort π seed coins port := by
  rw [coinData_batch] at h
  obtain ⟨input, hbatch, hmem⟩ := List.mem_flatMap.1 h
  exact Or.inl ⟨input, batchInputs_subset_honestPool _ _ _ hbatch, hmem⟩

/-- A signing request keeps the values. -/
theorem callsWithin_purified_programmedSigningAnswer_valued
    (T : HardwiredCells RateBits CapacityBits) (lr : LoggedRequest) (E : QReg) {A : QReg}
    (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead Set.univ
      (valuedStates (ProgrammedPort π seed coins))
      (programmedSigningAnswer (coinData π seed coins) coins lr E ℓ)
      (fun _ _ ↦ valuedStates (ProgrammedPort π seed coins)) := by
  unfold programmedSigningAnswer
  refine callsWithin_bind₂ (callsWithin_act _ _) fun _ ↦ ?_
  refine callsWithin_bind₂ (T := fun _ _ ↦ valuedStates (ProgrammedPort π seed coins))
    ((callsWithin_purified_programCalls T _ {W | ValuedBy (ProgrammedPort π seed coins) W}).mono
      subset_rfl fun _ _ s hs ↦ ?_) fun _ ↦ ?_
  · obtain ⟨W, hW, hs⟩ := hs
    show ValuedBy _ s.2.1
    rw [hs]
    refine valuedBy_programmed _ (fun port hport ↦ ?_) hW
    rw [coinData_inner] at hport
    exact programmedPort_of_mem_requestPorts π seed coins hport
  refine callsWithin_bind₂ (callsWithin_purified_programCalls T _
    {W | ValuedBy (ProgrammedPort π seed coins) W}) fun _ ↦ ?_
  refine callsWithin_pure₂ _ _ _ fun s hs ↦ ?_
  obtain ⟨W, hW, hs⟩ := hs
  show ValuedBy _ s.2.1
  rw [hs]
  exact valuedBy_programmed _ (fun port hport ↦ programmedPort_of_mem_batch π seed coins _ _ _ hport)
    hW

/-- The challenged adversary keeps the values. -/
theorem callsWithin_purified_programmedChallenged_valued (T : HardwiredCells RateBits CapacityBits)
    {α : Type} :
    ∀ {A B : QReg} (y : QComp SchemeSpec A B α) (plain : SigningLog Message (Option Signature))
      (log : SigningLog Message SigningAnswer),
      CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead Set.univ
        (valuedStates (ProgrammedPort π seed coins))
        (programmedChallenged (coinData π seed coins) coins
          (logRequests₂ (withSigningLogFrom plain y) log))
        (fun _ _ ↦ valuedStates (ProgrammedPort π seed coins)) := by
  intro A B y
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    intro plain log
    rw [logRequests₂_withSigningLogFrom_pure, programmedChallenged_pure]
    exact callsWithin_pure₂ _ _ _ subset_rfl
  | primBind A B o k ih =>
    intro plain log
    rw [logRequests₂_withSigningLogFrom_primBind, programmedChallenged_primBind]
    exact .primBind _ _ _ _ fun b ↦ ih b plain log
  | queryBind A B i E ℓ k ih =>
    cases i with
    | permutation p =>
      intro plain log
      rw [logRequests₂_withSigningLogFrom_permutation, programmedChallenged_permutation]
      exact callsWithin_bind₂ (T := fun _ _ ↦ valuedStates (ProgrammedPort π seed coins))
        (callsWithin_purified_spongeOrRead T (valuedStates (ProgrammedPort π seed coins))
          (valuedStates_cells _) (Set.subset_univ _)
          (callsOnly_spongeOrRead_liftedCall _ p E ℓ))
        fun _ ↦ ih () plain log
    | signing r =>
      intro plain log
      rw [logRequests₂_withSigningLogFrom_signing, programmedChallenged_signing]
      refine callsWithin_bind₂
        (callsWithin_purified_programmedSigningAnswer_valued π seed coins T (log, r) E ℓ)
        fun a ↦ ?_
      exact ih a.1 (plain ++ [⟨r, a.1⟩]) (log ++ [⟨r, a⟩])

/-- **The outcome of the programmed game keeps the values**, from the empty cells. -/
theorem callsWithin_purified_programmedGameOutcome_valued
    (T : HardwiredCells RateBits CapacityBits) (A : SchemeAdversary) :
    CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead Set.univ
      (valuedStates (ProgrammedPort π seed coins))
      (programmedGameOutcome (coinData π seed coins) coins A)
      (fun _ _ ↦ valuedStates (ProgrammedPort π seed coins)) := by
  let _ : ShakeTable := shakeTableOfView π
  rw [programmedGameOutcome, coinData_inner, coinData_publicKey]
  refine callsWithin_bind₂
    (callsWithin_purified_programmedChallenged_valued π seed coins T
      (A (coinSeeded seed coins).publicKey) [] []) fun run ↦ ?_
  refine callsWithin_bind₂ (T := fun _ _ ↦ valuedStates (ProgrammedPort π seed coins))
    (callsWithin_purified_spongeOrRead T (valuedStates (ProgrammedPort π seed coins))
      (valuedStates_cells _) (Set.subset_univ _)
      (callsOnly_spongeOrRead_verifyReads π _ _ _)) fun _ ↦ ?_
  exact callsWithin_pure₂ _ _ _ subset_rfl

/-- The initial state of the purified runtime is valued by any set of ports. -/
theorem querySupportedOn_init_valued (T : HardwiredCells RateBits CapacityBits)
    (P : ProgramPort RateBits CapacityBits → Prop) :
    QuerySupportedOn (fun m : QReg.of Unit × PurifiedState ↦ m.2) (valuedStates P)
      ((SubState.basis ()).matrix ⊗ₖ
        (purifiedHardwiredRuntime RateBits CapacityBits T ()).init.matrix) :=
  querySupportedOn_init_purifiedHardwiredRuntime T () _ fun s hs ↦ by
    show ValuedBy P s.2.1
    rw [congrArg Prod.fst hs]
    exact valuedBy_empty P

end game

end leanSphincs.Quantum

end
