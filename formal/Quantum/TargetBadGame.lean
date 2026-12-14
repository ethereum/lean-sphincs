module

public import Quantum.ReadErrorGame
public import Quantum.UnionTargetEvent
public import Quantum.KeccakBounds
public import Quantum.ReadCommutator
public import Quantum.ProgramFlip

@[expose] public section

/-!
# A bad read log of the ideal game as the capped event of `TargetBad`

Slice S5 of `quantum-security/qrpm-design.md` (§3.5; `OPEN-DECISIONS.md` §2). The mass of a bad
read log is at most the event weight of `TargetBad` of the final hardwired union plus the read
error (`Quantum/ReadErrorGame.lean`). The graded event bound applies to the event capped at `H`
hardwired cells per database (`unionTargetEvent`, `Quantum/UnionTargetEvent.lean`), so this file
shows that the final states of the ideal game stay below the cap and applies the bound:

* `runsWithin_programmedRuntime_hardwiredWithin`: in the compressed runtime at the empty cells,
  a program making at most `n` classical calls, from states with at most `m` hardwired cells per
  database, ends at states with at most `m + n`: only a program call adds a hardwired cell.
* `isChargeBound_hardwiredGameOutcome_quantum`, `isChargeBound_hardwiredGameOutcome_classical`:
  the sponge and classical calls of the outcome of the ideal game, as for the game.
* `logBadMass_le_eventWeight_unionTarget`: with `H` the classical calls of the outcome, the mass
  of a bad read log is at most the event weight of the capped event plus the read error.
* `logBadMass_le_flipCost`: with the graded event bound
  (`eventWeight_unionTargetEvent_le`), for a permutation with `GoodPermutation π bound`, the mass
  of a bad read log is at most `(∑_{n < quantumCalls} √(6 ε_n) + √(∑ flip costs))²` plus the read
  error, with `ε_n` the rates of `preimageRateBound` at `n + 2 · classicalCalls + 1` and the flip
  costs of the read and program calls relative to any projectors.
* `logBadMass_le_programFlipCost`: the same with the reads charged like queries
  (`eventWeight_unionTargetEvent_le_reads`, from `Quantum/ReadCommutator.lean`): the sponge and
  read calls each cost `√(8 ε_n)` in amplitude, with `ε_n` the rates of `preimageRateBound` at
  `n + programCalls + 1 + classicalCalls`, and only the flip costs of the program calls remain.

**Status.** The flip costs of the program calls are not bounded here; they are the remaining part
of S5 for this event (the program cost with the intermediate collisions). No security bound is
proved here.
-/

open Matrix
open scoped ENNReal Kronecker

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime IPFunctor

/-! ## The hardwired cells along a run -/

section support

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

theorem HardwiredWithin.mono {m n : ℕ} {hardwired : HardwiredCells Rate Capacity}
    (h : HardwiredWithin m hardwired) (hmn : m ≤ n) : HardwiredWithin n hardwired :=
  ⟨h.1.trans hmn, h.2.1.trans hmn, h.2.2.trans hmn⟩

theorem hardwiredWithin_emptyHardwiredCells (m : ℕ) :
    HardwiredWithin m (emptyHardwiredCells Rate Capacity) := by
  simp [HardwiredWithin, emptyHardwiredCells, Database.size_empty]

/-- Setting a cell adds at most one hardwired cell. -/
theorem HardwiredWithin.setCell {m : ℕ} {hardwired : HardwiredCells Rate Capacity}
    (h : HardwiredWithin m hardwired) (cell : SpongeCell Rate Capacity)
    (value : Option cell.Value) : HardwiredWithin (m + 1) (hardwired.setCell cell value) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  cases cell with
  | capacityKeyIn block =>
    exact ⟨(Database.size_update_le _ _ _).trans (by omega),
      by simp only [SpongeDatabaseRegister.setCell]; omega,
      by simp only [SpongeDatabaseRegister.setCell]; omega⟩
  | capacityKeyOut rateMid =>
    exact ⟨by simp only [SpongeDatabaseRegister.setCell]; omega,
      (Database.size_update_le _ _ _).trans (by omega),
      by simp only [SpongeDatabaseRegister.setCell]; omega⟩
  | rateKey capacity =>
    exact ⟨by simp only [SpongeDatabaseRegister.setCell]; omega,
      by simp only [SpongeDatabaseRegister.setCell]; omega,
      (Database.size_update_le _ _ _).trans (by omega)⟩

universe u v w

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **The hardwired cells along a run.** In the compressed runtime at the empty cells, a program
making at most `n` classical calls, run from states with at most `m` hardwired cells per
database, ends at states with at most `m + n`. -/
theorem runsWithin_programmedRuntime_hardwiredWithin (memory₀ : Memory) {L : LocalSig.{u, v}}
    {W : QReg → Type w} {A : QReg} (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) :
    ∀ {n : ℕ}, IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsClassical port then 1 else 0) n →
    ∀ m, RunsWithin (programmedRuntime Rate Capacity memory₀)
      {s : HardwiredRegister Rate Capacity Memory | HardwiredWithin m s.2.1} x
      (fun _ _ ↦ {s : HardwiredRegister Rate Capacity Memory | HardwiredWithin (m + n) s.2.1}) := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    intro n _ m
    exact .pure _ y _ fun s hs ↦ HardwiredWithin.mono hs (Nat.le_add_right m n)
  | primBind _ o k ih =>
    intro n hn m
    rw [isChargeBound_portCharge_primBind_iff] at hn
    exact .primBind _ o k _ fun b ↦ ih b (hn b) m
  | queryBind _ port E ℓ k ih =>
    intro n hn m
    rw [isChargeBound_portCharge_queryBind_iff] at hn
    obtain ⟨hn₁, hk⟩ := hn
    rcases port with port | port
    · refine RunsWithin.queryBind (R := programmedRuntime Rate Capacity memory₀) _
        (Sum.inl port : (hardwiredSpec Rate Capacity Memory).Port)
        (fun _ ↦ {s : HardwiredRegister Rate Capacity Memory | HardwiredWithin m s.2.1}) E ℓ k
        (fun _ _ ↦ {s : HardwiredRegister Rate Capacity Memory | HardwiredWithin (m + n) s.2.1})
        (fun r σ hσ ↦ querySupportedOn_programmedRuntime_step_inl memory₀ port r
          {W | HardwiredWithin m W} hσ) fun r ↦ ?_
      refine (ih r (hk r) m).mono subset_rfl fun _ _ s hs ↦ ?_
      exact HardwiredWithin.mono hs (by omega)
    · simp only [hardwiredIsClassical, ↓reduceIte] at hn₁ hk
      refine RunsWithin.queryBind (R := programmedRuntime Rate Capacity memory₀) _
        (Sum.inr port : (hardwiredSpec Rate Capacity Memory).Port)
        (fun _ ↦ {s : HardwiredRegister Rate Capacity Memory | HardwiredWithin (m + 1) s.2.1})
        E ℓ k
        (fun _ _ ↦ {s : HardwiredRegister Rate Capacity Memory | HardwiredWithin (m + n) s.2.1})
        (fun r σ hσ ↦ (querySupportedOn_programmedRuntime_step_inr memory₀ port r
          {W | HardwiredWithin m W} hσ).mono fun s ⟨W', hW', hs⟩ ↦ by
            show HardwiredWithin (m + 1) s.2.1
            rw [hs]
            exact hW'.setCell _ _) fun r ↦ ?_
      refine (ih r (hk r) (m + 1)).mono subset_rfl fun _ _ s hs ↦ ?_
      exact HardwiredWithin.mono hs (by omega)

/-- The start of the compressed runtime at the empty cells has no hardwired cells. -/
theorem querySupportedOn_init_programmedRuntime (memory₀ : Memory) {A : Type} [Fintype A]
    [DecidableEq A] (ρ : Matrix A A ℂ) (m : ℕ) :
    QuerySupportedOn (fun q : A × HardwiredRegister Rate Capacity Memory ↦ q.2)
      {s | HardwiredWithin m s.2.1}
      (ρ ⊗ₖ (programmedRuntime Rate Capacity memory₀).init.matrix) := by
  show QuerySupportedOn _ _ (ρ ⊗ₖ (SubState.basis (hardwiredStart
    (emptyHardwiredCells Rate Capacity) memory₀)).matrix)
  rw [SubState.matrix_basis]
  exact querySupportedOn_kronecker_single ρ (hardwiredWithin_emptyHardwiredCells m)

end support


/-! ## The event bound with the reads charged like queries -/

section reads

universe u v w

variable {Rate Capacity Output : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] {Memory : Type}
  (π : Equiv.Perm (Rate × Capacity)) (truncate : Rate → Output)
  (target : List Rate → Option Output) (H : ℕ)

/-- The capped event does not look at the memory. -/
theorem mem_unionTargetEvent_memory {databases : SpongeDatabaseRegister Rate Capacity}
    {hardwired : HardwiredCells Rate Capacity} {memory : Memory} (memory' : Memory)
    (h : (databases, hardwired, memory) ∈ unionTargetEvent Memory π truncate target H) :
    (databases, hardwired, memory') ∈ unionTargetEvent Memory π truncate target H :=
  h

open scoped Classical in
/-- **The graded event bound for `TargetBad` of the hardwired union, the reads charged like
queries**, from the empty hardwired cells. A program making at most `queryCalls` sponge and read
calls and `programCalls` program calls ends in the event with weight at most
`(∑_{n < queryCalls} √(8 ε_n) + √(∑ cost))²`, where `ε_n` is `preimageRateBound` at
`n + programCalls + 1 + H` and `∑ cost` sums along the run the flip costs of the program calls
relative to the projectors `Pprogram`. -/
theorem eventWeight_unionTargetEvent_le_reads [Nonempty Rate] [Nonempty Capacity] [Fintype Memory]
    [DecidableEq Memory] [DecidableEq Output] {bound fiberBound : ℕ}
    (hπ : GoodPermutation π bound)
    (hfiber : ∀ output, (Finset.univ.filter fun rate ↦ truncate rate = output).card ≤ fiberBound)
    (memory₀ : Memory) {queryCalls programCalls : ℕ}
    (Pprogram : ProgramPort Rate Capacity →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ)
    (hPprogram : ∀ port, (Pprogram port)ᴴ = Pprogram port)
    (hPPprogram : ∀ port, Pprogram port * Pprogram port = Pprogram port)
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hxq : IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxK : IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (ρ : SubState A) :
    (spongeHardwiredRuntime Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀).eventWeight
        I (hardwiredProjector (unionTargetEvent Memory π truncate target H)) x
        (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity (emptyHardwiredCells Rate Capacity)
          memory₀).init.matrix) ≤
      (∑ n ∈ Finset.range queryCalls,
          (8 * preimageRateBound Rate Capacity (n + programCalls + 1 + H) bound fiberBound) ^
            (2⁻¹ : ℝ) +
        (spongeHardwiredRuntime Rate Capacity (emptyHardwiredCells Rate Capacity)
          memory₀).totalWeight I (hardwiredCost (fun _ _ ↦ 0)
            (fun port σ ↦ flipCost (unionTargetEvent Memory π truncate target H)
              (programPortKraus port) (Pprogram port) σ)) x
          (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity (emptyHardwiredCells Rate Capacity)
            memory₀).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 :=
  eventWeight_spongeHardwiredRuntime_le_reads (unionTargetEvent Memory π truncate target H)
    (fun _ _ _ memory' h ↦ mem_unionTargetEvent_memory π truncate target H memory' h)
    (upwardClosed_eventSlice_unionTargetEvent π truncate target H)
    (emptyHardwiredCells Rate Capacity) memory₀
    (hardwiredStart_notMem_unionTargetEvent π truncate target H memory₀)
    (fun n ↦ preimageRateBound Rate Capacity (n + programCalls + 1 + H) bound fiberBound)
    (fun _ _ ↦ preimageRateBound_ne_top _ _ _)
    (fun n _ hardwired memory ↦ freshCellBound_eventSlice_unionTargetEvent π truncate target H hπ
      hfiber (n + programCalls + 1) hardwired memory)
    _ (potential_programPortKraus_le _ Pprogram hPprogram hPPprogram) I x hxq hxK ρ

end reads

/-! ## The calls of the outcome of the ideal game -/

namespace SufCma

variable [Params]

/-- **The sponge calls of the outcome of the ideal game**: six per permutation call of the
adversary. -/
theorem isChargeBound_hardwiredGameOutcome_quantum (Δ : HardwiredData) (A : SchemeAdversary)
    {queries : ℕ} (hperm : ∀ pk, CallsAtMost (A pk) queries) :
    IFreeM.IsChargeBound (hardwiredGameOutcome Δ A) (portCharge quantumCharge) (6 * queries) := by
  let _ : ShakeTable := shakeTableOfView Δ.inner
  rw [hardwiredGameOutcome]
  refine (FreeM₂.isChargeBound_bind (n₂ := 0) ?_ fun run ↦ ?_).mono le_rfl
  · exact isChargeBound_hardwiredChallenged_quantum Δ (isChargeBound_logRequests permutationCharge
      _ [] (isChargeBound_withSigningLog (hperm _)))
  · exact FreeM₂.isChargeBound_bind (n₂ := 0)
      (isChargeBound_verifyReads_quantumCalls Δ.inner _ _ _) fun _ ↦
        IFreeM.isChargeBound_pure _ _

/-- **The classical calls of the outcome of the ideal game**: the signer's reads, the program
calls of the batches and the verifier's reads. -/
theorem isChargeBound_hardwiredGameOutcome_classical (Δ : HardwiredData) (A : SchemeAdversary)
    {num_signatures signBound batchBound : ℕ}
    (hrounds : ∀ message f,
      3 * hashRounds (queries f (digestComputation Δ.secretKey message)) ≤ signBound)
    (hbatch : ∀ log message answer, (Δ.batch log message answer).length ≤ batchBound)
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    IFreeM.IsChargeBound (hardwiredGameOutcome Δ A) (portCharge classicalCharge)
      ((signBound + batchBound) * num_signatures + 3 * verifyRoundBound) := by
  let _ : ShakeTable := shakeTableOfView Δ.inner
  rw [hardwiredGameOutcome]
  refine FreeM₂.isChargeBound_bind ?_ fun run ↦ ?_
  · exact isChargeBound_hardwiredChallenged_classical Δ hrounds hbatch
      (isChargeBound_logRequests signingCharge _ [] (isChargeBound_withSigningLog (hsign _)))
  · exact (FreeM₂.isChargeBound_bind (n₂ := 0)
      (isChargeBound_verifyReads_classicalCalls Δ.inner _ _ _) fun _ ↦
        IFreeM.isChargeBound_pure _ _).mono le_rfl

end SufCma

/-! ## A bad read log as the capped event -/

open SufCma

variable [Params] (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)

open scoped Classical in
/-- **The mass of a bad read log is at most the event weight of the capped event plus the read
error**, with the cap `H` at least the classical calls of the outcome of the ideal game. -/
theorem logBadMass_le_eventWeight_unionTarget [MeasurableSpace OutcomeValue] {coins : Coins}
    (hmeas : MeasurableSet {o | LogBad π seed coins o}) {H : ℕ}
    (hH : IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) H) :
    finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      (spongeHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits)
          ()).eventWeight .instruments
          (hardwiredProjector (unionTargetEvent Unit π rateDigest (coinTailTarget π seed coins) H))
          (hardwiredGameOutcome (coinData π seed coins) A)
          ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) +
        (3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512) := by
  have hruns := runsWithin_programmedRuntime_hardwiredWithin () _ hH 0
  refine logBadMass_le_eventWeight_of_supported π seed A hmeas _
    {s | HardwiredWithin H s.2.1} (fun p ↦ ?_) fun o hbad s hs hhold ↦
      ⟨hs, mem_targetBadEvent_of_holdsLog π seed hbad hhold⟩
  have h := querySupportedOn_run_branch_of_runsWithin _ .instruments hruns
    (querySupportedOn_init_programmedRuntime () (SubState.basis ()).matrix 0) p
  rw [Nat.zero_add] at h
  exact h

open scoped Classical in
/-- **The mass of a bad read log in terms of the flip costs.** For a permutation with
`GoodPermutation π bound` and the outcome of the ideal game making at most `quantumCalls` sponge
calls and `classicalCalls` classical calls, the mass of a bad read log is at most
`(∑_{n < quantumCalls} √(6 ε_n) + √(∑ flip costs))²` plus the read error, with `ε_n` the rates of
`preimageRateBound` at `n + classicalCalls + 1 + classicalCalls` (the hardwired cells are capped
at `classicalCalls`) and the flip costs of the read and program calls relative to the projectors
`Pread` and `Pprogram`. -/
theorem logBadMass_le_flipCost [MeasurableSpace OutcomeValue] {coins : Coins}
    (hmeas : MeasurableSet {o | LogBad π seed coins o}) {bound : ℕ}
    (hπ : GoodPermutation π bound) {quantumCalls classicalCalls : ℕ}
    (hxq : IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsClassical port then 0 else 1) quantumCalls)
    (hxK : IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) classicalCalls)
    (Pread : ReadPort RateBits CapacityBits Unit →
      Matrix (Unit × HardwiredRegister RateBits CapacityBits Unit)
        (Unit × HardwiredRegister RateBits CapacityBits Unit) ℂ)
    (hPread : ∀ port, (Pread port)ᴴ = Pread port)
    (hPPread : ∀ port, Pread port * Pread port = Pread port)
    (Pprogram : ProgramPort RateBits CapacityBits →
      Matrix (Unit × HardwiredRegister RateBits CapacityBits Unit)
        (Unit × HardwiredRegister RateBits CapacityBits Unit) ℂ)
    (hPprogram : ∀ port, (Pprogram port)ᴴ = Pprogram port)
    (hPPprogram : ∀ port, Pprogram port * Pprogram port = Pprogram port) :
    finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      (∑ n ∈ Finset.range quantumCalls,
          (6 * preimageRateBound RateBits CapacityBits (n + classicalCalls + 1 + classicalCalls)
            bound (2 ^ 944)) ^ (2⁻¹ : ℝ) +
        (spongeHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits)
          ()).totalWeight .instruments (hardwiredCost
            (fun port σ ↦ flipCost
              (unionTargetEvent Unit π rateDigest (coinTailTarget π seed coins) classicalCalls)
              (readPortKraus port) (Pread port) σ)
            (fun port σ ↦ flipCost
              (unionTargetEvent Unit π rateDigest (coinTailTarget π seed coins) classicalCalls)
              (programPortKraus port) (Pprogram port) σ))
          (hardwiredGameOutcome (coinData π seed coins) A)
          ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 +
        (3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512) :=
  (logBadMass_le_eventWeight_unionTarget π seed A hmeas hxK).trans
    (add_le_add (eventWeight_unionTargetEvent_le π rateDigest (coinTailTarget π seed coins)
      classicalCalls hπ (fun digest ↦ (card_fiber_rateDigest digest).le) () Pread hPread hPPread
      Pprogram hPprogram hPPprogram .instruments _ hxq hxK (SubState.basis ())) le_rfl)

open scoped Classical in
/-- **The mass of a bad read log, the reads charged like queries.** For a permutation with
`GoodPermutation π bound` and the outcome of the ideal game making at most `queryCalls` sponge
and read calls, `programCalls` program calls and `classicalCalls` classical calls, the mass of a
bad read log is at most `(∑_{n < queryCalls} √(8 ε_n) + √(∑ program flip costs))²` plus the read
error, with `ε_n` the rates of `preimageRateBound` at `n + programCalls + 1 + classicalCalls`
(the hardwired cells are capped at `classicalCalls`) and the flip costs of the program calls
relative to the projectors `Pprogram`. -/
theorem logBadMass_le_programFlipCost [MeasurableSpace OutcomeValue] {coins : Coins}
    (hmeas : MeasurableSet {o | LogBad π seed coins o}) {bound : ℕ}
    (hπ : GoodPermutation π bound) {queryCalls programCalls classicalCalls : ℕ}
    (hxq : IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (hxK : IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) classicalCalls)
    (Pprogram : ProgramPort RateBits CapacityBits →
      Matrix (Unit × HardwiredRegister RateBits CapacityBits Unit)
        (Unit × HardwiredRegister RateBits CapacityBits Unit) ℂ)
    (hPprogram : ∀ port, (Pprogram port)ᴴ = Pprogram port)
    (hPPprogram : ∀ port, Pprogram port * Pprogram port = Pprogram port) :
    finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      (∑ n ∈ Finset.range queryCalls,
          (8 * preimageRateBound RateBits CapacityBits (n + programCalls + 1 + classicalCalls)
            bound (2 ^ 944)) ^ (2⁻¹ : ℝ) +
        (spongeHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits)
          ()).totalWeight .instruments (hardwiredCost (fun _ _ ↦ 0)
            (fun port σ ↦ flipCost
              (unionTargetEvent Unit π rateDigest (coinTailTarget π seed coins) classicalCalls)
              (programPortKraus port) (Pprogram port) σ))
          (hardwiredGameOutcome (coinData π seed coins) A)
          ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 +
        (3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512) :=
  (logBadMass_le_eventWeight_unionTarget π seed A hmeas hxK).trans
    (add_le_add (eventWeight_unionTargetEvent_le_reads π rateDigest (coinTailTarget π seed coins)
      classicalCalls hπ (fun digest ↦ (card_fiber_rateDigest digest).le) () Pprogram hPprogram
      hPPprogram .instruments (hardwiredGameOutcome (coinData π seed coins) A) hxq hxP
      (SubState.basis ())) le_rfl)

open scoped Classical in
/-- **The mass of a bad read log by the program flip sets.** As
`logBadMass_le_programFlipCost` with the trivial projectors: each program call is charged the
weight of its flip set `programFlipSet`, the states outside the event that it moves into the
event. -/
theorem logBadMass_le_programFlipSet [MeasurableSpace OutcomeValue] {coins : Coins}
    (hmeas : MeasurableSet {o | LogBad π seed coins o}) {bound : ℕ}
    (hπ : GoodPermutation π bound) {queryCalls programCalls classicalCalls : ℕ}
    (hxq : IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (hxK : IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) classicalCalls) :
    finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      (∑ n ∈ Finset.range queryCalls,
          (8 * preimageRateBound RateBits CapacityBits (n + programCalls + 1 + classicalCalls)
            bound (2 ^ 944)) ^ (2⁻¹ : ℝ) +
        (spongeHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits)
          ()).totalWeight .instruments (hardwiredCost (fun _ _ ↦ 0)
            (fun port σ ↦ potential (hardwiredProjector (programFlipSet
              (unionTargetEvent Unit π rateDigest (coinTailTarget π seed coins) classicalCalls)
              port)) σ))
          (hardwiredGameOutcome (coinData π seed coins) A)
          ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 +
        (3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512) := by
  refine (logBadMass_le_programFlipCost π seed A hmeas hπ hxq hxP hxK (fun _ ↦ 0)
    (fun _ ↦ conjTranspose_zero) (fun _ ↦ Matrix.zero_mul 0)).trans ?_
  gcongr
  refine tsum_le_tsum fun j ↦ QuantumRuntime.queryWeight_mono _ _ ?_ _
    ((SubState.basis ()).prod _).posSemidef j
  rintro ((_ | _) | port) σ hσ
  · exact le_rfl
  · exact le_rfl
  · exact flipCost_programPortKraus_zero_le _ _ σ hσ

end leanSphincs.Quantum

end
