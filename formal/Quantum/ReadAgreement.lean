module

public import Quantum.TraceCoverage

@[expose] public section

/-!
# The verifier's read log agrees with the register

Slice S4 of `quantum-security/qrpm-design.md` (§7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2). The win outside `H` is classified at the union view of
the verifier's read log; at the purified runtime a read projects the key register onto its
outcome, so the outcome is the value of the cell at the state, and at a hardwired cell its
hardwired value. This file carries that fact from one read to the verifier's final log:

* **runs within supports** (`RunsWithin`): the Hoare triple of `CallsWithin` without the
  charged calls, in which the support after a call may depend on the call's result; every
  `CallsWithin` triple is one (`CallsWithin.runsWithin`), and the final states lie in the
  postcondition (`querySupportedOn_run_branch_of_runsWithin`);
* **a read returns the value at the state** (`readValue`, `purifiedHardwiredReadKraus_ne_zero`,
  `querySupportedOn_purified_read`): the key of the cell, overwritten by the hardwired cells,
  so the hardwired value at a hardwired cell (`readValue_of_cell_eq_some`); reads keep the key
  triple and the hardwired cells;
* **the read programs keep their log agreeing** (`LogAgrees`, `runsWithin_readCall`,
  `runsWithin_cachedRead`, `runsWithin_stepReads`, `runsWithin_absorbReads`,
  `runsWithin_answerReads`, `runsWithin_readEval`, `runsWithin_verifyReads`): every logged cell
  holds the value a read of it returns at the state the program ends at, and since no read
  returns the empty outcome, every round is determined and the verifier ends still reading;
* **the final states of the game** (`readStates`, `runsWithin_purified_hardwiredGameOutcome`,
  `winFreeMass_eq_agree`): the mass of a win outside `H` is its mass at ideal public states
  whose read log agrees and determines the verifier's trace; there, a logged cell of the ideal
  records of a pool input of the verifier's trace holds its hardwired value
  (`cell_eq_of_mem_winAgreeSet`).

**Status.** The hardwired values are tied to the coin records in `Quantum/IdealValues.lean`, and
the union view's answer at a pool input of the trace in `Quantum/TraceAnswers.lean`. No security
theorem is proved here.
-/

open Matrix Finset
open leanSphincs.Keccak (padFirst)
open scoped Kronecker ENNReal

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

/-! ## Runs within result-dependent supports -/

section generic

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {W : QReg → Type w}
  (R : QuantumRuntime spec)

/-- **Runs within supports**: `RunsWithin R S x T` says that, run on `R` from a state supported
on `S`, the program `x` stops at every leaf `y` on the register `u` at a state supported on
`T u y`. Unlike `CallsWithin`, the support after a call may depend on the call's result. -/
inductive RunsWithin :
    Set R.D → {A : QReg} → QuantumComp L spec W A → (∀ u, W u → Set R.D) → Prop
  /-- A leaf: the support is inside the postcondition at the leaf. -/
  | pure {A : QReg} (S : Set R.D) (y : W A) (T : ∀ u, W u → Set R.D) (hT : S ⊆ T A y) :
    RunsWithin S (QuantumComp.pure y) T
  /-- A local operation keeps the support. -/
  | primBind {A : QReg} (S : Set R.D) (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L spec W (L.next o b)) (T : ∀ u, W u → Set R.D)
    (h : ∀ b, RunsWithin S (k b) T) : RunsWithin S (QuantumComp.primBind o k) T
  /-- A call moves the support along the port's step, to a support depending on the result. -/
  | queryBind {A : QReg} (S : Set R.D) (port : spec.Port) (S' : spec.Result port → Set R.D)
    (E : QReg) (ℓ : A ≃ spec.In port × E)
    (k : spec.Result port → QuantumComp L spec W (QReg.of (spec.Out port × E)))
    (T : ∀ u, W u → Set R.D)
    (hstep : ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) S σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) (S' r) ((R.step port).branch r σ))
    (h : ∀ r, RunsWithin (S' r) (k r) T) : RunsWithin S (QuantumComp.queryBind port E ℓ k) T

variable {R}

/-- A triple holds from a smaller precondition and to a larger postcondition. -/
theorem RunsWithin.mono {S S' : Set R.D} {T T' : ∀ u, W u → Set R.D} (hS : S' ⊆ S)
    (hT : ∀ u y, T u y ⊆ T' u y) {A : QReg} {x : QuantumComp L spec W A}
    (h : RunsWithin R S x T) : RunsWithin R S' x T' := by
  induction h generalizing S' with
  | pure S y T hT₀ => exact .pure S' y T' (hS.trans (hT₀.trans (hT _ y)))
  | primBind S o k T _ ih => exact .primBind S' o k T' fun b ↦ ih b hS hT
  | queryBind S port S₁ E ℓ k T hstep _ ih =>
    exact .queryBind S' port S₁ E ℓ k T' (fun r σ hσ ↦ hstep r σ (hσ.mono hS))
      fun r ↦ ih r subset_rfl hT

/-- Sequencing: a triple followed, at every leaf, by a triple from the postcondition at it. -/
theorem RunsWithin.bind {Y : QReg → Type w} {S : Set R.D} {T : ∀ u, W u → Set R.D} {A : QReg}
    {x : QuantumComp L spec W A} (h : RunsWithin R S x T)
    {g : ∀ u, W u → QuantumComp L spec Y u} {T' : ∀ u, Y u → Set R.D}
    (hg : ∀ u y, RunsWithin R (T u y) (g u y) T') :
    RunsWithin R S (x.bind g) T' := by
  induction h with
  | pure S y T hT =>
    rw [QuantumComp.pure_bind]
    exact (hg _ y).mono hT fun _ _ ↦ subset_rfl
  | primBind S o k T _ ih =>
    rw [QuantumComp.primBind_bind]
    exact .primBind S o _ T' fun b ↦ ih b hg
  | queryBind S port S' E ℓ k T hstep _ ih =>
    rw [QuantumComp.queryBind_bind]
    exact .queryBind S port S' E ℓ _ T' hstep fun r ↦ ih r hg

/-- A program whose calls are within an invariant runs within its supports. -/
theorem CallsWithin.runsWithin {charged : spec.Port → Prop} {Inv : Set R.D} {S : Set R.D}
    {T : ∀ u, W u → Set R.D} {A : QReg} {x : QuantumComp L spec W A}
    (h : CallsWithin R charged Inv S x T) : RunsWithin R S x T := by
  induction h with
  | pure S y T hT => exact .pure S y T hT
  | primBind S o k T _ ih => exact .primBind S o k T ih
  | queryBind S S' port E ℓ k T _ hstep _ ih =>
    exact .queryBind S port (fun _ ↦ S') E ℓ k T hstep ih

/-- A call moved along one result of a step whose branch at that result keeps a support. -/
theorem querySupportedOn_queryStep_of_branch (From To : Set R.D) (port : spec.Port)
    (r : spec.Result port)
    (hport : ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ,
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) From σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) To ((R.step port).branch r σ))
    {A : QReg} (E : QReg) (ℓ : A ≃ spec.In port × E)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (h : QuerySupportedOn (fun m : A × R.D ↦ m.2) From ρ) :
    QuerySupportedOn (fun m : (spec.Out port × E) × R.D ↦ m.2) To
      ((R.queryStep port E ℓ).branch r ρ) := by
  rw [QuantumRuntime.queryStep_branch_apply, DSubInstrument.branch_frame_apply]
  have h₁ := (h.branch_relabel (QuantumRuntime.queryEquivIn ℓ R.D)).imp
    (q' := fun m : (spec.In port × R.D) × E ↦ m.1.2) (S' := From) fun m hm ↦ by
      obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivIn ℓ R.D).surjective m
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm
  have h₂ := QuerySupportedOn.amplify_fst (q := fun m : spec.In port × R.D ↦ m.2)
    (q' := fun m : spec.Out port × R.D ↦ m.2) (fun σ hσ ↦ hport σ hσ) h₁
  refine (h₂.branch_relabel (QuantumRuntime.queryEquivOut _ R.D E)).imp fun m hm ↦ ?_
  obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivOut _ R.D E).surjective m
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm

variable (R) in
/-- **The final states of a program running within supports lie in its postcondition**: run
from a state supported on the precondition, the final state at the leaf `⟨u, y⟩` is supported
on the postcondition at `y`. -/
theorem querySupportedOn_run_branch_of_runsWithin (I : L.Interp) {S : Set R.D}
    {T : ∀ u, W u → Set R.D} {A : QReg} {x : QuantumComp L spec W A} (h : RunsWithin R S x T)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) S ρ)
    (p : Σ u, W u) :
    QuerySupportedOn (fun m : p.1 × R.D ↦ m.2) (T p.1 p.2) ((R.run I x).branch p ρ) := by
  induction h with
  | pure S y T hT =>
    rw [run_pure]
    by_cases hp : p = ⟨_, y⟩
    · subst hp
      rw [DSubInstrument.branch_ret_self, LinearMap.id_apply]
      exact hρ.mono hT
    · rw [DSubInstrument.branch_ret_of_ne _ hp, LinearMap.zero_apply]
      exact querySupportedOn_zero _ _
  | primBind S o k T _ ih =>
    rw [run_primBind, DSubInstrument.branch_bind_apply]
    exact querySupportedOn_tsum fun b ↦
      ih b (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ _)
  | queryBind S port S' E ℓ k T hstep _ ih =>
    rw [run_queryBind, DSubInstrument.branch_bind_apply]
    exact querySupportedOn_tsum fun r ↦
      ih r (querySupportedOn_queryStep_of_branch S (S' r) port r (hstep r) E ℓ hρ)

/-! ### Fixed-register programs -/

theorem runsWithin_pure₂ {A : QReg} {α : Type w} (S : Set R.D) (a : α)
    (T : ∀ u, QuantumComp₂.Leaf A α u → Set R.D) (hT : S ⊆ T A ⟨rfl, a⟩) :
    RunsWithin R S (QuantumComp₂.pure a : QuantumComp₂ L spec A A α) T :=
  .pure S _ T hT

theorem runsWithin_bind₂ {A B C : QReg} {α β : Type w} {S : Set R.D}
    {T : ∀ u, QuantumComp₂.Leaf B α u → Set R.D} {T' : ∀ u, QuantumComp₂.Leaf C β u → Set R.D}
    {x : QuantumComp₂ L spec A B α} {g : α → QuantumComp₂ L spec B C β}
    (h : RunsWithin R S x T) (hg : ∀ a, RunsWithin R (T B ⟨rfl, a⟩) (g a) T') :
    RunsWithin R S (x.bind g) T' :=
  h.bind fun _ l ↦ by
    obtain ⟨rfl, a⟩ := l
    exact hg a

theorem runsWithin_map₂ {A B : QReg} {α β : Type w} {S : Set R.D}
    {T : ∀ u, QuantumComp₂.Leaf B α u → Set R.D} {T' : ∀ u, QuantumComp₂.Leaf B β u → Set R.D}
    {x : QuantumComp₂ L spec A B α} (f : α → β) (h : RunsWithin R S x T)
    (hf : ∀ a, T B ⟨rfl, a⟩ ⊆ T' B ⟨rfl, f a⟩) :
    RunsWithin R S (x.map f) T' := by
  rw [QuantumComp₂.map_eq_bind_pure]
  exact runsWithin_bind₂ h fun a ↦ runsWithin_pure₂ _ _ _ (hf a)

/-- A single call returning its result: the support moves along the port's step to a support
depending on the result. -/
theorem runsWithin_query₂ {A : QReg} (S : Set R.D) (port : spec.Port)
    (S' : spec.Result port → Set R.D) (E : QReg) (ℓ : A ≃ spec.In port × E)
    (hstep : ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) S σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) (S' r) ((R.step port).branch r σ)) :
    RunsWithin R S (QuantumComp₂.query (L := L) port E ℓ) (fun _ l ↦ S' l.2) :=
  .queryBind S port S' E ℓ _ _ hstep fun r ↦ .pure (S' r) _ _ subset_rfl

/-- A local subinstrument keeps the support. -/
theorem runsWithin_act {A B : QReg} {α : Type} (S : Set R.D) (p : SubInstrument A B α) :
    RunsWithin R S (QComp.act (spec := spec) p) (fun _ _ ↦ S) :=
  .primBind S _ _ _ fun _ ↦ .pure S _ _ subset_rfl

end generic

/-! ## The read ports of the purified runtime -/

section reads

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type}

/-- **The value a read returns** at a register state: the key of the cell, overwritten by the
hardwired cells over the runtime's table. -/
def readValue (T : HardwiredCells Rate Capacity) (s : PurifiedRegister Rate Capacity Memory)
    (cell : SpongeCell Rate Capacity) : cell.Value :=
  (overwriteKeys (hardwiredView s.2.1 T) s.1).at cell

/-- A read of a hardwired cell returns its hardwired value. -/
theorem readValue_of_cell_eq_some (T : HardwiredCells Rate Capacity)
    {s : PurifiedRegister Rate Capacity Memory} {cell : SpongeCell Rate Capacity}
    {value : cell.Value} (h : s.2.1.cell cell = some value) : readValue T s cell = value := by
  rw [readValue, overwriteKeys_at, hardwiredView_cell, h, Option.some_or, Option.getD_some]

/-- **A log agrees with a register state**: every logged cell holds the value a read of it
returns at the state. -/
def LogAgrees (T : HardwiredCells Rate Capacity) (log : HardwiredCells Rate Capacity)
    (s : PurifiedRegister Rate Capacity Memory) : Prop :=
  ∀ (cell : SpongeCell Rate Capacity) (value : cell.Value), log.cell cell = some value →
    readValue T s cell = value

/-- At a hardwired cell, an agreeing log holds the hardwired value. -/
theorem LogAgrees.eq_of_cell_eq_some {T log : HardwiredCells Rate Capacity}
    {s : PurifiedRegister Rate Capacity Memory} (h : LogAgrees T log s)
    {cell : SpongeCell Rate Capacity} {value logged : cell.Value}
    (hs : s.2.1.cell cell = some value) (hlog : log.cell cell = some logged) : logged = value :=
  (h cell logged hlog).symm.trans (readValue_of_cell_eq_some T hs)

theorem logAgrees_empty (T : HardwiredCells Rate Capacity)
    (s : PurifiedRegister Rate Capacity Memory) :
    LogAgrees T (emptyHardwiredCells Rate Capacity) s := fun cell _ h ↦ by
  rw [cell_emptyHardwiredCells] at h
  cases h

omit [Fintype Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem logAgrees_updateCapacityKeyIn {T log : HardwiredCells Rate Capacity}
    {s : PurifiedRegister Rate Capacity Memory} (h : LogAgrees T log s) {block : Rate}
    {value : Capacity} (hv : readValue T s (.capacityKeyIn block) = value) :
    LogAgrees T (updateCapacityKeyIn log block value) s := by
  intro cell w hw
  cases cell with
  | capacityKeyIn b =>
    by_cases hb : b = block
    · subst hb
      have hw' : value = w := by
        simpa [SpongeDatabaseRegister.cell] using hw
      rw [← hw']
      exact hv
    · exact h _ w (by simpa [SpongeDatabaseRegister.cell, hb] using hw)
  | capacityKeyOut m => exact h _ w hw
  | rateKey c => exact h _ w hw

omit [Fintype Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem logAgrees_updateCapacityKeyOut {T log : HardwiredCells Rate Capacity}
    {s : PurifiedRegister Rate Capacity Memory} (h : LogAgrees T log s) {rateMid : Rate}
    {value : Capacity} (hv : readValue T s (.capacityKeyOut rateMid) = value) :
    LogAgrees T (updateCapacityKeyOut log rateMid value) s := by
  intro cell w hw
  cases cell with
  | capacityKeyIn b => exact h _ w hw
  | capacityKeyOut m =>
    by_cases hm : m = rateMid
    · subst hm
      have hw' : value = w := by
        simpa [SpongeDatabaseRegister.cell] using hw
      rw [← hw']
      exact hv
    · exact h _ w (by simpa [SpongeDatabaseRegister.cell, hm] using hw)
  | rateKey c => exact h _ w hw

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] in
theorem logAgrees_updateRateKey {T log : HardwiredCells Rate Capacity}
    {s : PurifiedRegister Rate Capacity Memory} (h : LogAgrees T log s) {capacity : Capacity}
    {value : Rate} (hv : readValue T s (.rateKey capacity) = value) :
    LogAgrees T (updateRateKey log capacity value) s := by
  intro cell w hw
  cases cell with
  | capacityKeyIn b => exact h _ w hw
  | capacityKeyOut m => exact h _ w hw
  | rateKey c =>
    by_cases hc : c = capacity
    · subst hc
      have hw' : value = w := by
        simpa [SpongeDatabaseRegister.cell] using hw
      rw [← hw']
      exact hv
    · exact h _ w (by simpa [SpongeDatabaseRegister.cell, hc] using hw)

variable [DecidableEq Memory]

/-- **A nonzero entry of a purified read port** keeps the key triple and the hardwired cells,
and its outcome is the value the read returns at the state before it. -/
theorem purifiedHardwiredReadKraus_ne_zero (T : HardwiredCells Rate Capacity)
    (port : ReadPort Rate Capacity Memory) (r : port.Result)
    {p p' : Unit × PurifiedRegister Rate Capacity Memory}
    (h : purifiedHardwiredReadKraus T port r p p' ≠ 0) :
    p.2.1 = p'.2.1 ∧ p.2.2.1 = p'.2.2.1 ∧
      port.outcome r = some (readValue T p'.2 port.cell) := by
  cases port <;>
  · simp only [purifiedHardwiredReadKraus, kroneckerMap_apply, classicalKraus, of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · simp only [keyProjector, diagonal_apply] at h'
      split_ifs at h' with htr hout
      · have hcells := congrArg Prod.fst hacc.2
        refine ⟨htr, hcells, ?_⟩
        simp only [ReadPort.outcome, ReadPort.cell, readValue]
        rw [← htr]
        exact hout
      · exact absurd rfl h'
      · exact absurd rfl h'
    · exact absurd rfl h'

variable [Fintype Memory] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity]

/-- **A read step moves the support to the states whose read value is the outcome.** -/
theorem querySupportedOn_purified_read (T : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : ReadPort Rate Capacity Memory)
    (r : (hardwiredSpec Rate Capacity Memory).Result (.inl (.inr port)))
    (S : Set (PurifiedRegister Rate Capacity Memory))
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In (.inl (.inr port)) ×
      QReg.of (PurifiedRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In (.inl (.inr port)) ×
        QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In (.inl (.inr port)) ×
      PurifiedRegister Rate Capacity Memory ↦ m.2) S σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out (.inl (.inr port)) ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s | ∃ s' ∈ S, s.1 = s'.1 ∧ s.2.1 = s'.2.1 ∧
        port.outcome r = some (readValue T s' port.cell)}
      (((purifiedHardwiredRuntime Rate Capacity T memory₀).step (.inl (.inr port))).branch r
        σ) := by
  rw [purifiedHardwiredRuntime_branch]
  refine hσ.conj fun p p' hK hp' ↦ ?_
  obtain ⟨h₁, h₂, h₃⟩ := purifiedHardwiredReadKraus_ne_zero T port r hK
  exact ⟨p'.2, hp', h₁, h₂, h₃⟩

end reads

/-! ## The read programs of the purified runtime -/

section programs

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] (T : HardwiredCells Rate Capacity) {B : QReg}

/-- **A read call** returns the value of its cell at the state. -/
theorem runsWithin_readCall (S : Set (PurifiedRegister Rate Capacity Unit))
    (port : ReadPort Rate Capacity Unit) :
    RunsWithin (purifiedHardwiredRuntime Rate Capacity T ()) S (readCall (B := B) port)
      (fun _ l ↦ S ∩ {s | port.outcome l.2 = some (readValue T s port.cell)}) := by
  have hquery : RunsWithin (purifiedHardwiredRuntime Rate Capacity T ()) S
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := hardwiredSpec Rate Capacity Unit)
        (.inl (.inr port)) B (readSplit port))
      (fun _ l ↦ S ∩ {s | port.outcome l.2 = some (readValue T s port.cell)}) :=
    runsWithin_query₂ (R := purifiedHardwiredRuntime Rate Capacity T ()) S _
      (fun r : (hardwiredSpec Rate Capacity Unit).Result (.inl (.inr port)) ↦
        S ∩ {s | port.outcome r = some (readValue T s port.cell)}) _ _
      fun r σ hσ ↦ (querySupportedOn_purified_read T () port r S hσ).mono fun s hs ↦ by
        obtain ⟨s', hs', h₁, h₂, h₃⟩ := hs
        have hs : s = s' := Prod.ext h₁ (Prod.ext h₂ rfl)
        subst hs
        exact ⟨hs', h₃⟩
  unfold readCall
  exact runsWithin_bind₂ hquery fun r ↦
    runsWithin_bind₂ (runsWithin_act _ _) fun _ ↦ runsWithin_pure₂ _ _ _ subset_rfl

theorem runsWithin_readCapacityKeyInCell (S : Set (PurifiedRegister Rate Capacity Unit))
    (block : Rate) :
    RunsWithin (purifiedHardwiredRuntime Rate Capacity T ()) S
      (readCapacityKeyInCell (B := B) (Memory := Unit) block)
      (fun _ l ↦ S ∩ {s | l.2 = some (readValue T s (.capacityKeyIn block))}) :=
  runsWithin_map₂ _ (runsWithin_readCall T S _) fun _ ↦ subset_rfl

theorem runsWithin_readCapacityKeyOutCell (S : Set (PurifiedRegister Rate Capacity Unit))
    (rateMid : Rate) :
    RunsWithin (purifiedHardwiredRuntime Rate Capacity T ()) S
      (readCapacityKeyOutCell (B := B) (Memory := Unit) rateMid)
      (fun _ l ↦ S ∩ {s | l.2 = some (readValue T s (.capacityKeyOut rateMid))}) :=
  runsWithin_map₂ _ (runsWithin_readCall T S _) fun _ ↦ subset_rfl

theorem runsWithin_readRateKeyCell (S : Set (PurifiedRegister Rate Capacity Unit))
    (capacity : Capacity) :
    RunsWithin (purifiedHardwiredRuntime Rate Capacity T ()) S
      (readRateKeyCell (B := B) (Memory := Unit) capacity)
      (fun _ l ↦ S ∩ {s | l.2 = some (readValue T s (.rateKey capacity))}) :=
  runsWithin_map₂ _ (runsWithin_readCall T S _) fun _ ↦ subset_rfl

/-- **A cached read** returns the value of its cell at the state, when the logged value is. -/
theorem runsWithin_cachedRead (cell : SpongeCell Rate Capacity) (logged : Option cell.Value)
    (read : QComp (hardwiredSpec Rate Capacity Unit) B B (Option cell.Value))
    (S : Set (PurifiedRegister Rate Capacity Unit))
    (hread : RunsWithin (purifiedHardwiredRuntime Rate Capacity T ()) S read
      (fun _ l ↦ S ∩ {s | l.2 = some (readValue T s cell)}))
    (hS : ∀ s ∈ S, ∀ value, logged = some value → readValue T s cell = value) :
    RunsWithin (purifiedHardwiredRuntime Rate Capacity T ()) S (cachedRead logged read)
      (fun _ l ↦ S ∩ {s | l.2.1 = some (readValue T s cell)}) := by
  cases logged with
  | none => exact runsWithin_map₂ _ hread fun _ ↦ subset_rfl
  | some value =>
    exact runsWithin_pure₂ _ _ _ fun s hs ↦
      ⟨hs, show some value = some (readValue T s cell) by rw [hS s hs value rfl]⟩

variable (π : Equiv.Perm (Rate × Capacity)) (S : Set (PurifiedRegister Rate Capacity Unit))

/-- **A round keeps the log agreeing and is determined**: from a state where the log agrees,
the round's log agrees with the state it ends at, and the round's result is a state (a read of
the purified runtime never returns the empty outcome). -/
theorem runsWithin_stepReads (log : HardwiredCells Rate Capacity) (state : Rate × Capacity)
    (block : Rate) :
    RunsWithin (purifiedHardwiredRuntime Rate Capacity T ()) (S ∩ {s | LogAgrees T log s})
      (stepReads π (B := B) (Memory := Unit) log state block)
      (fun _ l ↦ S ∩ {s | LogAgrees T l.2.1.2 s ∧ l.2.1.1.isSome = true}) := by
  rw [stepReads]
  refine runsWithin_bind₂ (runsWithin_cachedRead T (.capacityKeyIn (state.1 + block)) _ _ _
    (runsWithin_readCapacityKeyInCell T _ _) fun s hs v hv ↦ hs.2 _ v hv) ?_
  rintro ⟨_ | keyIn, hIn⟩
  · exact runsWithin_pure₂ _ _ _ fun s hs ↦ (Option.some_ne_none _ hs.2.symm).elim
  refine runsWithin_bind₂ (RunsWithin.mono ?_ (fun _ _ ↦ subset_rfl) (runsWithin_cachedRead T
    (.capacityKeyOut (π (state.1 + block, state.2 + keyIn)).1) _ _
    (S ∩ {s | LogAgrees T (updateCapacityKeyIn log (state.1 + block) keyIn) s})
    (runsWithin_readCapacityKeyOutCell T _ _) fun s hs v hv ↦ hs.2 _ v hv)) ?_
  · rintro s ⟨⟨hs, hlog⟩, hv⟩
    exact ⟨hs, logAgrees_updateCapacityKeyIn hlog (Option.some.inj hv).symm⟩
  rintro ⟨_ | keyOut, hOut⟩
  · exact runsWithin_pure₂ _ _ _ fun s hs ↦ (Option.some_ne_none _ hs.2.symm).elim
  refine runsWithin_bind₂ (RunsWithin.mono ?_ (fun _ _ ↦ subset_rfl) (runsWithin_cachedRead T
    (.rateKey ((π (state.1 + block, state.2 + keyIn)).2 + keyOut)) _ _
    (S ∩ {s | LogAgrees T (updateCapacityKeyOut (updateCapacityKeyIn log (state.1 + block)
      keyIn) (π (state.1 + block, state.2 + keyIn)).1 keyOut) s})
    (runsWithin_readRateKeyCell T _ _) fun s hs v hv ↦ hs.2 _ v hv)) ?_
  · rintro s ⟨⟨hs, hlog⟩, hv⟩
    exact ⟨hs, logAgrees_updateCapacityKeyOut hlog (Option.some.inj hv).symm⟩
  rintro ⟨_ | keyRate, hRate⟩
  · exact runsWithin_pure₂ _ _ _ fun s hs ↦ (Option.some_ne_none _ hs.2.symm).elim
  · exact runsWithin_pure₂ _ _ _ fun s hs ↦
      ⟨hs.1.1, logAgrees_updateRateKey hs.1.2 (Option.some.inj hs.2).symm, rfl⟩

/-- **The blocks of an input keep the log agreeing and are determined.** -/
theorem runsWithin_absorbReads :
    ∀ (log : HardwiredCells Rate Capacity) (state : Rate × Capacity) (blocks : List Rate),
      RunsWithin (purifiedHardwiredRuntime Rate Capacity T ()) (S ∩ {s | LogAgrees T log s})
        (absorbReads π (B := B) (Memory := Unit) log state blocks)
        (fun _ l ↦ S ∩ {s | LogAgrees T l.2.1.2 s ∧ l.2.1.1.isSome = true})
  | _, _, [] => by
    rw [absorbReads]
    exact runsWithin_pure₂ _ _ _ fun s hs ↦ ⟨hs.1, hs.2, rfl⟩
  | log, state, block :: rest => by
    rw [absorbReads]
    refine runsWithin_bind₂ (runsWithin_stepReads T π S log state block) ?_
    rintro ⟨⟨_ | state', log'⟩, h⟩
    · exact runsWithin_pure₂ _ _ _ fun s hs ↦ (Bool.false_ne_true hs.2.2).elim
    · refine runsWithin_map₂ _ (RunsWithin.mono ?_ (fun _ _ ↦ subset_rfl)
        (runsWithin_absorbReads log' state' rest)) fun _ ↦ subset_rfl
      exact fun s hs ↦ ⟨hs.1, hs.2.1⟩

end programs

/-! ## The verifier keeps its log agreeing -/

section verifier

variable [Params] (T : HardwiredCells RateBits CapacityBits) (π : Equiv.Perm SpongeState)
  {B : QReg}

/-- **A query keeps the log agreeing and is determined.** -/
theorem runsWithin_answerReads (S : Set PurifiedState) (log : ReadLog) (input : HashInput) :
    RunsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ())
      (S ∩ {s | LogAgrees T log s}) (answerReads π (B := B) (Memory := Unit) log input)
      (fun _ l ↦ S ∩ {s | LogAgrees T l.2.1.2.1 s ∧ l.2.1.2.2 = true}) :=
  runsWithin_map₂ _ (runsWithin_absorbReads T π S log 0 _) fun _ ↦ subset_rfl

/-- **A classical computation keeps the log agreeing**, and keeps reading when it starts
reading. -/
theorem runsWithin_readEval {α : Type} :
    ∀ (S : Set PurifiedState) (ok : Bool) (log : ReadLog) (oa : OracleComp HashSpec α),
      RunsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ())
        (S ∩ {s | LogAgrees T log s}) (readEval π (B := B) (Memory := Unit) ok log oa)
        (fun _ l ↦ S ∩ {s | LogAgrees T l.2.1.2.1 s ∧ (ok = true → l.2.1.2.2 = true)})
  | S, ok, log, .pure value => by
    rw [readEval]
    exact runsWithin_pure₂ _ _ _ fun s hs ↦ ⟨hs.1, hs.2, id⟩
  | S, true, log, .liftBind input continuation => by
    rw [readEval]
    refine runsWithin_bind₂ (runsWithin_answerReads T π S log input) fun r ↦ ?_
    refine runsWithin_map₂ _ (RunsWithin.mono ?_ (fun _ _ ↦ subset_rfl)
      (runsWithin_readEval (S ∩ {_s | r.1.2.2 = true}) r.1.2.2 r.1.2.1 (continuation r.1.1)))
      fun _ s hs ↦ ⟨hs.1.1, hs.2.1, fun _ ↦ hs.2.2 hs.1.2⟩
    exact fun s hs ↦ ⟨⟨hs.1, hs.2.2⟩, hs.2.1⟩
  | S, false, log, .liftBind input continuation => by
    rw [readEval]
    exact runsWithin_map₂ _ (runsWithin_readEval S false log _) fun _ ↦ subset_rfl

/-- **The verifier's read log agrees with the state it ends at**, and the verifier ends still
reading. -/
theorem runsWithin_verifyReads [ShakeTable] (S : Set PurifiedState) (publicKey : PublicKey)
    (message : Message) (signature : Signature) :
    RunsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) S
      (verifyReads π (B := B) (Memory := Unit) publicKey message signature)
      (fun _ l ↦ S ∩ {s | LogAgrees T l.2.1.2.1 s ∧ l.2.1.2.2 = true}) := by
  refine (runsWithin_readEval T π S true (emptyHardwiredCells RateBits CapacityBits) _).mono ?_ ?_
  · intro s hs
    exact ⟨hs, logAgrees_empty T s⟩
  · intro _ _ s hs
    exact ⟨hs.1, hs.2.1, hs.2.2 rfl⟩

end verifier

/-! ## The final states of the ideal game -/

section game

variable [Params] (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **The read states of an outcome**: the verifier's read log agrees with the register, the
verifier ended still reading, its log determines every input of its trace, and its verdict is
the verification at the union view of its log. -/
def readStates (T : HardwiredCells RateBits CapacityBits) (publicKey : PublicKey)
    (o : OutcomeValue) : Set PurifiedState :=
  {s | LogAgrees T o.2.2.1 s ∧ o.2.2.2 = true ∧
    (∀ input ∈ verifierTrace π publicKey o, Determines π o.2.2.1.toSpongeDatabases input) ∧
    o.2.1 = evalWithAnswerFn (unionKeccak π o.2.2.1.toSpongeDatabases)
      (Concrete.verify publicKey o.1.1.1 o.1.1.2 : OracleComp HashSpec Bool)}

/-- **The outcome of the ideal game ends at read states**: from the ideal public cells of the
empty transcript, the outcome ends at an ideal public state at which the verifier's read log
agrees with the register and determines the verifier's trace. -/
theorem runsWithin_purified_hardwiredGameOutcome (T : HardwiredCells RateBits CapacityBits)
    (A : SchemeAdversary) :
    RunsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ())
      (idealPublicAt π seed coins []) (hardwiredGameOutcome (coinData π seed coins) A)
      (fun _ l ↦ idealPublicStates π seed coins ∩
        readStates π T (coinData π seed coins).publicKey l.2) := by
  let _ : ShakeTable := shakeTableOfView π
  rw [hardwiredGameOutcome, coinData_inner, coinData_publicKey]
  refine runsWithin_bind₂ (callsWithin_purified_hardwiredChallenged π seed coins T
    (A (coinSeeded seed coins).publicKey) [] []).runsWithin fun run ↦ ?_
  refine runsWithin_bind₂ (runsWithin_verifyReads T π (idealPublicStates π seed coins) _ _ _)
    fun result ↦ ?_
  exact runsWithin_pure₂ _ _ _ fun s hs ↦
    ⟨hs.1, hs.2.1, hs.2.2, result.2.2.2.1 hs.2.2, result.2.2.1⟩

variable (A : SchemeAdversary)

/-- **The mass of a win outside `H` is its mass at the ideal public states at which the
verifier's read log agrees with the register.** -/
theorem winFreeMass_eq_agree :
    winFreeMass π seed A coins =
      finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
        (fun p ↦ winFreeSet π seed coins p ∩ {a | a.2 ∈ idealPublicStates π 0 coins ∩
          readStates π (emptyHardwiredCells RateBits CapacityBits)
            (coinData π seed coins).publicKey p.2.2}) := by
  unfold winFreeMass finalMass
  rw [coinData_seed coins seed 0 π]
  refine tsum_congr fun p ↦ ?_
  have h := querySupportedOn_run_branch_of_runsWithin _ .instruments
    (runsWithin_purified_hardwiredGameOutcome π 0 coins
      (emptyHardwiredCells RateBits CapacityBits) A)
    (querySupportedOn_init_idealPublicAt π 0 coins (emptyHardwiredCells RateBits CapacityBits)) p
  dsimp only
  exact diagonalMass_inter_of_supportedOn _ h

/-- **At a final state of a win outside `H` with an agreeing read log, the verifier read the
hardwired value at every cell of the ideal records of a pool input of its trace**, under the
non-head condition: every such cell is hardwired, and a logged one holds its hardwired value. -/
theorem cell_eq_of_mem_winAgreeSet (hgood : GoodNonHeads π coins)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winFreeSet π seed coins p ∩ {a | a.2 ∈ idealPublicStates π 0 coins ∩
      readStates π (emptyHardwiredCells RateBits CapacityBits)
        (coinData π seed coins).publicKey p.2.2})
    {t : HashInput} (ht : t ∈ verifierTrace π (coinData π seed coins).publicKey p.2.2)
    (hin : t ∈ honestPool (coinSeeded 0 coins)) {port : ProgramPort RateBits CapacityBits}
    (hport : port ∈ idealPorts π coins t) {value : port.cell.Value}
    (hlog : p.2.2.2.2.1.cell port.cell = some value) :
    a.2.2.1.cell port.cell = some value := by
  obtain ⟨hwin, hpublic, hagree, -⟩ := ha
  have hne := cells_programmed_of_mem_winFreeSet π seed coins hgood ⟨hwin, hpublic⟩ ht hin port
    hport
  obtain ⟨hardwired, hcell⟩ := Option.ne_none_iff_exists'.1 hne
  rw [hcell, hagree.eq_of_cell_eq_some hcell hlog]

end game

end leanSphincs.Quantum

end
