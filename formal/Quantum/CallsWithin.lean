module

public import Quantum.LazyAgreement

@[expose] public section

/-!
# Charged calls at invariant states

Slice S3 of `quantum-security/qrpm-design.md` (§3.4): the weights of a program depend only on
the states at which it makes its charged calls. The adaptive view lemma
(`sum_queryWeight_hiddenMass_adaptive_le`, `Quantum/AdaptiveView.lean`) asks, of every input in
a hidden set, that it name an undisclosed coordinate; for the hardwired game this holds at the
states the game reaches at its sponge and read calls (the hardwired cells are the public cells of
the transcript), not at every register state (inside a batch, a cell may be hardwired while
another cell naming the same value is not). This file supplies the generic transfer: a weight
may be replaced by one agreeing with it on an invariant set of states when the program's charged
calls are made at states supported on the invariant.

* **Calls within an invariant** (`CallsWithin R charged Inv S x T`): run on `R` from a state
  supported on `S`, the program `x` makes every charged call at a state supported on `Inv`, and
  stops at a leaf `y` on the register `u` at a state supported on `T u y`. The predicate is a
  Hoare triple on the support of the runtime's register: a local operation keeps the support, a
  call of a port moves it along the port's step (`hstep`), and a charged call needs the current
  support inside `Inv`. `CallsWithin.mono` weakens the precondition and strengthens the
  postcondition; `CallsWithin.bind` sequences triples.
* **The weights** (`queryWeight_eq_of_callsWithin`): two weights agreeing on states supported
  on `Inv` at the charged ports, and everywhere at the uncharged ports, give the same weight at
  every call of a program whose calls are within `Inv`.
* **The programmed runtime.** `querySupportedOn_programmedRuntime_step_inl`: a sponge or read
  port keeps the hardwired cells; `querySupportedOn_programmedRuntime_step_inr`: a program port
  sets its cell (`querySupportedOn_programmedRuntime_step_inr_singleton`: from the hardwired
  cells `W` to `W.setCell port.cell (some port.value)`). These are the `hstep` obligations of
  `CallsWithin` at the programmed runtime.

**Status.** Generic transfer; the invariant of the hardwired game's reached states and the
adaptive view at it are later parts, and no security theorem is proved here.
-/

open Matrix Finset
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Calls within an invariant -/

section generic

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {W : QReg → Type w}
  (R : QuantumRuntime spec) (charged : spec.Port → Prop) (Inv : Set R.D)

/-- **Calls within an invariant**: `CallsWithin R charged Inv S x T` says that, run on `R` from a
state supported on `S`, the program `x` makes every charged call at a state supported on `Inv`
and stops at every leaf `y` on the register `u` at a state supported on `T u y`. -/
inductive CallsWithin :
    Set R.D → {A : QReg} → QuantumComp L spec W A → (∀ u, W u → Set R.D) → Prop
  /-- A leaf: the support is inside the postcondition at the leaf. -/
  | pure {A : QReg} (S : Set R.D) (y : W A) (T : ∀ u, W u → Set R.D) (hT : S ⊆ T A y) :
    CallsWithin S (QuantumComp.pure y) T
  /-- A local operation keeps the support. -/
  | primBind {A : QReg} (S : Set R.D) (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L spec W (L.next o b)) (T : ∀ u, W u → Set R.D)
    (h : ∀ b, CallsWithin S (k b) T) : CallsWithin S (QuantumComp.primBind o k) T
  /-- A call: charged only inside the invariant, moving the support along the port's step. -/
  | queryBind {A : QReg} (S S' : Set R.D) (port : spec.Port) (E : QReg)
    (ℓ : A ≃ spec.In port × E)
    (k : spec.Result port → QuantumComp L spec W (QReg.of (spec.Out port × E)))
    (T : ∀ u, W u → Set R.D) (hS : charged port → S ⊆ Inv)
    (hstep : ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) S σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) S' ((R.step port).branch r σ))
    (h : ∀ r, CallsWithin S' (k r) T) : CallsWithin S (QuantumComp.queryBind port E ℓ k) T

variable {R charged Inv}

/-- A triple holds from a smaller precondition and to a larger postcondition. -/
theorem CallsWithin.mono {S S' : Set R.D} {T T' : ∀ u, W u → Set R.D} (hS : S' ⊆ S)
    (hT : ∀ u y, T u y ⊆ T' u y) {A : QReg} {x : QuantumComp L spec W A}
    (h : CallsWithin R charged Inv S x T) : CallsWithin R charged Inv S' x T' := by
  induction h generalizing S' with
  | pure S y T hT₀ => exact .pure S' y T' (hS.trans (hT₀.trans (hT _ y)))
  | primBind S o k T _ ih => exact .primBind S' o k T' fun b ↦ ih b hS hT
  | queryBind S S₁ port E ℓ k T hS₀ hstep _ ih =>
    exact .queryBind S' S₁ port E ℓ k T' (fun hc ↦ hS.trans (hS₀ hc))
      (fun r σ hσ ↦ hstep r σ (hσ.mono hS)) fun r ↦ ih r subset_rfl hT

/-- Sequencing: a triple followed, at every leaf, by a triple from the postcondition at it. -/
theorem CallsWithin.bind {Y : QReg → Type w} {S : Set R.D} {T : ∀ u, W u → Set R.D} {A : QReg}
    {x : QuantumComp L spec W A} (h : CallsWithin R charged Inv S x T)
    {g : ∀ u, W u → QuantumComp L spec Y u} {T' : ∀ u, Y u → Set R.D}
    (hg : ∀ u y, CallsWithin R charged Inv (T u y) (g u y) T') :
    CallsWithin R charged Inv S (x.bind g) T' := by
  induction h with
  | pure S y T hT =>
    rw [QuantumComp.pure_bind]
    exact (hg _ y).mono hT fun _ _ ↦ subset_rfl
  | primBind S o k T _ ih =>
    rw [QuantumComp.primBind_bind]
    exact .primBind S o _ T' fun b ↦ ih b hg
  | queryBind S S' port E ℓ k T hS hstep _ ih =>
    rw [QuantumComp.queryBind_bind]
    exact .queryBind S S' port E ℓ _ T' hS hstep fun r ↦ ih r hg

/-- **The weights of a program whose calls are within an invariant**: two weights agreeing at
the charged ports on states supported on `Inv`, and everywhere at the uncharged ports, give the
same weight at every call. -/
theorem queryWeight_eq_of_callsWithin (I : L.Interp)
    (w w' : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hw : ∀ port, charged port → ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ,
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv σ → w port σ = w' port σ)
    (hw' : ∀ port, ¬ charged port →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, w port σ = w' port σ)
    {S : Set R.D} {T : ∀ u, W u → Set R.D} {A : QReg} {x : QuantumComp L spec W A}
    (h : CallsWithin R charged Inv S x T) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) S ρ) (j : ℕ) :
    R.queryWeight I w x ρ j = R.queryWeight I w' x ρ j := by
  induction h generalizing j with
  | pure S y T hT => rfl
  | primBind S o k T _ ih =>
    rw [R.queryWeight_primBind, R.queryWeight_primBind]
    exact tsum_congr fun b ↦ ih b (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ _) j
  | queryBind S S' port E ℓ k T hS hstep _ ih =>
    cases j with
    | zero =>
      rw [R.queryWeight_queryBind_zero, R.queryWeight_queryBind_zero]
      by_cases hc : charged port
      · exact hw port hc _
          ((QuerySupportedOn.callInput (g := fun d : R.D ↦ d) hρ ℓ).mono (hS hc))
      · exact hw' port hc _
    | succ j =>
      rw [R.queryWeight_queryBind_succ, R.queryWeight_queryBind_succ]
      exact tsum_congr fun r ↦
        ih r (querySupportedOn_queryStep_of_step R S S' port hstep E ℓ r hρ) j

end generic

/-! ## The programmed runtime: the hardwired cells along a step -/

section hardwired

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **A sponge or read port keeps the hardwired cells**: a property of the hardwired cells
passes through a step of the port. -/
theorem querySupportedOn_programmedRuntime_step_inl (memory₀ : Memory)
    (port : SpongeKeyPort ⊕ ReadPort Rate Capacity Memory)
    (r : (hardwiredSpec Rate Capacity Memory).Result (.inl port))
    (S : Set (HardwiredCells Rate Capacity))
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In (.inl port) ×
      QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In (.inl port) ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In (.inl port) ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | s.2.1 ∈ S} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out (.inl port) ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | s.2.1 ∈ S}
      (((programmedRuntime Rate Capacity memory₀).step (.inl port)).branch r σ) := by
  rw [programmedRuntime_branch]
  refine hσ.conj fun p p' hK hp' ↦ ?_
  rcases port with port | port
  · have heq : p.2.2 = p'.2.2 := by
      cases port <;> exact hardwiredPort_apply_ne_zero_classical _ hK
    show p.2.2.1 ∈ S
    rw [congrArg Prod.fst heq]
    exact hp'
  · show p.2.2.1 ∈ S
    rw [readPortKraus_apply_ne_zero_eq port r hK]
    exact hp'

/-- **A program port sets its cell**: from hardwired cells in `S` to the update of some cells in
`S` by the port's value at its cell. -/
theorem querySupportedOn_programmedRuntime_step_inr (memory₀ : Memory)
    (port : ProgramPort Rate Capacity)
    (r : (hardwiredSpec Rate Capacity Memory).Result (.inr port))
    (S : Set (HardwiredCells Rate Capacity))
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In (.inr port) ×
      QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In (.inr port) ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In (.inr port) ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | s.2.1 ∈ S} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out (.inr port) ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory |
        ∃ W ∈ S, s.2.1 = W.setCell port.cell (some port.value)}
      (((programmedRuntime Rate Capacity memory₀).step (.inr port)).branch r σ) := by
  rw [programmedRuntime_branch]
  exact hσ.conj fun p p' hK hp' ↦ ⟨p'.2.2.1, hp', programPortKraus_apply_ne_zero_eq port r hK⟩

/-- A program port from the hardwired cells `W` sets its cell in `W`. -/
theorem querySupportedOn_programmedRuntime_step_inr_singleton (memory₀ : Memory)
    (port : ProgramPort Rate Capacity)
    (r : (hardwiredSpec Rate Capacity Memory).Result (.inr port))
    (W : HardwiredCells Rate Capacity)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In (.inr port) ×
      QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In (.inr port) ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In (.inr port) ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | s.2.1 = W} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out (.inr port) ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory |
        s.2.1 = W.setCell port.cell (some port.value)}
      (((programmedRuntime Rate Capacity memory₀).step (.inr port)).branch r σ) := by
  have h := querySupportedOn_programmedRuntime_step_inr memory₀ port r {W}
    (hσ.mono fun s hs ↦ Set.mem_singleton_iff.2 hs)
  refine h.mono fun s hs ↦ ?_
  obtain ⟨W', hW', hs⟩ := hs
  show s.2.1 = _
  rw [hs, Set.mem_singleton_iff.1 hW']

end hardwired

end leanSphincs.Quantum
