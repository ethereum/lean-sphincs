module

public import Quantum.GameSupport

@[expose] public section

/-!
# Charged calls at port-dependent invariant states

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3). `Quantum/CallsWithin.lean` transfers a
weight to one agreeing with it on a single invariant set of states when a program makes its
charged calls at states supported on the invariant. The head calls of the ideal game need an
invariant that depends on the port: at the head call of a pool input, the input's capacity coins
are undisclosed or its path is already programmed, which is a property of the state and the
input the port names. This file gives the same transfer with one invariant per port.

* **Calls within port invariants** (`CallsWithinAt R charged Inv S x T`): as `CallsWithin`, with
  a charged call of `port` at a state supported on `Inv port`; `CallsWithinAt.mono`,
  `CallsWithinAt.bind`, the fixed-register helpers (`callsWithinAt_pure₂`, `callsWithinAt_bind₂`,
  `callsWithinAt_query₂`, `callsWithinAt_act`) and `callsWithinAt_of_callsOnly`.
* **The weights** (`queryWeight_eq_of_callsWithinAt`): two weights agreeing at each charged port
  on states supported on its invariant, and everywhere at the uncharged ports, give the same
  weight at every call.

**Status.** Generic transfer; no security theorem is proved here.
-/

open Matrix Finset
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

section generic

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {W : QReg → Type w}
  (R : QuantumRuntime spec) (charged : spec.Port → Prop) (Inv : spec.Port → Set R.D)

/-- **Calls within port invariants**: run on `R` from a state supported on `S`, the program `x`
makes every charged call of a port at a state supported on that port's invariant, and stops at a
leaf `y` on the register `u` at a state supported on `T u y`. -/
inductive CallsWithinAt :
    Set R.D → {A : QReg} → QuantumComp L spec W A → (∀ u, W u → Set R.D) → Prop
  /-- A leaf: the support is inside the postcondition at the leaf. -/
  | pure {A : QReg} (S : Set R.D) (y : W A) (T : ∀ u, W u → Set R.D) (hT : S ⊆ T A y) :
    CallsWithinAt S (QuantumComp.pure y) T
  /-- A local operation keeps the support. -/
  | primBind {A : QReg} (S : Set R.D) (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L spec W (L.next o b)) (T : ∀ u, W u → Set R.D)
    (h : ∀ b, CallsWithinAt S (k b) T) : CallsWithinAt S (QuantumComp.primBind o k) T
  /-- A call: charged only inside the port's invariant, moving the support along the step. -/
  | queryBind {A : QReg} (S S' : Set R.D) (port : spec.Port) (E : QReg)
    (ℓ : A ≃ spec.In port × E)
    (k : spec.Result port → QuantumComp L spec W (QReg.of (spec.Out port × E)))
    (T : ∀ u, W u → Set R.D) (hS : charged port → S ⊆ Inv port)
    (hstep : ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) S σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) S' ((R.step port).branch r σ))
    (h : ∀ r, CallsWithinAt S' (k r) T) : CallsWithinAt S (QuantumComp.queryBind port E ℓ k) T

variable {R charged Inv}

/-- A triple holds from a smaller precondition and to a larger postcondition. -/
theorem CallsWithinAt.mono {S S' : Set R.D} {T T' : ∀ u, W u → Set R.D} (hS : S' ⊆ S)
    (hT : ∀ u y, T u y ⊆ T' u y) {A : QReg} {x : QuantumComp L spec W A}
    (h : CallsWithinAt R charged Inv S x T) : CallsWithinAt R charged Inv S' x T' := by
  induction h generalizing S' with
  | pure S y T hT₀ => exact .pure S' y T' (hS.trans (hT₀.trans (hT _ y)))
  | primBind S o k T _ ih => exact .primBind S' o k T' fun b ↦ ih b hS hT
  | queryBind S S₁ port E ℓ k T hS₀ hstep _ ih =>
    exact .queryBind S' S₁ port E ℓ k T' (fun hc ↦ hS.trans (hS₀ hc))
      (fun r σ hσ ↦ hstep r σ (hσ.mono hS)) fun r ↦ ih r subset_rfl hT

/-- Sequencing: a triple followed, at every leaf, by a triple from the postcondition at it. -/
theorem CallsWithinAt.bind {Y : QReg → Type w} {S : Set R.D} {T : ∀ u, W u → Set R.D}
    {A : QReg} {x : QuantumComp L spec W A} (h : CallsWithinAt R charged Inv S x T)
    {g : ∀ u, W u → QuantumComp L spec Y u} {T' : ∀ u, Y u → Set R.D}
    (hg : ∀ u y, CallsWithinAt R charged Inv (T u y) (g u y) T') :
    CallsWithinAt R charged Inv S (x.bind g) T' := by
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

/-- **The weights of a program whose calls are within port invariants**: two weights agreeing at
each charged port on states supported on its invariant, and everywhere at the uncharged ports,
give the same weight at every call. -/
theorem queryWeight_eq_of_callsWithinAt (I : L.Interp)
    (w w' : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hw : ∀ port, charged port → ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ,
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) (Inv port) σ → w port σ = w' port σ)
    (hw' : ∀ port, ¬ charged port →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, w port σ = w' port σ)
    {S : Set R.D} {T : ∀ u, W u → Set R.D} {A : QReg} {x : QuantumComp L spec W A}
    (h : CallsWithinAt R charged Inv S x T) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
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

/-- The total weights of a program whose calls are within port invariants agree likewise. -/
theorem totalWeight_eq_of_callsWithinAt (I : L.Interp)
    (w w' : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hw : ∀ port, charged port → ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ,
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) (Inv port) σ → w port σ = w' port σ)
    (hw' : ∀ port, ¬ charged port →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, w port σ = w' port σ)
    {S : Set R.D} {T : ∀ u, W u → Set R.D} {A : QReg} {x : QuantumComp L spec W A}
    (h : CallsWithinAt R charged Inv S x T) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) S ρ) :
    R.totalWeight I w x ρ = R.totalWeight I w' x ρ :=
  tsum_congr fun j ↦ queryWeight_eq_of_callsWithinAt I w w' hw hw' h hρ j

end generic

/-! ## Fixed-register programs -/

section qcomp

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {R : QuantumRuntime spec}
  {charged : spec.Port → Prop} {Inv : spec.Port → Set R.D}

/-- A fixed-register program that stops: the support is inside the postcondition at the leaf. -/
theorem callsWithinAt_pure₂ {A : QReg} {α : Type w} (S : Set R.D) (a : α)
    (T : ∀ u, QuantumComp₂.Leaf A α u → Set R.D) (hT : S ⊆ T A ⟨rfl, a⟩) :
    CallsWithinAt R charged Inv S (QuantumComp₂.pure a : QuantumComp₂ L spec A A α) T :=
  .pure S _ T hT

/-- Sequencing fixed-register programs. -/
theorem callsWithinAt_bind₂ {A B C : QReg} {α β : Type w} {S : Set R.D}
    {T : ∀ u, QuantumComp₂.Leaf B α u → Set R.D} {T' : ∀ u, QuantumComp₂.Leaf C β u → Set R.D}
    {x : QuantumComp₂ L spec A B α} {g : α → QuantumComp₂ L spec B C β}
    (h : CallsWithinAt R charged Inv S x T)
    (hg : ∀ a, CallsWithinAt R charged Inv (T B ⟨rfl, a⟩) (g a) T') :
    CallsWithinAt R charged Inv S (x.bind g) T' :=
  h.bind fun _ l ↦ by
    obtain ⟨rfl, a⟩ := l
    exact hg a

/-- A single call that returns its result: charged only inside the port's invariant. -/
theorem callsWithinAt_query₂ {A : QReg} (S S' : Set R.D) (port : spec.Port) (E : QReg)
    (ℓ : A ≃ spec.In port × E) (hS : charged port → S ⊆ Inv port)
    (hstep : ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) S σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) S' ((R.step port).branch r σ)) :
    CallsWithinAt R charged Inv S (QuantumComp₂.query (L := L) port E ℓ) (fun _ _ ↦ S') :=
  .queryBind S S' port E ℓ _ _ hS hstep fun _ ↦ .pure S' _ _ subset_rfl

/-- A local subinstrument keeps the support. -/
theorem callsWithinAt_act {A B : QReg} {α : Type} (S : Set R.D) (p : SubInstrument A B α) :
    CallsWithinAt R charged Inv S (QComp.act (spec := spec) p) (fun _ _ ↦ S) :=
  .primBind S _ _ _ fun _ ↦ .pure S _ _ subset_rfl

/-- **A program calling only uncharged ports that keep `S` stays in `S`.** -/
theorem callsWithinAt_of_callsOnly {W : QReg → Type w} (Allowed : spec.Port → Prop)
    [DecidablePred Allowed] (S : Set R.D) (hallowed : ∀ port, Allowed port → ¬ charged port)
    (hkeep : ∀ port, Allowed port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) S σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) S ((R.step port).branch r σ))
    {A : QReg} {x : QuantumComp L spec W A} (hx : CallsOnly Allowed x) :
    CallsWithinAt R charged Inv S x (fun _ _ ↦ S) := by
  induction x using QuantumComp.inductionOn with
  | pure A y => exact .pure S y _ subset_rfl
  | primBind A o k ih =>
    exact .primBind S o k _ fun b ↦ ih b ((callsOnly_primBind_iff Allowed o k).1 hx b)
  | queryBind A port E ℓ k ih =>
    obtain ⟨hport, hk⟩ := (callsOnly_queryBind_iff Allowed port E ℓ k).1 hx
    exact .queryBind S S port E ℓ k _ (fun hc ↦ absurd hc (hallowed port hport)) (hkeep port hport)
      fun r ↦ ih r (hk r)

end qcomp

end leanSphincs.Quantum

end
