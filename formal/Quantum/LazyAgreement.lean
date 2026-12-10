module

public import Quantum.AdaptiveView
public import Quantum.TableSupport

@[expose] public section

/-!
# Runs that agree until a disclosure leaves the label

Slice S3 of `quantum-security/qrpm-design.md` (§3.4): the lazy-sampling property
(`LazilySampledOn`, `Quantum/AdaptiveView.lean`) from the shape of the programs. Two runs of the
hardwired game at tables whose hidden values agree on the disclosed coordinates `disclosed` make
the same local operations and the same calls until a program call hardwires a cell naming a
coordinate outside `disclosed`; from that call on, the register's label has left `disclosed` and
never returns, so the calls after it carry no mass at the states labelled `disclosed`.

* **Programs agreeing until a leaving call** (`AgreeUntil leaving x x'`): the two programs
  stop with the same leaf, or make the same local operation with continuations agreeing at every
  outcome, or the same call with continuations agreeing at every result, or two calls (possibly
  of different ports) of the `leaving` ports, with no condition after them.
* **Programs calling only allowed ports** (`CallsOnly Allowed x`): every call of `x`, along
  every path, is of a port in `Allowed`; this is PolyFun's charge bound with budget zero and a
  charge of one on the other ports (`callsOnly_primBind_iff`, `callsOnly_queryBind_iff`).
* **Sets kept by the runtime** (`querySupportedOn_queryStep_of_step`): support on a set of
  register states that a step of a port sends into another set passes through every call of
  the port; `queryWeight_eq_zero_of_supportedOn`: from a state supported on a set that every
  allowed port keeps, a weight vanishing on inputs supported on it vanishes at every call of
  every program calling only allowed ports.
* **The weights of agreeing programs** (`queryWeight_eq_of_agreeUntil`): for invariants `Inv`,
  `Inv'` of the two programs' allowed ports, closed sets `Gone`, `Gone'` inside them that the
  allowed ports keep and into which the leaving calls land from the invariants, leaving ports
  that are not charged, and a weight vanishing on inputs supported on `Gone` or `Gone'` and on
  the uncharged ports, programs agreeing until a leaving call have the same weight at every call
  from a state supported on both invariants.
* **The lazy-sampling property** (`lazilySampledOn_of_agreeUntil`): for a label whose
  excursions out of `disclosed` the allowed ports keep inside the invariants and into which the
  leaving ports land, a family of programs agreeing until a leaving call at hidden values
  agreeing on `disclosed` is lazily sampled.
* **The hardwired runtime.** `ProgramPort.cell`, `ProgramPort.value`: the cell and value a
  program port hardwires; `ProgramsTable table port`: a sponge or read port, or a program port
  hardwiring a cell of `table` to its table value. `programmedKraus_apply_ne_zero_underTable`:
  along a nonzero entry of such a port, hardwired cells under `table` (`UnderTable`,
  `Quantum/TableSupport.lean`) stay under `table` and grow, a program port setting its cell
  (`programPortKraus_apply_ne_zero_eq`); the hardwired cells of the programmed runtime do not
  grow along a program port overwriting a cell, which is why the invariant fixes the table.
  `LeavesLabel disclosedOf disclosed port`: a program port whose cell, once hardwired, puts the
  label outside `disclosed` whatever the other cells; `lazilySampledOn_programmedRuntime`: the
  lazy-sampling property of the programmed runtime, for a label monotone in the hardwired cells
  and programs hardwiring only the cells of a table of their hidden values, from
  `AgreeUntil (LeavesLabel disclosedOf disclosed)` at agreeing hidden values.

**Status.** Generic transfer of the lazy-sampling property from the shape of the programs; the
agreement of the hardwired game's runs at agreeing hidden values is a later part, and no
security theorem is proved here.
-/

open Matrix Finset
open scoped Kronecker ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Programs agreeing until a leaving call -/

section agree

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {W : QReg → Type w}

/-- **Two programs agree until a leaving call**: they stop with the same leaf, make the same
local operation with continuations agreeing at every outcome, make the same call with
continuations agreeing at every result, or make calls of leaving ports, with no condition after
them. -/
inductive AgreeUntil (leaving : spec.Port → Prop) :
    {A : QReg} → QuantumComp L spec W A → QuantumComp L spec W A → Prop
  /-- Both programs stop with the same leaf. -/
  | pure {A : QReg} (y : W A) : AgreeUntil leaving (QuantumComp.pure y) (QuantumComp.pure y)
  /-- The same local operation, continuations agreeing at every outcome. -/
  | primBind {A : QReg} (o : L.Op A)
    (k k' : (b : L.Outcome o) → QuantumComp L spec W (L.next o b))
    (h : ∀ b, AgreeUntil leaving (k b) (k' b)) :
    AgreeUntil leaving (QuantumComp.primBind o k) (QuantumComp.primBind o k')
  /-- The same call, continuations agreeing at every result. -/
  | queryBind {A : QReg} (port : spec.Port) (E : QReg) (ℓ : A ≃ spec.In port × E)
    (k k' : spec.Result port → QuantumComp L spec W (QReg.of (spec.Out port × E)))
    (h : ∀ r, AgreeUntil leaving (k r) (k' r)) :
    AgreeUntil leaving (QuantumComp.queryBind port E ℓ k) (QuantumComp.queryBind port E ℓ k')
  /-- Two leaving calls, with no condition after them. -/
  | leave {A : QReg} (port port' : spec.Port) (E E' : QReg) (ℓ : A ≃ spec.In port × E)
    (ℓ' : A ≃ spec.In port' × E')
    (k : spec.Result port → QuantumComp L spec W (QReg.of (spec.Out port × E)))
    (k' : spec.Result port' → QuantumComp L spec W (QReg.of (spec.Out port' × E')))
    (hport : leaving port) (hport' : leaving port') :
    AgreeUntil leaving (QuantumComp.queryBind port E ℓ k) (QuantumComp.queryBind port' E' ℓ' k')

/-- Agreement is reflexive. -/
theorem agreeUntil_refl (leaving : spec.Port → Prop) {A : QReg} (x : QuantumComp L spec W A) :
    AgreeUntil leaving x x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y => exact .pure y
  | primBind _ o k ih => exact .primBind o k k ih
  | queryBind _ port E ℓ k ih => exact .queryBind port E ℓ k k ih

/-- Agreement is symmetric. -/
theorem AgreeUntil.symm {leaving : spec.Port → Prop} {A : QReg}
    {x x' : QuantumComp L spec W A} (h : AgreeUntil leaving x x') : AgreeUntil leaving x' x := by
  induction h with
  | pure y => exact .pure y
  | primBind o k k' _ ih => exact .primBind o k' k ih
  | queryBind port E ℓ k k' _ ih => exact .queryBind port E ℓ k' k ih
  | leave port port' E E' ℓ ℓ' k k' hport hport' =>
    exact .leave port' port E' E ℓ' ℓ k' k hport' hport

/-- Agreement passes to larger sets of leaving ports. -/
theorem AgreeUntil.mono {leaving leaving' : spec.Port → Prop}
    (hle : ∀ port, leaving port → leaving' port) {A : QReg} {x x' : QuantumComp L spec W A}
    (h : AgreeUntil leaving x x') : AgreeUntil leaving' x x' := by
  induction h with
  | pure y => exact .pure y
  | primBind o k k' _ ih => exact .primBind o k k' ih
  | queryBind port E ℓ k k' _ ih => exact .queryBind port E ℓ k k' ih
  | leave port port' E E' ℓ ℓ' k k' hport hport' =>
    exact .leave port port' E E' ℓ ℓ' k k' (hle port hport) (hle port' hport')

/-- Agreeing programs followed by continuations agreeing at every leaf agree. -/
theorem AgreeUntil.bind {leaving : spec.Port → Prop} {Y : QReg → Type w} {A : QReg}
    {x x' : QuantumComp L spec W A} (h : AgreeUntil leaving x x')
    {g g' : ∀ u, W u → QuantumComp L spec Y u} (hg : ∀ u y, AgreeUntil leaving (g u y) (g' u y)) :
    AgreeUntil leaving (x.bind g) (x'.bind g') := by
  induction h with
  | pure y =>
    rw [QuantumComp.pure_bind, QuantumComp.pure_bind]
    exact hg _ y
  | primBind o k k' _ ih =>
    rw [QuantumComp.primBind_bind, QuantumComp.primBind_bind]
    exact .primBind o _ _ ih
  | queryBind port E ℓ k k' _ ih =>
    rw [QuantumComp.queryBind_bind, QuantumComp.queryBind_bind]
    exact .queryBind port E ℓ _ _ ih
  | leave port port' E E' ℓ ℓ' k k' hport hport' =>
    rw [QuantumComp.queryBind_bind, QuantumComp.queryBind_bind]
    exact .leave port port' E E' ℓ ℓ' _ _ hport hport'

end agree

/-! ## Programs calling only allowed ports -/

section callsOnly

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {W : QReg → Type w}

/-- The charge of a command: one for a call of a port outside `Allowed`, nothing otherwise. -/
def forbiddenCharge (Allowed : spec.Port → Prop) [DecidablePred Allowed] :
    {A : QReg} → QuantumComp.Cmd L spec A → ℕ
  | _, .prim _ => 0
  | _, .query port _ _ => if Allowed port then 0 else 1

/-- **A program calling only allowed ports**: every call of `x`, along every path, is of a port
in `Allowed`, as the charge bound with budget zero of the charge `forbiddenCharge Allowed`. -/
def CallsOnly (Allowed : spec.Port → Prop) [DecidablePred Allowed] {A : QReg}
    (x : QuantumComp L spec W A) : Prop :=
  IPFunctor.IFreeM.IsChargeBound x (fun _ c ↦ forbiddenCharge Allowed c) 0

variable (Allowed : spec.Port → Prop) [DecidablePred Allowed]

/-- A program that stops calls only allowed ports. -/
theorem callsOnly_pure {A : QReg} (y : W A) :
    CallsOnly Allowed (QuantumComp.pure y : QuantumComp L spec W A) :=
  IPFunctor.IFreeM.isChargeBound_pure y 0

/-- A local operation followed by continuations calls only allowed ports when the continuations
do. -/
theorem callsOnly_primBind_iff {A : QReg} (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L spec W (L.next o b)) :
    CallsOnly Allowed (QuantumComp.primBind o k) ↔ ∀ b, CallsOnly Allowed (k b) := by
  refine (IPFunctor.IFreeM.isChargeBound_liftBind_iff (P := QuantumComp.toIPFunctor L spec)
    (c := fun _ c ↦ forbiddenCharge Allowed c) (.prim o) (QuantumComp.onDown k) 0).trans ?_
  simp only [forbiddenCharge, Nat.zero_le, Nat.sub_zero, true_and]
  exact ULift.forall

/-- A call followed by continuations calls only allowed ports when its port is allowed and the
continuations call only allowed ports. -/
theorem callsOnly_queryBind_iff {A : QReg} (port : spec.Port) (E : QReg)
    (ℓ : A ≃ spec.In port × E)
    (k : spec.Result port → QuantumComp L spec W (QReg.of (spec.Out port × E))) :
    CallsOnly Allowed (QuantumComp.queryBind port E ℓ k) ↔
      Allowed port ∧ ∀ r, CallsOnly Allowed (k r) := by
  refine (IPFunctor.IFreeM.isChargeBound_liftBind_iff (P := QuantumComp.toIPFunctor L spec)
    (c := fun _ c ↦ forbiddenCharge Allowed c) (.query port E ℓ) (QuantumComp.onDown k) 0).trans ?_
  by_cases hport : Allowed port
  · simp only [forbiddenCharge, hport, ite_true, le_refl, Nat.sub_zero, true_and]
    exact ULift.forall
  · simp only [forbiddenCharge, hport, ite_false, Nat.one_le_iff_ne_zero, false_and, iff_false]
    exact fun h ↦ h.1 rfl

end callsOnly

/-! ## Sets kept by the runtime -/

section closed

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (R : QuantumRuntime spec)
  (I : L.Interp) {W : QReg → Type w}

/-- **A step passes through a call**: if every step of the port sends states supported on `From`
to states supported on `To`, so does every call of it, with any remainder `E` carried along. -/
theorem querySupportedOn_queryStep_of_step (From To : Set R.D) (port : spec.Port)
    (hport : ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) From σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) To ((R.step port).branch r σ))
    {A : QReg} (E : QReg) (ℓ : A ≃ spec.In port × E) (r : spec.Result port)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (h : QuerySupportedOn (fun m : A × R.D ↦ m.2) From ρ) :
    QuerySupportedOn (fun m : (spec.Out port × E) × R.D ↦ m.2) To
      ((R.queryStep port E ℓ).branch r ρ) := by
  rw [QuantumRuntime.queryStep_branch_apply, DSubInstrument.branch_frame_apply]
  have h₁ := (h.branch_relabel (QuantumRuntime.queryEquivIn ℓ R.D)).imp
    (q' := fun m : (spec.In port × R.D) × E ↦ m.1.2) (S' := From) fun m hm ↦ by
      obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivIn ℓ R.D).surjective m
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm
  have h₂ := QuerySupportedOn.amplify_fst (q := fun m : spec.In port × R.D ↦ m.2)
    (q' := fun m : spec.Out port × R.D ↦ m.2) (fun σ hσ ↦ hport r σ hσ) h₁
  refine (h₂.branch_relabel (QuantumRuntime.queryEquivOut _ R.D E)).imp fun m hm ↦ ?_
  obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivOut _ R.D E).surjective m
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm

variable (Allowed : spec.Port → Prop) [DecidablePred Allowed]

/-- **No mass from a kept set.** From a state supported on a set `Gone` that every allowed port
keeps, a weight vanishing on the inputs supported on `Gone` vanishes at every call of every
program calling only allowed ports. -/
theorem queryWeight_eq_zero_of_supportedOn (Gone : Set R.D)
    (hR : ∀ port, Allowed port → ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone ((R.step port).branch r σ))
    (w : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hw : ∀ port (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone σ → w port σ = 0)
    {A : QReg} (x : QuantumComp L spec W A) (hx : CallsOnly Allowed x)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) Gone ρ) (j : ℕ) :
    R.queryWeight I w x ρ j = 0 := by
  induction x using QuantumComp.inductionOn generalizing j with
  | pure _ _ => exact R.queryWeight_pure I _ _ _
  | primBind _ o k ih =>
    rw [callsOnly_primBind_iff] at hx
    rw [R.queryWeight_primBind]
    exact tsum_eq_zero_iff.mpr fun b ↦
      ih b (hx b) (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ _) j
  | queryBind _ port E ℓ k ih =>
    rw [callsOnly_queryBind_iff] at hx
    cases j with
    | zero =>
      rw [R.queryWeight_queryBind_zero]
      exact hw port _ (QuerySupportedOn.callInput (g := fun d : R.D ↦ d) hρ ℓ)
    | succ j =>
      rw [R.queryWeight_queryBind_succ]
      exact tsum_eq_zero_iff.mpr fun r ↦ ih r (hx.2 r)
        (querySupportedOn_queryStep_of_step R Gone Gone port (hR port hx.1) E ℓ r hρ) j

/-- **The weights of programs agreeing until a leaving call.** With invariants `Inv`, `Inv'`
kept by the allowed ports of the two programs, sets `Gone`, `Gone'` kept by them into which the
leaving calls land from the invariants, leaving ports that are not charged, and a weight
vanishing on inputs supported on `Gone` or on `Gone'` and on the uncharged ports, two programs
agreeing until a leaving call have the same weight at every call from a state supported on both
invariants. -/
theorem queryWeight_eq_of_agreeUntil (Inv Inv' Gone Gone' : Set R.D)
    (Allowed' : spec.Port → Prop) [DecidablePred Allowed']
    (hInv : ∀ port, Allowed port → ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Inv ((R.step port).branch r σ))
    (hInv' : ∀ port, Allowed' port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv' σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Inv' ((R.step port).branch r σ))
    (hGone : ∀ port, Allowed port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone ((R.step port).branch r σ))
    (hGone' : ∀ port, Allowed' port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone' σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone' ((R.step port).branch r σ))
    (leaving charged : spec.Port → Prop) (hleave : ∀ port, leaving port → ¬ charged port)
    (hlands : ∀ port, leaving port → Allowed port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone ((R.step port).branch r σ))
    (hlands' : ∀ port, leaving port → Allowed' port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv' σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone' ((R.step port).branch r σ))
    (w : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hw : ∀ port (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone σ → w port σ = 0)
    (hw' : ∀ port (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone' σ → w port σ = 0)
    (hcharged : ∀ port, ¬ charged port →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, w port σ = 0)
    {A : QReg} {x x' : QuantumComp L spec W A} (h : AgreeUntil leaving x x')
    (hx : CallsOnly Allowed x) (hx' : CallsOnly Allowed' x')
    {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv ρ)
    (hρ' : QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv' ρ) (j : ℕ) :
    R.queryWeight I w x ρ j = R.queryWeight I w x' ρ j := by
  induction h generalizing j with
  | pure y => rfl
  | primBind o k k' _ ih =>
    rw [callsOnly_primBind_iff] at hx hx'
    rw [R.queryWeight_primBind, R.queryWeight_primBind]
    exact tsum_congr fun b ↦ ih b (hx b) (hx' b)
      (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ _)
      (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ' _) j
  | queryBind port E ℓ k k' _ ih =>
    rw [callsOnly_queryBind_iff] at hx hx'
    cases j with
    | zero => rfl
    | succ j =>
      rw [R.queryWeight_queryBind_succ, R.queryWeight_queryBind_succ]
      exact tsum_congr fun r ↦ ih r (hx.2 r) (hx'.2 r)
        (querySupportedOn_queryStep_of_step R Inv Inv port (hInv port hx.1) E ℓ r hρ)
        (querySupportedOn_queryStep_of_step R Inv' Inv' port (hInv' port hx'.1) E ℓ r hρ') j
  | leave port port' E E' ℓ ℓ' k k' hport hport' =>
    rw [callsOnly_queryBind_iff] at hx hx'
    cases j with
    | zero =>
      rw [R.queryWeight_queryBind_zero, R.queryWeight_queryBind_zero,
        hcharged port (hleave port hport), hcharged port' (hleave port' hport')]
    | succ j =>
      rw [R.queryWeight_queryBind_succ, R.queryWeight_queryBind_succ,
        tsum_eq_zero_iff.mpr fun r ↦ queryWeight_eq_zero_of_supportedOn R I Allowed Gone hGone
          w hw (k r) (hx.2 r) (querySupportedOn_queryStep_of_step R Inv Gone port
            (hlands port hport hx.1) E ℓ r hρ) j,
        tsum_eq_zero_iff.mpr fun r ↦ queryWeight_eq_zero_of_supportedOn R I Allowed' Gone' hGone'
          w hw' (k' r) (hx'.2 r) (querySupportedOn_queryStep_of_step R Inv' Gone' port'
            (hlands' port' hport' hx'.1) E' ℓ' r hρ') j]

end closed

/-! ## The lazy-sampling property from agreement -/

section lazy

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (R : QuantumRuntime spec)
  (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- The diagonal mass on a set of inputs vanishes on states supported away from it. -/
theorem diagonalMass_eq_zero_of_supportedOn {M Z : Type} [Fintype M] [DecidableEq M]
    {q : M → Z} {S : Set Z} {C : Set M} (hC : ∀ a ∈ C, q a ∉ S) {σ : Matrix M M ℂ}
    (hσ : QuerySupportedOn q S σ) : diagonalMass C σ = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : a ∈ C
  · rw [Set.indicator_of_mem ha]
    have h0 : σ a a = 0 := by
      by_contra h0
      exact hC a ha (hσ a a h0).1
    rw [h0, Complex.zero_re, ENNReal.ofReal_zero]
  · exact Set.indicator_of_notMem ha _

/-- The diagonal mass on the empty set vanishes. -/
theorem diagonalMass_empty {M : Type} [Fintype M] [DecidableEq M] (σ : Matrix M M ℂ) :
    diagonalMass (∅ : Set M) σ = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ Set.indicator_of_notMem (Set.notMem_empty _) _

variable {Slot : Type} [Fintype Slot] [DecidableEq Slot] {Value : Slot → Type}
  [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]

/-- **The lazy-sampling property from agreement.** For a label `disclosedOf` of the register
states, invariants `Inv values` kept by the allowed ports of the programs, which also keep the
excursions `Inv values ∩ {label ⊄ disclosed}`, leaving ports into which the leaving calls land
from the invariants, which are not charged, programs calling only their allowed ports, and an
initial state supported on every invariant, a family of programs agreeing until a leaving call
at hidden values agreeing on `disclosed` is lazily sampled. -/
theorem lazilySampledOn_of_agreeUntil (disclosedOf : R.D → Finset Slot)
    (charged : spec.Port → Prop) (leaving : Finset Slot → spec.Port → Prop)
    (Inv : ((slot : Slot) → Value slot) → Set R.D)
    (Allowed : ((slot : Slot) → Value slot) → spec.Port → Prop)
    [∀ values, DecidablePred (Allowed values)]
    (hInv : ∀ values port, Allowed values port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) (Inv values) σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) (Inv values)
            ((R.step port).branch r σ))
    (hGone : ∀ (disclosed : Finset Slot) values port, Allowed values port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2)
          (Inv values ∩ {s | ¬ disclosedOf s ⊆ disclosed}) σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2)
            (Inv values ∩ {s | ¬ disclosedOf s ⊆ disclosed}) ((R.step port).branch r σ))
    (hleave : ∀ disclosed port, leaving disclosed port → ¬ charged port)
    (hlands : ∀ (disclosed : Finset Slot) values port, leaving disclosed port →
      Allowed values port → ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) (Inv values) σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2)
            (Inv values ∩ {s | ¬ disclosedOf s ⊆ disclosed}) ((R.step port).branch r σ))
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (hx : ∀ values, CallsOnly (Allowed values) (x values))
    (ρ₀ : Matrix (A × R.D) (A × R.D) ℂ)
    (hρ₀ : ∀ values, QuerySupportedOn (fun m : A × R.D ↦ m.2) (Inv values) ρ₀)
    (hagree : ∀ (disclosed : Finset Slot) (values values' : (slot : Slot) → Value slot),
      AgreeOn disclosed values values' → AgreeUntil (leaving disclosed) (x values) (x values'))
    (j : ℕ) : LazilySampledOn R I charged disclosedOf x (fun _ ↦ ρ₀) j := by
  intro disclosed values values' hvalues C hC hcharged
  refine queryWeight_eq_of_agreeUntil R I (Allowed values) (Inv values) (Inv values')
    (Inv values ∩ {s | ¬ disclosedOf s ⊆ disclosed})
    (Inv values' ∩ {s | ¬ disclosedOf s ⊆ disclosed}) (Allowed values') (hInv values)
    (hInv values') (hGone disclosed values) (hGone disclosed values') (leaving disclosed) charged
    (hleave disclosed) (hlands disclosed values) (hlands disclosed values')
    (fun port ↦ diagonalMass (C port)) (fun port σ hσ ↦ ?_) (fun port σ hσ ↦ ?_)
    (fun port hport σ ↦ ?_) (hagree disclosed values values' hvalues) (hx values) (hx values')
    (hρ₀ values) (hρ₀ values') j
  · refine diagonalMass_eq_zero_of_supportedOn ?_ hσ
    intro p hp hgone
    exact hgone.2 (by rw [hC port p hp])
  · refine diagonalMass_eq_zero_of_supportedOn ?_ hσ
    intro p hp hgone
    exact hgone.2 (by rw [hC port p hp])
  · rw [hcharged port hport, diagonalMass_empty]

end lazy

/-! ## The hardwired runtime: the hardwired cells grow under a table -/

section hardwired

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The cell a program port hardwires. -/
def ProgramPort.cell : ProgramPort Rate Capacity → SpongeCell Rate Capacity
  | .programCapacityKeyIn block _ => .capacityKeyIn block
  | .programCapacityKeyOut rateMid _ => .capacityKeyOut rateMid
  | .programRateKey capacity _ => .rateKey capacity

/-- The value a program port hardwires. -/
def ProgramPort.value : (port : ProgramPort Rate Capacity) → port.cell.Value
  | .programCapacityKeyIn _ value => value
  | .programCapacityKeyOut _ value => value
  | .programRateKey _ value => value

/-- **The ports programming a table**: the sponge and read ports, and the program ports
hardwiring a cell of `table` to its table value. -/
def ProgramsTable (table : HardwiredCells Rate Capacity) :
    (hardwiredSpec Rate Capacity Memory).Port → Prop
  | .inl _ => True
  | .inr port => table.cell port.cell = some port.value

instance (table : HardwiredCells Rate Capacity) :
    DecidablePred (ProgramsTable (Memory := Memory) table) := fun port ↦
  match port with
  | .inl _ => isTrue trivial
  | .inr port => inferInstanceAs (Decidable (table.cell port.cell = some port.value))

/-- The sponge and read ports program every table. -/
theorem programsTable_inl (table : HardwiredCells Rate Capacity)
    (port : SpongeKeyPort ⊕ ReadPort Rate Capacity Memory) :
    ProgramsTable table (.inl port : (hardwiredSpec Rate Capacity Memory).Port) :=
  trivial

/-- The hardwired cells are under themselves. -/
theorem underTable_refl (W : HardwiredCells Rate Capacity) : UnderTable W W :=
  fun _ ↦ Option.or_self

/-- Hardwired cells under `table` are under their update by a table value. -/
theorem underTable_setCell_of_underTable {table W : HardwiredCells Rate Capacity}
    (hW : UnderTable table W) (cell : SpongeCell Rate Capacity) (value : cell.Value)
    (hvalue : table.cell cell = some value) : UnderTable (W.setCell cell (some value)) W := by
  intro cell'
  by_cases hc : cell' = cell
  · subst hc
    rw [SpongeDatabaseRegister.cell_setCell_self]
    have h := hW cell'
    rwa [hvalue] at h
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne W hc, Option.or_self]

/-- A nonzero entry of a program port hardwires its cell to its value. -/
theorem programPortKraus_apply_ne_zero_eq (port : ProgramPort Rate Capacity) (r : port.Result)
    {p p' : Unit × HardwiredRegister Rate Capacity Memory}
    (h : programPortKraus port r p p' ≠ 0) :
    p.2.2.1 = p'.2.2.1.setCell port.cell (some port.value) := by
  cases port with
  | programCapacityKeyIn block value =>
    simp only [programPortKraus, programKrausCapacityKeyIn, kroneckerMap_apply, classicalKraus,
      of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · exact congrArg Prod.fst hacc.2
    · exact absurd rfl h'
  | programCapacityKeyOut rateMid value =>
    simp only [programPortKraus, programKrausCapacityKeyOut, kroneckerMap_apply, classicalKraus,
      of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · exact congrArg Prod.fst hacc.2
    · exact absurd rfl h'
  | programRateKey capacity value =>
    simp only [programPortKraus, programKrausRateKey, kroneckerMap_apply, classicalKraus,
      of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · exact congrArg Prod.fst hacc.2
    · exact absurd rfl h'

/-- A nonzero entry of a read port keeps the hardwired cells. -/
theorem readPortKraus_apply_ne_zero_eq (port : ReadPort Rate Capacity Memory) (r : port.Result)
    {p p' : Unit × HardwiredRegister Rate Capacity Memory}
    (h : readPortKraus port r p p' ≠ 0) : p.2.2.1 = p'.2.2.1 := by
  cases port with
  | readCapacityKeyIn block update =>
    simp only [readPortKraus, readKrausCapacityKeyIn, kroneckerMap_apply, classicalKraus,
      of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · have hfst := congrArg Prod.fst hacc.2
      exact hfst
    · exact absurd rfl h'
  | readCapacityKeyOut rateMid update =>
    simp only [readPortKraus, readKrausCapacityKeyOut, kroneckerMap_apply, classicalKraus,
      of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · have hfst := congrArg Prod.fst hacc.2
      exact hfst
    · exact absurd rfl h'
  | readRateKey capacity update =>
    simp only [readPortKraus, readKrausRateKey, kroneckerMap_apply, classicalKraus,
      of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · have hfst := congrArg Prod.fst hacc.2
      exact hfst
    · exact absurd rfl h'

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **The hardwired cells grow under a table along the programmed runtime**: along a nonzero
entry of a port programming `table`, hardwired cells under `table` stay under `table`, and the
input's hardwired cells are under the output's. -/
theorem programmedKraus_apply_ne_zero_underTable (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (hport : ProgramsTable table port) (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {p p' : (hardwiredSpec Rate Capacity Memory).In port × HardwiredRegister Rate Capacity Memory}
    (h : programmedKraus Rate Capacity memory₀ port r p p' ≠ 0)
    (hp' : UnderTable table p'.2.2.1) :
    UnderTable table p.2.2.1 ∧ UnderTable p.2.2.1 p'.2.2.1 := by
  rcases port with (port | port) | port
  · have heq : p.2.2 = p'.2.2 := by
      cases port <;> exact hardwiredPort_apply_ne_zero_classical _ h
    rw [congrArg Prod.fst heq]
    exact ⟨hp', underTable_refl _⟩
  · rw [readPortKraus_apply_ne_zero_eq port r h]
    exact ⟨hp', underTable_refl _⟩
  · rw [programPortKraus_apply_ne_zero_eq port r h]
    exact ⟨underTable_update table hp' _ _ hport, underTable_setCell_of_underTable hp' _ _ hport⟩

/-- **A step of the programmed runtime keeps the states under a table with a property closed
under growth**: for a port programming `table` and a set `S` of hardwired cells that growth
under `table` keeps. -/
theorem querySupportedOn_programmedRuntime_step (table : HardwiredCells Rate Capacity)
    (S : Set (HardwiredCells Rate Capacity))
    (hS : ∀ W W' : HardwiredCells Rate Capacity, UnderTable table W → UnderTable W' W →
      W ∈ S → W' ∈ S)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (hport : ProgramsTable table port) (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
      QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | UnderTable table s.2.1 ∧ s.2.1 ∈ S} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | UnderTable table s.2.1 ∧ s.2.1 ∈ S}
      (((programmedRuntime Rate Capacity memory₀).step port).branch r σ) := by
  rw [programmedRuntime_branch]
  refine hσ.conj fun p p' hK hp' ↦ ?_
  obtain ⟨h₁, h₂⟩ :=
    programmedKraus_apply_ne_zero_underTable table memory₀ port hport r hK hp'.1
  exact ⟨h₁, hS _ _ hp'.1 h₂ hp'.2⟩

/-- **A program port leaves the label `disclosed`**: whatever the other hardwired cells, once its
cell holds its value the label is not inside `disclosed`. -/
def LeavesLabel {Slot : Type} (disclosedOf : HardwiredCells Rate Capacity → Finset Slot)
    (disclosed : Finset Slot) : (hardwiredSpec Rate Capacity Memory).Port → Prop
  | .inl _ => False
  | .inr port => ∀ W : HardwiredCells Rate Capacity,
      ¬ disclosedOf (W.setCell port.cell (some port.value)) ⊆ disclosed

/-- A leaving port is a program port, not a sponge or read port. -/
theorem LeavesLabel.not_isLeft {Slot : Type}
    (disclosedOf : HardwiredCells Rate Capacity → Finset Slot) (disclosed : Finset Slot)
    {port : (hardwiredSpec Rate Capacity Memory).Port}
    (h : LeavesLabel disclosedOf disclosed port) : ¬ port.isLeft = true := by
  rcases port with port | port
  · exact absurd h id
  · exact Bool.false_ne_true

/-- **A leaving call lands outside the label**, from any input under the table it programs. -/
theorem querySupportedOn_programmedRuntime_step_of_leavesLabel {Slot : Type} [DecidableEq Slot]
    (table : HardwiredCells Rate Capacity)
    (disclosedOf : HardwiredCells Rate Capacity → Finset Slot) (memory₀ : Memory)
    (disclosed : Finset Slot) {port : (hardwiredSpec Rate Capacity Memory).Port}
    (hleave : LeavesLabel disclosedOf disclosed port) (hport : ProgramsTable table port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
      QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | UnderTable table s.2.1} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      ({s : HardwiredRegister Rate Capacity Memory | UnderTable table s.2.1} ∩
        {s | ¬ disclosedOf s.2.1 ⊆ disclosed})
      (((programmedRuntime Rate Capacity memory₀).step port).branch r σ) := by
  rw [programmedRuntime_branch]
  refine hσ.conj fun p p' hK hp' ↦ ?_
  refine ⟨(programmedKraus_apply_ne_zero_underTable table memory₀ port hport r hK hp').1, ?_⟩
  rcases port with port | port
  · exact absurd hleave id
  · show ¬ disclosedOf p.2.2.1 ⊆ disclosed
    rw [programPortKraus_apply_ne_zero_eq port r hK]
    exact hleave _

/-- **The lazy-sampling property of the programmed runtime** from agreeing programs: for a
label monotone in the hardwired cells, a family of programs hardwiring only the cells of a table
of their hidden values, agreeing until a call of a port leaving the label at hidden values
agreeing on the label, run from one initial state whose hardwired cells are under every table,
is lazily sampled on the sponge and read ports. -/
theorem lazilySampledOn_programmedRuntime {Slot : Type} [Fintype Slot] [DecidableEq Slot]
    {Value : Slot → Type} [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (disclosedOf : HardwiredCells Rate Capacity → Finset Slot)
    (hmono : ∀ W W' : HardwiredCells Rate Capacity,
      UnderTable W' W → disclosedOf W ⊆ disclosedOf W')
    (table : ((slot : Slot) → Value slot) → HardwiredCells Rate Capacity) (memory₀ : Memory)
    (x : ((slot : Slot) → Value slot) → QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : ∀ values, CallsOnly (ProgramsTable (table values)) (x values))
    (ρ₀ : Matrix (A × QReg.of (HardwiredRegister Rate Capacity Memory))
      (A × QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ)
    (hρ₀ : ∀ values, QuerySupportedOn (fun m : A × HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | UnderTable (table values) s.2.1} ρ₀)
    (hagree : ∀ (disclosed : Finset Slot) (values values' : (slot : Slot) → Value slot),
      AgreeOn disclosed values values' →
        AgreeUntil (LeavesLabel disclosedOf disclosed) (x values) (x values'))
    (j : ℕ) :
    LazilySampledOn (programmedRuntime Rate Capacity memory₀) I (fun port ↦ port.isLeft = true)
      (fun s : HardwiredRegister Rate Capacity Memory ↦ disclosedOf s.2.1) x (fun _ ↦ ρ₀) j :=
  lazilySampledOn_of_agreeUntil (programmedRuntime Rate Capacity memory₀) I
    (fun s : HardwiredRegister Rate Capacity Memory ↦ disclosedOf s.2.1)
    (fun port ↦ port.isLeft = true) (LeavesLabel disclosedOf)
    (fun values ↦ {s : HardwiredRegister Rate Capacity Memory | UnderTable (table values) s.2.1})
    (fun values ↦ ProgramsTable (table values))
    (fun values port hport r σ hσ ↦ by
      have h := querySupportedOn_programmedRuntime_step (table values) Set.univ
        (fun _ _ _ _ _ ↦ Set.mem_univ _) memory₀ port hport r
        (hσ.mono fun s hs ↦ ⟨hs, Set.mem_univ _⟩)
      exact h.mono fun s hs ↦ hs.1)
    (fun disclosed values port hport r σ hσ ↦
      querySupportedOn_programmedRuntime_step (table values) {W | ¬ disclosedOf W ⊆ disclosed}
        (fun W W' _ hWW' hW hW' ↦ hW ((hmono W W' hWW').trans hW')) memory₀ port hport r hσ)
    (fun _ _ hport ↦ hport.not_isLeft)
    (fun disclosed values port hleave hport r σ hσ ↦
      querySupportedOn_programmedRuntime_step_of_leavesLabel (table values) disclosedOf memory₀
        disclosed hleave hport r hσ)
    x hx ρ₀ hρ₀ hagree j

end hardwired

end leanSphincs.Quantum
