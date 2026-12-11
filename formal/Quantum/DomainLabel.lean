module

public import Quantum.LazyAgreement

@[expose] public section

/-!
# Labels of the hardwired domain

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The lazy-sampling theorem
of the programmed runtime (`lazilySampledOn_programmedRuntime`, `Quantum/LazyAgreement.lean`)
fixes a table of the hidden values and requires the programs to hardwire only its cells, which
keeps the hardwired cells under the table. The hardwired game at the coin coordinates of the
honest rounds does not fit that mould: a disclosure batch programs each cell with the value of
its own round, two honest rounds may collide on a cell, and a later program call then overwrites
a cell hardwired earlier, so no table bounds the hardwired cells. This file replaces the table by
the *domain* of the hardwired cells: a label depending only on which cells are hardwired, not on
their values, is monotone along every port of the programmed runtime, whatever values the ports
write.

* **Agreement outside the base** (`lazilySampledOn_of_agreeUntil_base`): when the label of
  every state of the invariants contains a fixed set `base` of coordinates, the agreement of the
  programs is only needed at disclosed sets containing `base`: at the other disclosed sets no
  state of the invariants carries the label, so both weights vanish
  (`queryWeight_eq_zero_of_supportedOn`).
* **The domain order** (`DomainWithin W W'`): every cell hardwired in `W` is hardwired in `W'`
  (`domainWithin_refl`, `DomainWithin.trans`, `domainWithin_setCell`).
  `programmedKraus_apply_ne_zero_domainWithin`: along a nonzero entry of any port of the
  programmed runtime, the domain of the input's hardwired cells is within the output's;
  `querySupportedOn_programmedRuntime_step_domain`: a set of hardwired cells closed upward in
  the domain order is kept by every port.
* **The lazy-sampling property for a domain label**
  (`lazilySampledOn_programmedRuntime_domain`): for a label monotone in the domain order and
  containing `base` everywhere, any family of programs, with no restriction on the ports they
  call, from any initial state, agreeing until a call of a port leaving the label
  (`LeavesLabel`) at hidden values agreeing on a disclosed set containing `base`, is lazily
  sampled on the sponge and read ports. `leavesLabel_of_setCell_empty`: a program port whose
  cell alone, hardwired over the empty cells, puts the label outside `disclosed` leaves the
  label.

**Status.** Generic transfer of the lazy-sampling property; the label of the hardwired game at
the coin coordinates and the agreement of its runs are later parts, and no security theorem is
proved here.
-/

open Matrix Finset
open scoped Kronecker ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Agreement outside the base -/

section lazy

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (R : QuantumRuntime spec)
  (I : L.Interp) {W : QReg → Type w} {A : QReg}
  {Slot : Type} [Fintype Slot] [DecidableEq Slot] {Value : Slot → Type}
  [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]

/-- **The lazy-sampling property from agreement outside the base.** As
`lazilySampledOn_of_agreeUntil`, with the agreement of the programs only required at disclosed
sets containing `base`, a set of coordinates inside the label of every state of the invariants:
at a disclosed set not containing `base`, no state of the invariants carries the label, so the
weights of both programs vanish. -/
theorem lazilySampledOn_of_agreeUntil_base (disclosedOf : R.D → Finset Slot)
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
    (base : Finset Slot) (hbase : ∀ values s, s ∈ Inv values → base ⊆ disclosedOf s)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (hx : ∀ values, CallsOnly (Allowed values) (x values))
    (ρ₀ : Matrix (A × R.D) (A × R.D) ℂ)
    (hρ₀ : ∀ values, QuerySupportedOn (fun m : A × R.D ↦ m.2) (Inv values) ρ₀)
    (hagree : ∀ (disclosed : Finset Slot), base ⊆ disclosed →
      ∀ (values values' : (slot : Slot) → Value slot), AgreeOn disclosed values values' →
        AgreeUntil (leaving disclosed) (x values) (x values'))
    (j : ℕ) : LazilySampledOn R I charged disclosedOf x (fun _ ↦ ρ₀) j := by
  intro disclosed values values' hvalues C hC hcharged
  by_cases hdisclosed : base ⊆ disclosed
  · refine queryWeight_eq_of_agreeUntil R I (Allowed values) (Inv values) (Inv values')
      (Inv values ∩ {s | ¬ disclosedOf s ⊆ disclosed})
      (Inv values' ∩ {s | ¬ disclosedOf s ⊆ disclosed}) (Allowed values') (hInv values)
      (hInv values') (hGone disclosed values) (hGone disclosed values') (leaving disclosed)
      charged (hleave disclosed) (hlands disclosed values) (hlands disclosed values')
      (fun port ↦ diagonalMass (C port)) (fun port σ hσ ↦ ?_) (fun port σ hσ ↦ ?_)
      (fun port hport σ ↦ ?_) (hagree disclosed hdisclosed values values' hvalues) (hx values)
      (hx values') (hρ₀ values) (hρ₀ values') j
    · refine diagonalMass_eq_zero_of_supportedOn ?_ hσ
      intro p hp hgone
      exact hgone.2 (by rw [hC port p hp])
    · refine diagonalMass_eq_zero_of_supportedOn ?_ hσ
      intro p hp hgone
      exact hgone.2 (by rw [hC port p hp])
    · rw [hcharged port hport, diagonalMass_empty]
  · have hzero : ∀ values'' : (slot : Slot) → Value slot,
        R.queryWeight I (fun port ↦ diagonalMass (C port)) (x values'') ρ₀ j = 0 :=
      fun values'' ↦
        queryWeight_eq_zero_of_supportedOn R I (Allowed values'') (Inv values'') (hInv values'')
          (fun port ↦ diagonalMass (C port))
          (fun port σ hσ ↦ diagonalMass_eq_zero_of_supportedOn
            (fun p hp hmem ↦ hdisclosed (by rw [← hC port p hp]; exact hbase values'' p.2 hmem))
            hσ)
          (x values'') (hx values'') (hρ₀ values'') j
    rw [hzero values, hzero values']

end lazy

/-! ## The domain of the hardwired cells -/

section hardwired

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- **The domain order on hardwired cells**: every cell hardwired in `W` is hardwired in `W'`,
whatever the values. -/
def DomainWithin (W W' : HardwiredCells Rate Capacity) : Prop :=
  ∀ cell, W.cell cell ≠ none → W'.cell cell ≠ none

/-- The domain order is reflexive. -/
theorem domainWithin_refl (W : HardwiredCells Rate Capacity) : DomainWithin W W :=
  fun _ h ↦ h

/-- The domain order is transitive. -/
theorem DomainWithin.trans {W W' W'' : HardwiredCells Rate Capacity} (h : DomainWithin W W')
    (h' : DomainWithin W' W'') : DomainWithin W W'' :=
  fun cell hcell ↦ h' cell (h cell hcell)

/-- Hardwiring a cell grows the domain. -/
theorem domainWithin_setCell (W : HardwiredCells Rate Capacity) (cell : SpongeCell Rate Capacity)
    (value : cell.Value) : DomainWithin W (W.setCell cell (some value)) := by
  intro cell' hcell'
  by_cases hc : cell' = cell
  · subst hc
    rw [SpongeDatabaseRegister.cell_setCell_self]
    exact Option.some_ne_none _
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne W hc]
    exact hcell'

/-- The empty hardwired cells hold nothing. -/
theorem cell_emptyHardwiredCells (cell : SpongeCell Rate Capacity) :
    (emptyHardwiredCells Rate Capacity).cell cell = none := by
  cases cell <;> rfl

/-- **A program port whose cell alone leaves the label leaves it**: for a label monotone in the
domain order, if hardwiring the port's cell over the empty cells puts the label outside
`disclosed`, so does hardwiring it over any cells. -/
theorem leavesLabel_of_setCell_empty {Slot : Type}
    (disclosedOf : HardwiredCells Rate Capacity → Finset Slot)
    (hmono : ∀ W W' : HardwiredCells Rate Capacity,
      DomainWithin W W' → disclosedOf W ⊆ disclosedOf W')
    (disclosed : Finset Slot) (port : ProgramPort Rate Capacity)
    (h : ¬ disclosedOf ((emptyHardwiredCells Rate Capacity).setCell port.cell (some port.value)) ⊆
      disclosed) :
    LeavesLabel disclosedOf disclosed (.inr port : (hardwiredSpec Rate Capacity Memory).Port) := by
  intro W hW
  refine h ((hmono _ _ ?_).trans hW)
  intro cell hcell
  by_cases hc : cell = port.cell
  · subst hc
    rw [SpongeDatabaseRegister.cell_setCell_self]
    exact Option.some_ne_none _
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ hc, cell_emptyHardwiredCells] at hcell
    exact absurd rfl hcell

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **The domain grows along the programmed runtime**: along a nonzero entry of any port, the
domain of the input's hardwired cells is within the output's. -/
theorem programmedKraus_apply_ne_zero_domainWithin (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {p p' : (hardwiredSpec Rate Capacity Memory).In port × HardwiredRegister Rate Capacity Memory}
    (h : programmedKraus Rate Capacity memory₀ port r p p' ≠ 0) :
    DomainWithin p'.2.2.1 p.2.2.1 := by
  rcases port with (port | port) | port
  · have heq : p.2.2 = p'.2.2 := by
      cases port <;> exact hardwiredPort_apply_ne_zero_classical _ h
    rw [congrArg Prod.fst heq]
    exact domainWithin_refl _
  · rw [readPortKraus_apply_ne_zero_eq port r h]
    exact domainWithin_refl _
  · rw [programPortKraus_apply_ne_zero_eq port r h]
    exact domainWithin_setCell _ _ _

/-- **A step of the programmed runtime keeps the states whose hardwired cells lie in a set
closed upward in the domain order**, for every port. -/
theorem querySupportedOn_programmedRuntime_step_domain (S : Set (HardwiredCells Rate Capacity))
    (hS : ∀ W W' : HardwiredCells Rate Capacity, DomainWithin W W' → W ∈ S → W' ∈ S)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
      QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | s.2.1 ∈ S} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | s.2.1 ∈ S}
      (((programmedRuntime Rate Capacity memory₀).step port).branch r σ) := by
  rw [programmedRuntime_branch]
  refine hσ.conj fun p p' hK hp' ↦ ?_
  exact hS _ _ (programmedKraus_apply_ne_zero_domainWithin memory₀ port r hK) hp'

/-- **A leaving call lands outside the label**, from any input. -/
theorem querySupportedOn_programmedRuntime_step_of_leavesLabel_domain {Slot : Type}
    [DecidableEq Slot] (disclosedOf : HardwiredCells Rate Capacity → Finset Slot)
    (memory₀ : Memory) (disclosed : Finset Slot) {port : (hardwiredSpec Rate Capacity Memory).Port}
    (hleave : LeavesLabel disclosedOf disclosed port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
      QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2) Set.univ σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
      {s : HardwiredRegister Rate Capacity Memory | ¬ disclosedOf s.2.1 ⊆ disclosed}
      (((programmedRuntime Rate Capacity memory₀).step port).branch r σ) := by
  rw [programmedRuntime_branch]
  refine hσ.conj fun p p' hK _ ↦ ?_
  rcases port with port | port
  · exact absurd hleave id
  · show ¬ disclosedOf p.2.2.1 ⊆ disclosed
    rw [programPortKraus_apply_ne_zero_eq port r hK]
    exact hleave _

/-- Every program calls only the ports of the trivial restriction. -/
theorem callsOnly_true {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}}
    {W : QReg → Type w} [DecidablePred (fun _ : spec.Port ↦ True)] {A : QReg}
    (x : QuantumComp L spec W A) : CallsOnly (fun _ ↦ True) x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y => exact callsOnly_pure _ y
  | primBind _ o k ih => exact (callsOnly_primBind_iff _ o k).mpr ih
  | queryBind _ port E ℓ k ih => exact (callsOnly_queryBind_iff _ port E ℓ k).mpr ⟨trivial, ih⟩

/-- **The lazy-sampling property of the programmed runtime for a domain label**: for a label
monotone in the domain order of the hardwired cells and containing `base` everywhere, any family
of programs from any initial state, agreeing until a call of a port leaving the label at hidden
values agreeing on a disclosed set containing `base`, is lazily sampled on the sponge and read
ports. No table of the hidden values and no restriction on the program calls is needed: the
domain only grows along the programmed runtime, whatever the ports write. -/
theorem lazilySampledOn_programmedRuntime_domain {Slot : Type} [Fintype Slot] [DecidableEq Slot]
    {Value : Slot → Type} [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (disclosedOf : HardwiredCells Rate Capacity → Finset Slot)
    (hmono : ∀ W W' : HardwiredCells Rate Capacity,
      DomainWithin W W' → disclosedOf W ⊆ disclosedOf W')
    (base : Finset Slot) (hbase : ∀ W : HardwiredCells Rate Capacity, base ⊆ disclosedOf W)
    (memory₀ : Memory)
    (x : ((slot : Slot) → Value slot) → QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (ρ₀ : Matrix (A × QReg.of (HardwiredRegister Rate Capacity Memory))
      (A × QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ)
    (hagree : ∀ (disclosed : Finset Slot), base ⊆ disclosed →
      ∀ (values values' : (slot : Slot) → Value slot), AgreeOn disclosed values values' →
        AgreeUntil (LeavesLabel disclosedOf disclosed) (x values) (x values'))
    (j : ℕ) :
    LazilySampledOn (programmedRuntime Rate Capacity memory₀) I (fun port ↦ port.isLeft = true)
      (fun s : HardwiredRegister Rate Capacity Memory ↦ disclosedOf s.2.1) x (fun _ ↦ ρ₀) j :=
  lazilySampledOn_of_agreeUntil_base (programmedRuntime Rate Capacity memory₀) I
    (fun s : HardwiredRegister Rate Capacity Memory ↦ disclosedOf s.2.1)
    (fun port ↦ port.isLeft = true) (LeavesLabel disclosedOf) (fun _ ↦ Set.univ)
    (fun _ _ ↦ True)
    (fun _ _ _ _ _ _ ↦ querySupportedOn_univ _ _)
    (fun disclosed _ port _ r σ hσ ↦ by
      have h := querySupportedOn_programmedRuntime_step_domain {W | ¬ disclosedOf W ⊆ disclosed}
        (fun W W' hWW' hW hW' ↦ hW ((hmono W W' hWW').trans hW')) memory₀ port r
        (hσ.mono fun s hs ↦ hs.2)
      exact h.mono fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
    (fun _ _ hport ↦ hport.not_isLeft)
    (fun disclosed _ port hleave _ r σ hσ ↦
      (querySupportedOn_programmedRuntime_step_of_leavesLabel_domain disclosedOf memory₀
        disclosed hleave r hσ).mono fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
    base (fun _ s _ ↦ hbase s.2.1) x (fun _ ↦ callsOnly_true _) ρ₀
    (fun _ ↦ querySupportedOn_univ _ _) hagree j

end hardwired

end leanSphincs.Quantum
