module

public import Quantum.PurifiedLazy
public import Quantum.DomainLabel

@[expose] public section

/-!
# Lazy sampling for the purified hardwired runtime, domain-only labels

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6). The lazy-sampling property of
`Quantum/DomainLabel.lean` (`lazilySampledOn_programmedRuntime_domain`), for a label monotone in
the domain of the hardwired cells alone, transported to the purified hardwired runtime: along
every nonzero entry of a port the domain of the hardwired cells grows
(`purifiedHardwiredKraus_apply_ne_zero_domainWithin`), so a family of agreeing programs is
lazily sampled against it on the sponge and read ports, with no table of the hidden values and
no restriction on the program calls (`lazilySampledOn_purifiedHardwiredRuntime_domain`). This
is the form the hardwired game of the ideal data satisfies (`Quantum/GameAgreement.lean`),
now at the purified programmed runtime where the sector weights live.

Status: no security theorem is proved here.
-/

open Matrix
open scoped Kronecker ENNReal NNReal

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **The domain of the hardwired cells grows along the purified hardwired runtime.** -/
theorem purifiedHardwiredKraus_apply_ne_zero_domainWithin (T : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {p p' : (hardwiredSpec Rate Capacity Memory).In port × PurifiedRegister Rate Capacity Memory}
    (h : purifiedHardwiredKraus Rate Capacity T memory₀ port r p p' ≠ 0) :
    DomainWithin p'.2.2.1 p.2.2.1 := by
  rcases port with (port | port) | port
  · have heq : p.2 = p'.2 := purifiedHardwiredSponge_U_apply_ne_zero_eq T memory₀ port h
    rw [congrArg (fun q ↦ q.2.1) heq]
    exact domainWithin_refl _
  · rw [purifiedHardwiredReadKraus_apply_ne_zero_eq T port r h]
    exact domainWithin_refl _
  · rw [purifiedProgramKraus_apply_ne_zero_eq port r h]
    exact domainWithin_setCell _ _ _

/-- **A step of the purified hardwired runtime keeps the states in a set of hardwired cells
closed under the domain order.** -/
theorem querySupportedOn_purifiedHardwired_step_domain (T : HardwiredCells Rate Capacity)
    (S : Set (HardwiredCells Rate Capacity))
    (hS : ∀ W W' : HardwiredCells Rate Capacity, DomainWithin W W' → W ∈ S → W' ∈ S)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
      QReg.of (PurifiedRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory | s.2.1 ∈ S} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out port ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory | s.2.1 ∈ S}
      (((purifiedHardwiredRuntime Rate Capacity T memory₀).step port).branch r σ) := by
  rw [purifiedHardwiredRuntime_branch]
  refine hσ.conj fun p p' hK hp' ↦ ?_
  exact hS _ _ (purifiedHardwiredKraus_apply_ne_zero_domainWithin T memory₀ port r hK) hp'

/-- **A leaving call lands outside the label**, from any input, in the purified hardwired
runtime. -/
theorem querySupportedOn_purifiedHardwired_step_of_leavesLabel_domain {Slot : Type}
    [DecidableEq Slot] (T : HardwiredCells Rate Capacity)
    (disclosedOf : HardwiredCells Rate Capacity → Finset Slot) (memory₀ : Memory)
    (disclosed : Finset Slot) {port : (hardwiredSpec Rate Capacity Memory).Port}
    (hleave : LeavesLabel disclosedOf disclosed port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
      QReg.of (PurifiedRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
      PurifiedRegister Rate Capacity Memory ↦ m.2) Set.univ σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out port ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory | ¬ disclosedOf s.2.1 ⊆ disclosed}
      (((purifiedHardwiredRuntime Rate Capacity T memory₀).step port).branch r σ) := by
  rw [purifiedHardwiredRuntime_branch]
  refine hσ.conj fun p p' hK _ ↦ ?_
  rcases port with port | port
  · exact absurd hleave id
  · show ¬ disclosedOf p.2.2.1 ⊆ disclosed
    rw [purifiedProgramKraus_apply_ne_zero_eq port r hK]
    exact hleave _

/-- **The lazy-sampling property of the purified hardwired runtime for a domain-only label**,
as `lazilySampledOn_programmedRuntime_domain`: for a label monotone in the domain of the
hardwired cells and a family of programs agreeing until a call of a port leaving the label at
hidden values agreeing on the label, run from one initial state, with no restriction on the
program calls. -/
theorem lazilySampledOn_purifiedHardwiredRuntime_domain {Slot : Type} [Fintype Slot]
    [DecidableEq Slot] {Value : Slot → Type} [∀ slot, Fintype (Value slot)]
    [∀ slot, DecidableEq (Value slot)] {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w}
    {A : QReg} (T : HardwiredCells Rate Capacity)
    (disclosedOf : HardwiredCells Rate Capacity → Finset Slot)
    (hmono : ∀ W W' : HardwiredCells Rate Capacity,
      DomainWithin W W' → disclosedOf W ⊆ disclosedOf W')
    (base : Finset Slot) (hbase : ∀ W : HardwiredCells Rate Capacity, base ⊆ disclosedOf W)
    (memory₀ : Memory)
    (x : ((slot : Slot) → Value slot) → QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (ρ₀ : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Memory))
      (A × QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ)
    (hagree : ∀ (disclosed : Finset Slot), base ⊆ disclosed →
      ∀ (values values' : (slot : Slot) → Value slot), AgreeOn disclosed values values' →
        AgreeUntil (LeavesLabel disclosedOf disclosed) (x values) (x values'))
    (j : ℕ) :
    LazilySampledOn (purifiedHardwiredRuntime Rate Capacity T memory₀) I
      (fun port ↦ port.isLeft = true)
      (fun s : PurifiedRegister Rate Capacity Memory ↦ disclosedOf s.2.1) x (fun _ ↦ ρ₀) j :=
  lazilySampledOn_of_agreeUntil_base (purifiedHardwiredRuntime Rate Capacity T memory₀) I
    (fun s : PurifiedRegister Rate Capacity Memory ↦ disclosedOf s.2.1)
    (fun port ↦ port.isLeft = true) (LeavesLabel disclosedOf) (fun _ ↦ Set.univ)
    (fun _ _ ↦ True)
    (fun _ _ _ _ _ _ ↦ querySupportedOn_univ _ _)
    (fun disclosed _ port _ r σ hσ ↦ by
      have h := querySupportedOn_purifiedHardwired_step_domain T
        {W | ¬ disclosedOf W ⊆ disclosed}
        (fun W W' hWW' hW hW' ↦ hW ((hmono W W' hWW').trans hW')) memory₀ port r
        (hσ.mono fun s hs ↦ hs.2)
      exact h.mono fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
    (fun _ _ hport ↦ hport.not_isLeft)
    (fun disclosed _ port hleave _ r σ hσ ↦
      (querySupportedOn_purifiedHardwired_step_of_leavesLabel_domain T disclosedOf memory₀
        disclosed hleave r hσ).mono fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
    base (fun _ s _ ↦ hbase s.2.1) x (fun _ ↦ callsOnly_true _) ρ₀
    (fun _ ↦ querySupportedOn_univ _ _) hagree j

end leanSphincs.Quantum
