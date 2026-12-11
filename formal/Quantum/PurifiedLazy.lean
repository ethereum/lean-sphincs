module

public import Quantum.KeyAveraging

@[expose] public section

/-!
# Lazy sampling for the purified hardwired runtime

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6). The lazy-sampling property of
`Quantum/LazyAgreement.lean` (`lazilySampledOn_programmedRuntime`), transported to the purified
hardwired runtime of `Quantum/PurifiedHardwired.lean`: its hardwired cells grow under the table
of the program along every nonzero entry of a port programming that table, exactly as in the
programmed runtime (`purifiedHardwiredKraus_apply_ne_zero_underTable`), so a family of agreeing
programs is lazily sampled against it on the sponge and read ports
(`lazilySampledOn_purifiedHardwiredRuntime`).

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

/-- A nonzero entry of a purified read port keeps the hardwired cells. -/
theorem purifiedHardwiredReadKraus_apply_ne_zero_eq (table : HardwiredCells Rate Capacity)
    (port : ReadPort Rate Capacity Memory) (r : port.Result)
    {p p' : Unit × PurifiedRegister Rate Capacity Memory}
    (h : purifiedHardwiredReadKraus table port r p p' ≠ 0) : p.2.2.1 = p'.2.2.1 := by
  cases port with
  | readCapacityKeyIn block update =>
    simp only [purifiedHardwiredReadKraus, kroneckerMap_apply, classicalKraus, of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · have hfst := congrArg Prod.fst hacc.2
      exact hfst
    · exact absurd rfl h'
  | readCapacityKeyOut rateMid update =>
    simp only [purifiedHardwiredReadKraus, kroneckerMap_apply, classicalKraus, of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · have hfst := congrArg Prod.fst hacc.2
      exact hfst
    · exact absurd rfl h'
  | readRateKey capacity update =>
    simp only [purifiedHardwiredReadKraus, kroneckerMap_apply, classicalKraus, of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · have hfst := congrArg Prod.fst hacc.2
      exact hfst
    · exact absurd rfl h'

/-- A nonzero entry of a purified program port sets its cell. -/
theorem purifiedProgramKraus_apply_ne_zero_eq (port : ProgramPort Rate Capacity)
    (r : port.Result) {p p' : Unit × PurifiedRegister Rate Capacity Memory}
    (h : purifiedProgramKraus port r p p' ≠ 0) :
    p.2.2.1 = p'.2.2.1.setCell port.cell (some port.value) := by
  cases port with
  | programCapacityKeyIn block value =>
    simp only [purifiedProgramKraus, kroneckerMap_apply, classicalKraus, of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · exact congrArg Prod.fst hacc.2
    · exact absurd rfl h'
  | programCapacityKeyOut rateMid value =>
    simp only [purifiedProgramKraus, kroneckerMap_apply, classicalKraus, of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · exact congrArg Prod.fst hacc.2
    · exact absurd rfl h'
  | programRateKey capacity value =>
    simp only [purifiedProgramKraus, kroneckerMap_apply, classicalKraus, of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · exact congrArg Prod.fst hacc.2
    · exact absurd rfl h'

/-- A nonzero entry of a purified sponge port keeps the classical register. -/
theorem purifiedHardwiredSponge_U_apply_ne_zero_eq (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort)
    {p p' : (spongeKeyRegister Rate Capacity port) × PurifiedRegister Rate Capacity Memory}
    (h : (purifiedHardwiredSponge Rate Capacity table memory₀).U port p p' ≠ 0) : p.2 = p'.2 := by
  rcases p' with ⟨m, t⟩
  cases port <;>
  · change tableOracle _ p (m, t) ≠ 0 at h
    rw [tableOracle_apply] at h
    split_ifs at h with heq
    · rw [heq, tableOracleEquiv_apply]
    · exact absurd rfl h

/-- **The hardwired cells grow under a table along the purified hardwired runtime**: along a
nonzero entry of a port programming `table`, hardwired cells under `table` stay under `table`,
and the input's hardwired cells are under the output's. -/
theorem purifiedHardwiredKraus_apply_ne_zero_underTable (T table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (hport : ProgramsTable table port) (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {p p' : (hardwiredSpec Rate Capacity Memory).In port × PurifiedRegister Rate Capacity Memory}
    (h : purifiedHardwiredKraus Rate Capacity T memory₀ port r p p' ≠ 0)
    (hp' : UnderTable table p'.2.2.1) :
    UnderTable table p.2.2.1 ∧ UnderTable p.2.2.1 p'.2.2.1 := by
  rcases port with (port | port) | port
  · have heq : p.2 = p'.2 := purifiedHardwiredSponge_U_apply_ne_zero_eq T memory₀ port h
    rw [congrArg (fun q ↦ q.2.1) heq]
    exact ⟨hp', underTable_refl _⟩
  · rw [purifiedHardwiredReadKraus_apply_ne_zero_eq T port r h]
    exact ⟨hp', underTable_refl _⟩
  · rw [purifiedProgramKraus_apply_ne_zero_eq port r h]
    exact ⟨underTable_update table hp' _ _ hport, underTable_setCell_of_underTable hp' _ _ hport⟩

/-- **A step of the purified hardwired runtime keeps the states under a table with a property
closed under growth.** -/
theorem querySupportedOn_purifiedHardwired_step (T table : HardwiredCells Rate Capacity)
    (S : Set (HardwiredCells Rate Capacity))
    (hS : ∀ W W' : HardwiredCells Rate Capacity, UnderTable table W → UnderTable W' W →
      W ∈ S → W' ∈ S)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (hport : ProgramsTable table port) (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
      QReg.of (PurifiedRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory | UnderTable table s.2.1 ∧ s.2.1 ∈ S} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out port ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory | UnderTable table s.2.1 ∧ s.2.1 ∈ S}
      (((purifiedHardwiredRuntime Rate Capacity T memory₀).step port).branch r σ) := by
  rw [purifiedHardwiredRuntime_branch]
  refine hσ.conj fun p p' hK hp' ↦ ?_
  obtain ⟨h₁, h₂⟩ :=
    purifiedHardwiredKraus_apply_ne_zero_underTable T table memory₀ port hport r hK hp'.1
  exact ⟨h₁, hS _ _ hp'.1 h₂ hp'.2⟩

/-- **A leaving call lands outside the label** in the purified hardwired runtime. -/
theorem querySupportedOn_purifiedHardwired_step_of_leavesLabel {Slot : Type} [DecidableEq Slot]
    (T table : HardwiredCells Rate Capacity)
    (disclosedOf : HardwiredCells Rate Capacity → Finset Slot) (memory₀ : Memory)
    (disclosed : Finset Slot) {port : (hardwiredSpec Rate Capacity Memory).Port}
    (hleave : LeavesLabel disclosedOf disclosed port) (hport : ProgramsTable table port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
      QReg.of (PurifiedRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory | UnderTable table s.2.1} σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out port ×
      PurifiedRegister Rate Capacity Memory ↦ m.2)
      ({s : PurifiedRegister Rate Capacity Memory | UnderTable table s.2.1} ∩
        {s | ¬ disclosedOf s.2.1 ⊆ disclosed})
      (((purifiedHardwiredRuntime Rate Capacity T memory₀).step port).branch r σ) := by
  rw [purifiedHardwiredRuntime_branch]
  refine hσ.conj fun p p' hK hp' ↦ ?_
  refine ⟨(purifiedHardwiredKraus_apply_ne_zero_underTable T table memory₀ port hport r hK
    hp').1, ?_⟩
  rcases port with port | port
  · exact absurd hleave id
  · show ¬ disclosedOf p.2.2.1 ⊆ disclosed
    rw [purifiedProgramKraus_apply_ne_zero_eq port r hK]
    exact hleave _

/-- **The lazy-sampling property of the purified hardwired runtime** from agreeing programs,
as `lazilySampledOn_programmedRuntime`. -/
theorem lazilySampledOn_purifiedHardwiredRuntime {Slot : Type} [Fintype Slot] [DecidableEq Slot]
    {Value : Slot → Type} [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (T : HardwiredCells Rate Capacity)
    (disclosedOf : HardwiredCells Rate Capacity → Finset Slot)
    (hmono : ∀ W W' : HardwiredCells Rate Capacity,
      UnderTable W' W → disclosedOf W ⊆ disclosedOf W')
    (table : ((slot : Slot) → Value slot) → HardwiredCells Rate Capacity) (memory₀ : Memory)
    (x : ((slot : Slot) → Value slot) → QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : ∀ values, CallsOnly (ProgramsTable (table values)) (x values))
    (ρ₀ : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Memory))
      (A × QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ)
    (hρ₀ : ∀ values, QuerySupportedOn (fun m : A × PurifiedRegister Rate Capacity Memory ↦ m.2)
      {s : PurifiedRegister Rate Capacity Memory | UnderTable (table values) s.2.1} ρ₀)
    (hagree : ∀ (disclosed : Finset Slot) (values values' : (slot : Slot) → Value slot),
      AgreeOn disclosed values values' →
        AgreeUntil (LeavesLabel disclosedOf disclosed) (x values) (x values'))
    (j : ℕ) :
    LazilySampledOn (purifiedHardwiredRuntime Rate Capacity T memory₀) I
      (fun port ↦ port.isLeft = true)
      (fun s : PurifiedRegister Rate Capacity Memory ↦ disclosedOf s.2.1) x (fun _ ↦ ρ₀) j :=
  lazilySampledOn_of_agreeUntil (purifiedHardwiredRuntime Rate Capacity T memory₀) I
    (fun s : PurifiedRegister Rate Capacity Memory ↦ disclosedOf s.2.1)
    (fun port ↦ port.isLeft = true) (LeavesLabel disclosedOf)
    (fun values ↦ {s : PurifiedRegister Rate Capacity Memory | UnderTable (table values) s.2.1})
    (fun values ↦ ProgramsTable (table values))
    (fun values port hport r σ hσ ↦ by
      have h := querySupportedOn_purifiedHardwired_step T (table values) Set.univ
        (fun _ _ _ _ _ ↦ Set.mem_univ _) memory₀ port hport r
        (hσ.mono fun s hs ↦ ⟨hs, Set.mem_univ _⟩)
      exact h.mono fun s hs ↦ hs.1)
    (fun disclosed values port hport r σ hσ ↦
      querySupportedOn_purifiedHardwired_step T (table values) {W | ¬ disclosedOf W ⊆ disclosed}
        (fun W W' _ hWW' hW hW' ↦ hW ((hmono W W' hWW').trans hW')) memory₀ port hport r hσ)
    (fun _ _ hport ↦ hport.not_isLeft)
    (fun disclosed values port hleave hport r σ hσ ↦
      querySupportedOn_purifiedHardwired_step_of_leavesLabel T (table values) disclosedOf
        memory₀ disclosed hleave hport r hσ)
    x hx ρ₀ hρ₀ hagree j

end leanSphincs.Quantum
