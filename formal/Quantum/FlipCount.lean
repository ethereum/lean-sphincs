module

public import Quantum.ProgramFlip
public import Quantum.CapacityEvents
public import Quantum.SpongeEvent

@[expose] public section

/-!
# The values of a capacity cell that flip the union event

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the count `κ` of the program flips
(`quantum-security/OPEN-DECISIONS.md` §2). A program call flips the event of `TargetBad` of the
capped hardwired union by filling a fresh cell of the union view
(`mem_programFlipSet_unionTargetEvent`). At a fixed state whose databases have grade at most `M`,
the union view with the cell cleared does not depend on the programmed value, so the values of a
`capacityKeyIn` or `capacityKeyOut` cell that flip the event are at most the per-port counts of
`TargetBad` (`card_targetBad_setCapacityKeyIn_le`, `card_targetBad_setCapacityKeyOut_le`) at size
`H + M`.

* `card_programFlipSet_capacityKeyIn_le`, `card_programFlipSet_capacityKeyOut_le`.
* `cell_ne_of_mem_programFlipSet`: a flip happens only where the cell does not hold the
  programmed value yet.

**Status.** No security theorem is proved here.
-/

open Matrix Finset

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

section sizes

variable {X Y : Type} [Fintype X] [DecidableEq X]

/-- Clearing a cell does not increase the size of a database. -/
theorem _root_.Quantum.Database.size_update_none_le (D : Database X Y) (x : X) :
    Database.size (Function.update D x none) ≤ D.size := by
  refine Finset.card_le_card fun z hz ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  by_cases hzx : z = x
  · subst hzx
    simp at hz
  · rwa [Function.update_of_ne hzx] at hz

/-- The size of the cellwise `or` of two databases is at most the sum of their sizes. -/
theorem _root_.Quantum.Database.size_or_le (D D' : Database X Y) :
    Database.size (fun x ↦ (D x).or (D' x)) ≤ D.size + D'.size := by
  refine (Finset.card_le_card fun z hz ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hz ⊢
  cases h : D z with
  | none => rw [h, Option.none_or] at hz; exact Or.inr hz
  | some _ => exact Or.inl rfl

end sizes

section count

variable {Rate Capacity Output : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] {Memory : Type}
  {π : Equiv.Perm (Rate × Capacity)} {truncate : Rate → Output}
  {target : List Rate → Option Output} {H : ℕ}

/-- The sizes of the union view of a state, a cell cleared: at most the hardwired cells after
programming it plus the grade of the databases. -/
theorem sizes_union_setCell_none_le {s : HardwiredRegister Rate Capacity Memory} {M : ℕ}
    {cell : SpongeCell Rate Capacity} {value : cell.Value}
    (hW : HardwiredWithin H (s.2.1.setCell cell (some value))) (hM : databaseGrade s.1 ≤ M) :
    ((hardwiredView s.2.1 s.1).setCell cell none).1.size ≤ H + M ∧
      ((hardwiredView s.2.1 s.1).setCell cell none).2.1.size ≤ H + M ∧
      ((hardwiredView s.2.1 s.1).setCell cell none).2.2.size ≤ H + M := by
  have hW' : HardwiredWithin H s.2.1 := by
    obtain ⟨h₁, h₂, h₃⟩ := hW
    cases cell with
    | capacityKeyIn block =>
      exact ⟨(Database.size_le_size_update_some _ _ _).trans h₁, h₂, h₃⟩
    | capacityKeyOut rateMid =>
      exact ⟨h₁, (Database.size_le_size_update_some _ _ _).trans h₂, h₃⟩
    | rateKey capacity =>
      exact ⟨h₁, h₂, (Database.size_le_size_update_some _ _ _).trans h₃⟩
  obtain ⟨h₁, h₂, h₃⟩ := hW'
  have hM₁ : s.1.1.size ≤ M := (le_max_left _ _).trans hM
  have hM₂ : s.1.2.1.size ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM₃ : s.1.2.2.size ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have v₁ : (hardwiredView s.2.1 s.1).1.size ≤ H + M :=
    (Database.size_or_le _ _).trans (by omega)
  have v₂ : (hardwiredView s.2.1 s.1).2.1.size ≤ H + M :=
    (Database.size_or_le _ _).trans (by omega)
  have v₃ : (hardwiredView s.2.1 s.1).2.2.size ≤ H + M :=
    (Database.size_or_le _ _).trans (by omega)
  cases cell with
  | capacityKeyIn block =>
    exact ⟨(Database.size_update_none_le _ _).trans v₁, v₂, v₃⟩
  | capacityKeyOut rateMid =>
    exact ⟨v₁, (Database.size_update_none_le _ _).trans v₂, v₃⟩
  | rateKey capacity =>
    exact ⟨v₁, v₂, (Database.size_update_none_le _ _).trans v₃⟩

open scoped Classical in
/-- **The values of a `capacityKeyIn` cell flipping the union event** at a state with databases
of grade at most `M` are at most the `capacityKeyIn` count of `TargetBad` at size `H + M`. -/
theorem card_programFlipSet_capacityKeyIn_le {bound : ℕ} (hπ : GoodPermutation π bound)
    (s : HardwiredRegister Rate Capacity Memory) (M : ℕ) (block : Rate) :
    (univ.filter fun v : Capacity ↦
      s ∈ programFlipSet (unionTargetEvent Memory π truncate target H)
        (.programCapacityKeyIn block v) ∧ databaseGrade s.1 ≤ M).card ≤
      (H + M + 1) * ((H + M + 1) * (H + M) + 2 * (H + M)) * bound := by
  rcases Finset.eq_empty_or_nonempty (univ.filter fun v : Capacity ↦
      s ∈ programFlipSet (unionTargetEvent Memory π truncate target H)
        (.programCapacityKeyIn block v) ∧ databaseGrade s.1 ≤ M) with he | ⟨v₀, hv₀⟩
  · rw [he, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨h₀, hM⟩ := (Finset.mem_filter.1 hv₀).2
  obtain ⟨hW, hV, -⟩ := mem_programFlipSet_unionTargetEvent (hs := h₀)
  obtain ⟨hs₁, hs₂, -⟩ := sizes_union_setCell_none_le hW hM
  refine (Finset.card_le_card fun v hv ↦ ?_).trans
    (card_targetBad_setCapacityKeyIn_le (size := H + M) hπ hV hs₁ hs₂ (block := block) ?_)
  · obtain ⟨-, -, hbad⟩ := mem_programFlipSet_unionTargetEvent (hs := (Finset.mem_filter.1 hv).2.1)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hbad⟩
  · show Function.update (hardwiredView s.2.1 s.1).1 block none block = none
    simp

open scoped Classical in
/-- **The values of a `capacityKeyOut` cell flipping the union event** at a state with databases
of grade at most `M` are at most the `capacityKeyOut` count of `TargetBad` at size `H + M`. -/
theorem card_programFlipSet_capacityKeyOut_le {bound : ℕ} (hπ : GoodPermutation π bound)
    (s : HardwiredRegister Rate Capacity Memory) (M : ℕ) (rateMid : Rate) :
    (univ.filter fun v : Capacity ↦
      s ∈ programFlipSet (unionTargetEvent Memory π truncate target H)
        (.programCapacityKeyOut rateMid v) ∧ databaseGrade s.1 ≤ M).card ≤
      (H + M + 1) + (H + M) * ((H + M + 1) * (H + M) + (H + M) + 1) * bound +
        (H + M) * (H + M) * bound + (H + M) := by
  rcases Finset.eq_empty_or_nonempty (univ.filter fun v : Capacity ↦
      s ∈ programFlipSet (unionTargetEvent Memory π truncate target H)
        (.programCapacityKeyOut rateMid v) ∧ databaseGrade s.1 ≤ M) with he | ⟨v₀, hv₀⟩
  · rw [he, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨h₀, hM⟩ := (Finset.mem_filter.1 hv₀).2
  obtain ⟨hW, hV, -⟩ := mem_programFlipSet_unionTargetEvent (hs := h₀)
  obtain ⟨hs₁, hs₂, hs₃⟩ := sizes_union_setCell_none_le hW hM
  refine (Finset.card_le_card fun v hv ↦ ?_).trans
    (card_targetBad_setCapacityKeyOut_le (size := H + M) hπ hV hs₃ hs₁ hs₂ (rateMid := rateMid)
      ?_)
  · obtain ⟨-, -, hbad⟩ := mem_programFlipSet_unionTargetEvent (hs := (Finset.mem_filter.1 hv).2.1)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hbad⟩
  · show Function.update (hardwiredView s.2.1 s.1).2.1 rateMid none rateMid = none
    simp

/-- **A program call at a cell already holding its value flips nothing**: the union view does
not change. -/
theorem cell_ne_of_mem_programFlipSet {port : ProgramPort Rate Capacity}
    {s : HardwiredRegister Rate Capacity Memory}
    (hs : s ∈ programFlipSet (unionTargetEvent Memory π truncate target H) port) :
    s.2.1.cell port.cell ≠ some port.value := by
  intro hcell
  obtain ⟨hnot, hmove⟩ := hs
  have hW : s.2.1.setCell port.cell (some port.value) = s.2.1 := by
    rw [← hcell, SpongeDatabaseRegister.setCell_cell_self]
  have hview : hardwiredView s.2.1 (s.1.setCell port.cell none) = hardwiredView s.2.1 s.1 := by
    refine SpongeDatabaseRegister.ext_cell fun cell ↦ ?_
    rw [hardwiredView_cell, hardwiredView_cell]
    rcases eq_or_ne cell port.cell with rfl | hc
    · rw [hcell]
      rfl
    · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ hc]
  refine hnot ?_
  obtain ⟨hH, hbad⟩ := hmove
  simp only [hardwiredProgramMove, hW] at hH hbad
  refine ⟨hH, ?_⟩
  unfold hardwiredUnion at hbad ⊢
  rwa [hview] at hbad

end count

end leanSphincs.Quantum

end
