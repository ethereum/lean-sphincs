module

public import Quantum.EmptyOutcome
public import Quantum.HardwiredFlipCost
public import Quantum.ReadCommutator
public import Quantum.UnionTargetEvent
public import Quantum.LazyAgreement

@[expose] public section

/-!
# The flip set of a program call

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the program calls of the event bound. A
program call hardwiring `cell` to `value` is classical: on a basis state `s` of the hardwired
register it clears the database cell and hardwires the cell, `s ↦ hardwiredProgramMove cell value s`, and
returns the old contents. So its flip operator for an event `E` is diagonal,
`∑ᵣ Kᵣᴴ Q_E Kᵣ = Q_{hardwiredProgramMove⁻¹ E}` (`sum_programKraus_conj_projector`), and its flip cost with
the trivial projector `P = 0` is at most the weight of the *flip set*
`{s ∉ E | hardwiredProgramMove cell value s ∈ E}` (`flipCost_programPortKraus_zero_le`): the states the
call moves into the event. For the event of `TargetBad` of the capped hardwired union, upward
closure discards the old content of the cell: a flip fills a fresh cell of the union view with
the programmed cell cleared (`mem_programFlipSet_unionTargetEvent`), so for a state not depending
on the programmed value it has the fresh-cell bound over that value, when the target does not
depend on it either.

Status: a toolkit result. No security statement about leanSphincs is proved in this file.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

section register

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- A register is determined by its content at a cell and its clearing of the cell. -/
theorem SpongeDatabaseRegister.eq_of_cell_eq_of_setCell_eq
    {register register' : SpongeDatabaseRegister Rate Capacity} {cell : SpongeCell Rate Capacity}
    (hcell : register.cell cell = register'.cell cell)
    (hset : register.setCell cell none = register'.setCell cell none) : register = register' := by
  rw [← register.setCell_cell_self cell, ← register'.setCell_cell_self cell, ← hcell,
    ← SpongeDatabaseRegister.setCell_setCell register cell none,
    ← SpongeDatabaseRegister.setCell_setCell register' cell none, hset]

/-- **The entries of a one-cell operator**: those of the operator on the cell, between
registers that agree off the cell. -/
theorem spongeCellOp_apply (cell : SpongeCell Rate Capacity)
    (M : Matrix (Option cell.Value) (Option cell.Value) ℂ)
    (D' D : SpongeDatabaseRegister Rate Capacity) :
    spongeCellOp cell M D' D =
      if D'.setCell cell none = D.setCell cell none then M (D'.cell cell) (D.cell cell)
      else 0 := by
  split_ifs with h
  · have h1 : (D.setCell cell none).setCell cell (D'.cell cell) = D' := by
      rw [← h, SpongeDatabaseRegister.setCell_setCell, SpongeDatabaseRegister.setCell_cell_self]
    have h2 : (D.setCell cell none).setCell cell (D.cell cell) = D := by
      rw [SpongeDatabaseRegister.setCell_setCell, SpongeDatabaseRegister.setCell_cell_self]
    have := spongeCellOp_setCell_apply cell M (D.setCell cell none) (D'.cell cell) (D.cell cell)
    rwa [h1, h2] at this
  · by_contra hne
    refine h (SpongeDatabaseRegister.ext_cell fun cell' ↦ ?_)
    rcases eq_or_ne cell' cell with rfl | hc
    · rw [SpongeDatabaseRegister.cell_setCell_self, SpongeDatabaseRegister.cell_setCell_self]
    · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ hc,
        SpongeDatabaseRegister.cell_setCell_of_ne _ hc]
      exact spongeCellOp_apply_ne_zero hne cell' hc

end register

section program

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- **The move of a program call** on the basis states: clear the database cell, hardwire the
cell to `value`. -/
def hardwiredProgramMove (cell : SpongeCell Rate Capacity) (value : cell.Value)
    (s : HardwiredRegister Rate Capacity Memory) : HardwiredRegister Rate Capacity Memory :=
  (s.1.setCell cell none, s.2.1.setCell cell (some value), s.2.2)

/-- The program Kraus operator with outcome `r` moves the basis states with old contents `r`. -/
theorem programKraus_apply (cell : SpongeCell Rate Capacity) (value : cell.Value)
    (r : Option cell.Value × Option cell.Value) (u s : HardwiredRegister Rate Capacity Memory) :
    programKraus cell value r u s =
      if s.1.cell cell = r.1 ∧ s.2.1.cell cell = r.2 ∧ u = hardwiredProgramMove cell value s then 1
      else 0 := by
  obtain ⟨uD, uW, um⟩ := u
  obtain ⟨sD, sW, sm⟩ := s
  rw [programKraus, classicalKraus_apply, spongeCellOp_apply]
  simp only [discardCell, of_apply, hardwiredProgramMove, Prod.mk.injEq]
  by_cases h1 : sD.cell cell = r.1 <;> by_cases h2 : sW.cell cell = r.2 <;>
    by_cases h3 : uW = sW.setCell cell (some value) ∧ um = sm <;>
    by_cases h4 : uD = sD.setCell cell none <;>
    simp_all [SpongeDatabaseRegister.setCell_setCell, SpongeDatabaseRegister.cell_setCell_self]
  intro h5 h6
  exact h4 (SpongeDatabaseRegister.eq_of_cell_eq_of_setCell_eq
    (by rw [h6, SpongeDatabaseRegister.cell_setCell_self])
    (by rw [h5, SpongeDatabaseRegister.setCell_setCell]))

/-- The adjoint of a program Kraus operator: its entries are real. -/
theorem conjTranspose_programKraus_apply (cell : SpongeCell Rate Capacity) (value : cell.Value)
    (r : Option cell.Value × Option cell.Value) (t u : HardwiredRegister Rate Capacity Memory) :
    (programKraus cell value r)ᴴ t u = programKraus cell value r u t := by
  rw [conjTranspose_apply, programKraus_apply]
  split_ifs <;> simp

/-- The cell contents and the move of a program call determine the state. -/
theorem hardwiredProgramMove_injective_of_cell {cell : SpongeCell Rate Capacity} {value : cell.Value}
    {s t : HardwiredRegister Rate Capacity Memory} (h1 : t.1.cell cell = s.1.cell cell)
    (h2 : t.2.1.cell cell = s.2.1.cell cell)
    (h : hardwiredProgramMove cell value t = hardwiredProgramMove cell value s) : t = s := by
  simp only [hardwiredProgramMove, Prod.mk.injEq] at h
  exact Prod.ext (SpongeDatabaseRegister.eq_of_cell_eq_of_setCell_eq h1 h.1)
    (Prod.ext (SpongeDatabaseRegister.eq_of_cell_eq_of_setCell_eq h2
      (by simpa only [SpongeDatabaseRegister.setCell_setCell] using
        congrArg (fun W ↦ SpongeDatabaseRegister.setCell W cell none) h.2.1)) h.2.2)

/-- The projector of the hardwired register on an event, as a diagonal of real indicators. -/
theorem hardwiredProjector_eq_diagonal (event : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ event)] :
    hardwiredProjector event =
      diagonal fun s ↦ (((if s ∈ event then 1 else 0 : ℝ)) : ℂ) := by
  ext s t
  simp only [hardwiredProjector, labelProjector, diagonal_apply, decide_eq_true_eq]
  split_ifs <;> simp

/-- **The flip operator of a program call is diagonal**: the Kraus operators sandwiching the
projector on an event add up to the projector on its preimage under the move. -/
theorem sum_programKraus_conj_projector (cell : SpongeCell Rate Capacity) (value : cell.Value)
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)] :
    ∑ r, (programKraus cell value r)ᴴ * hardwiredProjector event * programKraus cell value r =
      hardwiredProjector {s | hardwiredProgramMove cell value s ∈ event} := by
  ext t s
  rw [Matrix.sum_apply]
  simp only [hardwiredProjector_eq_diagonal, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    conjTranspose_programKraus_apply, programKraus_apply, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (s.1.cell cell, s.2.1.cell cell)]
  · rw [Finset.sum_eq_single (hardwiredProgramMove cell value s)]
    · by_cases hts : t = s
      · subst hts
        simp
      · have : ¬(t.1.cell cell = s.1.cell cell ∧ t.2.1.cell cell = s.2.1.cell cell ∧
            hardwiredProgramMove cell value s = hardwiredProgramMove cell value t) :=
          fun h ↦ hts (hardwiredProgramMove_injective_of_cell h.1 h.2.1 h.2.2.symm)
        simp [hts, this]
    · intro u _ hu
      simp [hu]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have : ¬(s.1.cell cell = r.1 ∧ s.2.1.cell cell = r.2) :=
      fun h ↦ hr (Prod.ext h.1.symm h.2.symm)
    by_cases h : s.1.cell cell = r.1 ∧ s.2.1.cell cell = r.2 ∧ u = hardwiredProgramMove cell value s
    · exact absurd ⟨h.1, h.2.1⟩ this
    · simp only [h, ↓reduceIte]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The program port Kraus operators are the program Kraus operators of its cell and value. -/
theorem sum_programPortKraus_conj_projector [Nonempty Rate] [Nonempty Capacity]
    (port : ProgramPort Rate Capacity)
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)] :
    ∑ r, (programPortKraus port r)ᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ hardwiredProjector event) *
        programPortKraus port r =
      (1 : Matrix Unit Unit ℂ) ⊗ₖ
        hardwiredProjector {s | hardwiredProgramMove port.cell port.value s ∈ event} := by
  have key : ∀ (cell : SpongeCell Rate Capacity) (value : cell.Value)
      (K : Option cell.Value × Option cell.Value →
        Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ),
      K = programKraus cell value →
      ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ K r)ᴴ *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ hardwiredProjector event) *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ K r) =
        (1 : Matrix Unit Unit ℂ) ⊗ₖ hardwiredProjector {s | hardwiredProgramMove cell value s ∈ event} := by
    rintro cell value K rfl
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [sum_kronecker_right, sum_programKraus_conj_projector]
  cases port with
  | programCapacityKeyIn block value =>
    exact key (.capacityKeyIn block) value _
      (funext (programKrausCapacityKeyIn_eq_programKraus block value))
  | programCapacityKeyOut rateMid value =>
    exact key (.capacityKeyOut rateMid) value _
      (funext (programKrausCapacityKeyOut_eq_programKraus rateMid value))
  | programRateKey capacity value =>
    exact key (.rateKey capacity) value _
      (funext (programKrausRateKey_eq_programKraus capacity value))

/-- **The flip set of a program call**: the states outside the event that the call moves into
it. -/
def programFlipSet (event : Set (HardwiredRegister Rate Capacity Memory))
    (port : ProgramPort Rate Capacity) : Set (HardwiredRegister Rate Capacity Memory) :=
  {s | s ∉ event ∧ hardwiredProgramMove port.cell port.value s ∈ event}

instance (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (port : ProgramPort Rate Capacity) : DecidablePred (· ∈ programFlipSet event port) :=
  fun s ↦ inferInstanceAs (Decidable (s ∉ event ∧ hardwiredProgramMove port.cell port.value s ∈ event))

/-- The real trace of a positive semidefinite state against a diagonal next to a trivial
register is monotone in the diagonal. -/
theorem re_trace_one_kronecker_diagonal_mul_le {A : Type} [Fintype A] [DecidableEq A]
    (f g : HardwiredRegister Rate Capacity Memory → ℝ) (hfg : ∀ s, f s ≤ g s)
    {σ : Matrix (A × HardwiredRegister Rate Capacity Memory)
      (A × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun s ↦ (f s : ℂ)) * σ).trace.re ≤
      (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun s ↦ (g s : ℂ)) * σ).trace.re := by
  rw [← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
  simp only [trace, diag_apply, diagonal_mul, one_mul, Complex.re_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hp := hσ.diag_nonneg (i := p)
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right (hfg p.2) (Complex.nonneg_iff.1 hp).1

/-- **The flip cost of a program call is at most the weight of its flip set**, with the trivial
projector `P = 0`. -/
theorem flipCost_programPortKraus_zero_le [Nonempty Rate] [Nonempty Capacity]
    (event : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ event)] (port : ProgramPort Rate Capacity)
    (σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ) (hσ : σ.PosSemidef) :
    flipCost event (programPortKraus port) 0 σ ≤
      potential (hardwiredProjector (programFlipSet event port)) σ := by
  have hzero : (2⁻¹ : ℝ) > 0 := by norm_num
  simp only [flipCost, sub_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, trace_zero,
    Complex.zero_re, ENNReal.ofReal_zero, mul_zero, ENNReal.zero_rpow_of_pos hzero, add_zero]
  rw [sum_programPortKraus_conj_projector, potential_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hardwiredProjector_eq_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [sub_mul, trace_sub, Complex.sub_re, sub_le_iff_le_add, ← Complex.add_re, ← trace_add,
    ← add_mul, ← kronecker_add, diagonal_add]
  convert re_trace_one_kronecker_diagonal_mul_le (A := Unit)
    (fun s ↦ if s ∈ {s | hardwiredProgramMove port.cell port.value s ∈ event} then 1 else 0)
    (fun s ↦ (if s ∈ programFlipSet event port then 1 else 0) + (if s ∈ event then 1 else 0))
    (fun s ↦ by
      by_cases h1 : s ∈ event <;>
        by_cases h2 : hardwiredProgramMove port.cell port.value s ∈ event <;>
        simp [programFlipSet, h1, h2])
    hσ using 5
  congr 1
  funext i
  by_cases h : i ∈ programFlipSet event port <;> by_cases h1 : i ∈ event <;> simp [h, h1]

end program

section union

variable {Rate Capacity Output : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] {Memory : Type}
  (π : Equiv.Perm (Rate × Capacity)) (truncate : Rate → Output)
  (target : List Rate → Option Output) (H : ℕ)

/-- Filling a cell does not decrease the size of a database. -/
theorem _root_.Quantum.Database.size_le_size_update_some {X Y : Type} [Fintype X]
    [DecidableEq X] (D : Database X Y) (x : X) (y : Y) :
    D.size ≤ Database.size (Function.update D x (some y)) := by
  refine Finset.card_le_card fun z hz ↦ ?_
  rw [Finset.mem_filter] at hz ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  by_cases h : z = x
  · subst h
    simp
  · rw [Function.update_of_ne h]
    exact hz.2

/-- Fewer hardwired cells stay below the cap. -/
theorem HardwiredWithin.of_setCell {hardwired : HardwiredCells Rate Capacity}
    {cell : SpongeCell Rate Capacity} {value : cell.Value}
    (h : HardwiredWithin H (hardwired.setCell cell (some value))) : HardwiredWithin H hardwired := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  cases cell with
  | capacityKeyIn block =>
    exact ⟨(Database.size_le_size_update_some _ block value).trans h₁, h₂, h₃⟩
  | capacityKeyOut rateMid =>
    exact ⟨h₁, (Database.size_le_size_update_some _ rateMid value).trans h₂, h₃⟩
  | rateKey capacity =>
    exact ⟨h₁, h₂, (Database.size_le_size_update_some _ capacity value).trans h₃⟩

/-- The union view after a program call: the union view with the cell set to the value. -/
theorem hardwiredView_programMove (hardwired : HardwiredCells Rate Capacity)
    (databases : SpongeDatabaseRegister Rate Capacity) (cell : SpongeCell Rate Capacity)
    (value : cell.Value) :
    hardwiredView (hardwired.setCell cell (some value)) (databases.setCell cell none) =
      (hardwiredView hardwired databases).setCell cell (some value) := by
  refine SpongeDatabaseRegister.ext_cell fun cell' ↦ ?_
  rw [hardwiredView_cell]
  rcases eq_or_ne cell' cell with rfl | hc
  · simp only [SpongeDatabaseRegister.cell_setCell_self, Option.some_or]
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ hc, SpongeDatabaseRegister.cell_setCell_of_ne _ hc,
      SpongeDatabaseRegister.cell_setCell_of_ne _ hc, hardwiredView_cell]

/-- A register extends its clearing of a cell. -/
theorem extendsAll_setCell_none_right (log : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) :
    ExtendsAll log.toSpongeDatabases (log.setCell cell none).toSpongeDatabases := by
  rw [extendsAll_toSpongeDatabases_iff]
  intro cell' value hv
  rcases eq_or_ne cell' cell with rfl | hc
  · rw [SpongeDatabaseRegister.cell_setCell_self] at hv
    exact absurd hv (by simp)
  · rwa [SpongeDatabaseRegister.cell_setCell_of_ne _ hc] at hv

/-- **A flip of a program call is a fresh-cell event of the union view.** A state that a program
call moves into the event of `TargetBad` of the capped hardwired union has a union view whose
clearing `V` of the programmed cell is outside `TargetBad`, while `V` with the cell set to the
programmed value is in it: the call fills a fresh cell of `V` (upward closure discards the old
content). -/
theorem mem_programFlipSet_unionTargetEvent {port : ProgramPort Rate Capacity}
    {s : HardwiredRegister Rate Capacity Memory}
    (hs : s ∈ programFlipSet (unionTargetEvent Memory π truncate target H) port) :
    HardwiredWithin H (s.2.1.setCell port.cell (some port.value)) ∧
      ((hardwiredView s.2.1 s.1).setCell port.cell none).toSpongeDatabases ∉
        TargetBad π truncate target ∧
      (((hardwiredView s.2.1 s.1).setCell port.cell none).setCell port.cell
        (some port.value)).toSpongeDatabases ∈ TargetBad π truncate target := by
  obtain ⟨hnot, hW, hbad⟩ := hs
  simp only [hardwiredProgramMove, hardwiredUnion, hardwiredView_programMove] at hW hbad
  rw [SpongeDatabaseRegister.setCell_setCell]
  refine ⟨hW, fun hV ↦ hnot ⟨hW.of_setCell, ?_⟩, hbad⟩
  exact TargetBad.mono (extendsAll_setCell_none_right _ _) hV

end union

end leanSphincs.Quantum

end
