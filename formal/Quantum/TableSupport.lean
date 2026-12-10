module

public import Quantum.FixedTableRuntime
public import Quantum.HardwiredReadError

@[expose] public section

/-!
# The table runtime along runs that only program the table

Slice S7 of `quantum-security/qrpm-design.md` (§3.3, §3.8), part 5: the table runtime
(`tableRuntime`, `Quantum/HiddenHybrid.lean`) and the fixed-table runtime (`fixedTableRuntime`,
`Quantum/FixedTableRuntime.lean`) run every program whose program calls only program cells of
`table` with their table values to the same law.

* **The table support** (`TableSupport`): the states of the hardwired register in which the
  database content of every cell of `table` is empty and the recorded cells lie under `table`
  (`UnderTable`: every recorded cell is a cell of `table` with its table value, so that the view
  `hardwiredView W table` is `table`). The initial state is in it.
* **The invariant** (`forallQueries_tableRuntime`): every call of such a program against the
  table runtime, from an operator supported on the table support, receives an operator
  supported on the table support. The sponge ports commute with the projector on the empty
  content of a table cell (`compressedBlock_mul_spongeCellOp_comm`) and keep the classical
  data; the reads leave the table cells alone (`tableReadPortKraus_apply_ne_zero`); an allowed
  program empties the programmed cell and records a table value
  (`programPortKraus_apply_ne_zero`).
* **The agreement** (`tableKraus_mul_supportProjector`): after the projector on the table
  support, the Kraus operators of the two runtimes agree port by port.
* **The law** (`evalDistMap_tableRuntime_eq_fixedTable`,
  `evalDistMap_tableRuntime_eq_average_consistent`): such a program has the same law against
  the table runtime as against the fixed-table runtime, hence the law of the uniform mixture of
  the fixed-keys runtimes of the keys consistent with `table`.

The programs are restricted through a charge bound (`tableCharge`, `portCharge`): a program
call of a cell outside `table`, or of a table cell with another value, costs `1`, and the
programs have budget `0`. No security theorem is proved in this file.
-/

open Matrix
open scoped Kronecker ENNReal NNReal

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum IPFunctor

/-! ## Operators agreeing after a projector -/

section projector

variable {A B D E : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E] [DecidableEq A]
  [DecidableEq B] [DecidableEq D] [DecidableEq E]

/-- Two Kraus operators that agree after the projector on `S` (read on the second factor) act
alike on every operator supported on `S`, with any remainder `E` carried along. -/
theorem amplify_conj_eq_of_mul_diagonal (S : Set D) {K₁ K₂ : Matrix (B × D) (A × D) ℂ}
    (h : K₁ * diagonal (fun m : A × D ↦ S.indicator 1 m.2) =
      K₂ * diagonal (fun m : A × D ↦ S.indicator 1 m.2))
    {σ : Matrix ((A × D) × E) ((A × D) × E) ℂ}
    (hσ : QuerySupportedOn (fun m : (A × D) × E ↦ m.1.2) S σ) :
    (MatrixMap.conj K₁).amplify E σ = (MatrixMap.conj K₂).amplify E σ := by
  have hP : (diagonal fun m : (A × D) × E ↦ S.indicator 1 m.1.2) =
      diagonal (fun m : A × D ↦ S.indicator 1 m.2) ⊗ₖ (1 : Matrix E E ℂ) := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    congr 1
    funext m
    simp
  have hd : ∀ m : (A × D) × E, m.1.2 ∈ S → S.indicator (1 : D → ℂ) m.1.2 = 1 := fun m hm ↦ by
    simp [Set.indicator_of_mem hm]
  have hK : (K₁ ⊗ₖ (1 : Matrix E E ℂ)) * diagonal (fun m : (A × D) × E ↦ S.indicator 1 m.1.2) =
      (K₂ ⊗ₖ (1 : Matrix E E ℂ)) * diagonal (fun m : (A × D) × E ↦ S.indicator 1 m.1.2) := by
    rw [hP, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, h]
  rw [MatrixMap.amplify_conj, MatrixMap.amplify_conj]
  calc MatrixMap.conj (K₁ ⊗ₖ 1) σ
      = MatrixMap.conj ((K₁ ⊗ₖ 1) * diagonal (fun m : (A × D) × E ↦ S.indicator 1 m.1.2)) σ := by
        rw [MatrixMap.conj_mul, LinearMap.comp_apply, hσ.conj_diagonal_eq_self hd]
    _ = MatrixMap.conj ((K₂ ⊗ₖ 1) * diagonal (fun m : (A × D) × E ↦ S.indicator 1 m.1.2)) σ := by
        rw [hK]
    _ = MatrixMap.conj (K₂ ⊗ₖ 1) σ := by
        rw [MatrixMap.conj_mul, LinearMap.comp_apply, hσ.conj_diagonal_eq_self hd]

/-- An operator on `A` tensored with a basis state in `S` is supported on `S`. -/
theorem querySupportedOn_kronecker_single {S : Set D} (ρ : Matrix A A ℂ) {d : D} (hd : d ∈ S) :
    QuerySupportedOn (fun m : A × D ↦ m.2) S (ρ ⊗ₖ Matrix.single d d (1 : ℂ)) := by
  intro p p' hp
  rw [kroneckerMap_apply] at hp
  have h := right_ne_zero_of_mul hp
  rw [Matrix.single_apply] at h
  split_ifs at h with he
  · exact ⟨show p.2 ∈ S from he.1 ▸ hd, show p'.2 ∈ S from he.2 ▸ hd⟩
  · exact absurd rfl h

/-- Support on `S` read on the second factor passes to amplifications on the first factor. -/
theorem QuerySupportedOn.amplify_second {S : Set D} {ρ : Matrix (A × D) (A × D) ℂ}
    (h : QuerySupportedOn (fun m : A × D ↦ m.2) S ρ) (Φ : MatrixMap A B) :
    QuerySupportedOn (fun m : B × D ↦ m.2) S (Φ.amplify D ρ) :=
  QuerySupportedOn.amplify_snd (q := fun d : D ↦ d) h Φ

end projector

/-! ## The sponge ports commute with the projectors on the table cells -/

section sponge

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity]

/-- A compressed table oracle whose table does not look at `cell` commutes with every operator
on `cell`. -/
theorem compressedBlock_mul_spongeCellOp_comm {Cell Value : Type} [Fintype Cell]
    [DecidableEq Cell] [Fintype Value] [DecidableEq Value] [AddCommGroup Value]
    (read : SpongeDatabaseRegister Rate Capacity → Cell → Value)
    (cell : SpongeCell Rate Capacity) (M : Matrix (Option cell.Value) (Option cell.Value) ℂ)
    (hread : ∀ D D' : SpongeDatabaseRegister Rate Capacity,
      (∀ cell' ≠ cell, D.cell cell' = D'.cell cell') → read D = read D') :
    ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressSpongeDatabases Rate Capacity) *
        tableOracle read *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressSpongeDatabases Rate Capacity) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ spongeCellOp cell M) =
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ spongeCellOp cell M) *
        (((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressSpongeDatabases Rate Capacity) *
          tableOracle read *
          ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
            compressSpongeDatabases Rate Capacity)) := by
  set A := (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressSpongeDatabases Rate Capacity
    with hA
  set T := tableOracle read with hT
  set Q := (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ spongeCellOp cell M with hQ
  set Q' := (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
    spongeCellOp cell (cellCompress cell.Value * M * cellCompress cell.Value) with hQ'
  have hcomm : ∀ N : Matrix (Option cell.Value) (Option cell.Value) ℂ,
      T * ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ spongeCellOp cell N) =
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ spongeCellOp cell N) * T :=
    fun N ↦ tableOracle_mul_one_kronecker_comm read fun D D' hDD' ↦
      hread D D' (spongeCellOp_apply_ne_zero hDD')
  have hAQ : A * Q = Q' * A := by
    rw [hA, hQ, hQ', ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      compressSpongeDatabases_mul_spongeCellOp]
  have hAQ' : A * Q' = Q * A := by
    rw [hA, hQ, hQ', ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      compressSpongeDatabases_mul_spongeCellOp_sandwich]
  calc A * T * A * Q = A * (T * (A * Q)) := by simp only [Matrix.mul_assoc]
    _ = A * (T * (Q' * A)) := by rw [hAQ]
    _ = A * ((Q' * T) * A) := by rw [← Matrix.mul_assoc T Q' A, hQ', hcomm]
    _ = (A * Q') * (T * A) := by simp only [Matrix.mul_assoc]
    _ = (Q * A) * (T * A) := by rw [hAQ']
    _ = Q * (A * T * A) := by simp only [Matrix.mul_assoc]

variable {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- A nonzero entry of a port of the hardwired runtime keeps the classical data. -/
theorem hardwiredPort_apply_ne_zero_classical {Cell Value : Type} [Fintype Cell]
    [DecidableEq Cell] [Fintype Value] [DecidableEq Value] [AddCommGroup Value]
    (read : HardwiredRegister Rate Capacity Memory → Cell → Value)
    {p p' : (Cell × Value) × HardwiredRegister Rate Capacity Memory}
    (h : hardwiredPort read p p' ≠ 0) : p.2.2 = p'.2.2 := by
  rw [hardwiredPort_eq_liftBlocks] at h
  simp only [liftBlocks, submatrix_apply, blockDiagonal_apply, hardwiredSplit,
    Equiv.prodAssoc_symm_apply] at h
  split_ifs at h with hb
  · exact hb
  · exact absurd rfl h

/-- A nonzero entry of a port of the hardwired runtime whose table does not look at the content
of `cell` keeps the content of `cell` empty. -/
theorem hardwiredPort_apply_ne_zero_cell {Cell Value : Type} [Fintype Cell]
    [DecidableEq Cell] [Fintype Value] [DecidableEq Value] [AddCommGroup Value]
    (read : HardwiredRegister Rate Capacity Memory → Cell → Value)
    (cell : SpongeCell Rate Capacity)
    (hread : ∀ (D D' : SpongeDatabaseRegister Rate Capacity)
      (b : HardwiredCells Rate Capacity × Memory),
      (∀ cell' ≠ cell, D.cell cell' = D'.cell cell') → read (D, b) = read (D', b))
    {p p' : (Cell × Value) × HardwiredRegister Rate Capacity Memory}
    (h : hardwiredPort read p p' ≠ 0) (hp' : p'.2.1.cell cell = none) :
    p.2.1.cell cell = none := by
  rw [hardwiredPort_eq_liftBlocks] at h
  simp only [liftBlocks, submatrix_apply, blockDiagonal_apply, hardwiredSplit,
    Equiv.prodAssoc_symm_apply] at h
  split_ifs at h with hb
  · have hP : (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
        spongeCellOp cell (cellProj cell.Value none) =
        diagonal fun m : (Cell × Value) × SpongeDatabaseRegister Rate Capacity ↦
          if m.2.cell cell = none then (1 : ℂ) else 0 := by
      rw [← diagonal_cell_eq_spongeCellOp, ← diagonal_one, diagonal_kronecker_diagonal]
      congr 1
      funext m
      simp
    have hc := compressedBlock_mul_spongeCellOp_comm (fun D ↦ read (D, p.2.2)) cell
      (cellProj cell.Value none) fun D D' hDD' ↦ hread D D' p.2.2 hDD'
    rw [hP] at hc
    have he := congrFun (congrFun hc (p.1, p.2.1)) (p'.1, p'.2.1)
    rw [mul_diagonal, diagonal_mul] at he
    simp only [hp', ite_true, mul_one] at he
    by_contra hne
    simp only [hne, ite_false, zero_mul] at he
    exact h he
  · exact absurd rfl h

end sponge

/-! ## The table support -/

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The recorded cells `W` lie under `table`: every recorded cell is a cell of `table` with its
table value, so that the view `hardwiredView W table` is `table`. -/
def UnderTable (table W : HardwiredCells Rate Capacity) : Prop :=
  ∀ cell, (W.cell cell).or (table.cell cell) = table.cell cell

theorem hardwiredView_eq_of_underTable {table W : HardwiredCells Rate Capacity}
    (h : UnderTable table W) : hardwiredView W table = table :=
  SpongeDatabaseRegister.ext_cell fun cell ↦ by rw [hardwiredView_cell]; exact h cell

variable (Memory) in
/-- **The table support**: the database content of every cell of `table` is empty, and the
recorded cells lie under `table`. -/
def TableSupport (table : HardwiredCells Rate Capacity) :
    Set (HardwiredRegister Rate Capacity Memory) :=
  {s | (∀ cell, (table.cell cell).isSome → s.1.cell cell = none) ∧ UnderTable table s.2.1}

/-- The initial state of the table runtime is in the table support. -/
theorem hybridStart_mem_tableSupport (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    ((Database.empty, Database.empty, Database.empty), emptyHardwiredCells Rate Capacity,
      memory₀) ∈ TableSupport Memory table :=
  ⟨fun cell _ ↦ by cases cell <;> rfl, fun cell ↦ by cases cell <;> rfl⟩

/-- The charge of a call: `1` for a program call of a cell outside `table` or of a table cell
with another value, `0` otherwise. -/
def tableCharge (table : HardwiredCells Rate Capacity) :
    (hardwiredSpec Rate Capacity Memory).Port → ℕ
  | .inl _ => 0
  | .inr (.programCapacityKeyIn block value) => if table.1 block = some value then 0 else 1
  | .inr (.programCapacityKeyOut rateMid value) => if table.2.1 rateMid = some value then 0 else 1
  | .inr (.programRateKey capacity value) => if table.2.2 capacity = some value then 0 else 1

/-- The read of a cell of `hardwired` beside the identity, as a one-cell operator, for the
three kinds of cells. -/
theorem cellRead_kronecker_eq_spongeCellOp (hardwired : HardwiredCells Rate Capacity) :
    (∀ (block : Rate) (outcome : Option Capacity),
      cellRead hardwired.1 block outcome ⊗ₖ
          (1 : Matrix (Database Rate Capacity × Database Capacity Rate) _ ℂ) =
        spongeCellOp (.capacityKeyIn block)
          (readCell Capacity (hardwired.cell (.capacityKeyIn block)) outcome)) ∧
    (∀ (rateMid : Rate) (outcome : Option Capacity),
      (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
          (cellRead hardwired.2.1 rateMid outcome ⊗ₖ
            (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ)) =
        spongeCellOp (.capacityKeyOut rateMid)
          (readCell Capacity (hardwired.cell (.capacityKeyOut rateMid)) outcome)) ∧
    (∀ (capacity : Capacity) (outcome : Option Rate),
      (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
          ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
            cellRead hardwired.2.2 capacity outcome) =
        spongeCellOp (.rateKey capacity)
          (readCell Rate (hardwired.cell (.rateKey capacity)) outcome)) :=
  ⟨fun block outcome ↦ by rw [cellRead_eq_oneCell]; rfl,
    fun rateMid outcome ↦ by rw [cellRead_eq_oneCell]; rfl,
    fun capacity outcome ↦ by rw [cellRead_eq_oneCell]; rfl⟩

/-- A read of a hardwired cell is a scalar: its nonzero entries are diagonal. -/
theorem spongeCellOp_readCell_apply_ne_zero_of_some {cell : SpongeCell Rate Capacity}
    {hardwired : Option cell.Value} {value : cell.Value} (hv : hardwired = some value)
    {outcome : Option cell.Value} {D D' : SpongeDatabaseRegister Rate Capacity}
    (h : spongeCellOp cell (readCell cell.Value hardwired outcome) D D' ≠ 0) : D = D' := by
  subst hv
  simp only [readCell] at h
  split_ifs at h
  · rw [spongeCellOp_one, Matrix.one_apply] at h
    split_ifs at h with he
    · exact he
    · exact absurd rfl h
  · rw [spongeCellOp_zero] at h
    exact absurd rfl h

/-- A nonzero entry of a read of a cell of the view keeps the content of every table cell
empty. -/
theorem spongeCellOp_readCell_view_apply_ne_zero (table W : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) (outcome : Option cell.Value)
    {D D' : SpongeDatabaseRegister Rate Capacity}
    (h : spongeCellOp cell
      (readCell cell.Value ((hardwiredView W table).cell cell) outcome) D D' ≠ 0)
    (hD' : ∀ cell', (table.cell cell').isSome → D'.cell cell' = none)
    (cell' : SpongeCell Rate Capacity) (hcell' : (table.cell cell').isSome) :
    D.cell cell' = none := by
  by_cases hc : cell' = cell
  · subst hc
    obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp hcell'
    have hsome : (hardwiredView W table).cell cell' = some ((W.cell cell').getD value) := by
      rw [hardwiredView_cell, hvalue, Option.or_some]
    rw [spongeCellOp_readCell_apply_ne_zero_of_some hsome h]
    exact hD' cell' hcell'
  · rw [spongeCellOp_apply_ne_zero h cell' hc]
    exact hD' cell' hcell'

/-! ## Every port keeps the table support -/

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- The table of a sponge port of the table runtime does not look at the content of a table
cell. -/
theorem tableSponge_read_congr (table : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) (hcell : (table.cell cell).isSome)
    (D D' : SpongeDatabaseRegister Rate Capacity) (b : HardwiredCells Rate Capacity × Memory)
    (hDD' : ∀ cell' ≠ cell, D.cell cell' = D'.cell cell') :
    (fun block ↦ ((hardwiredView b.1 table).1 block).getD (D.1.lookup block)) =
        (fun block ↦ ((hardwiredView b.1 table).1 block).getD (D'.1.lookup block)) ∧
      (fun rateMid ↦ ((hardwiredView b.1 table).2.1 rateMid).getD (D.2.1.lookup rateMid)) =
        (fun rateMid ↦ ((hardwiredView b.1 table).2.1 rateMid).getD (D'.2.1.lookup rateMid)) ∧
      (fun capacity ↦ ((hardwiredView b.1 table).2.2 capacity).getD (D.2.2.lookup capacity)) =
        (fun capacity ↦ ((hardwiredView b.1 table).2.2 capacity).getD
          (D'.2.2.lookup capacity)) := by
  obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp hcell
  refine ⟨funext fun block ↦ ?_, funext fun rateMid ↦ ?_, funext fun capacity ↦ ?_⟩
  · by_cases hc : SpongeCell.capacityKeyIn block = cell
    · subst hc
      show ((b.1.1 block).or (table.1 block)).getD _ = ((b.1.1 block).or (table.1 block)).getD _
      rw [show table.1 block = some value from hvalue, Option.or_some, Option.getD_some,
        Option.getD_some]
    · show ((hardwiredView b.1 table).1 block).getD ((D.1 block).getD 0) =
        ((hardwiredView b.1 table).1 block).getD ((D'.1 block).getD 0)
      rw [show D.1 block = D'.1 block from hDD' (.capacityKeyIn block) hc]
  · by_cases hc : SpongeCell.capacityKeyOut rateMid = cell
    · subst hc
      show ((b.1.2.1 rateMid).or (table.2.1 rateMid)).getD _ =
        ((b.1.2.1 rateMid).or (table.2.1 rateMid)).getD _
      rw [show table.2.1 rateMid = some value from hvalue, Option.or_some, Option.getD_some,
        Option.getD_some]
    · show ((hardwiredView b.1 table).2.1 rateMid).getD ((D.2.1 rateMid).getD 0) =
        ((hardwiredView b.1 table).2.1 rateMid).getD ((D'.2.1 rateMid).getD 0)
      rw [show D.2.1 rateMid = D'.2.1 rateMid from hDD' (.capacityKeyOut rateMid) hc]
  · by_cases hc : SpongeCell.rateKey capacity = cell
    · subst hc
      show ((b.1.2.2 capacity).or (table.2.2 capacity)).getD _ =
        ((b.1.2.2 capacity).or (table.2.2 capacity)).getD _
      rw [show table.2.2 capacity = some value from hvalue, Option.or_some, Option.getD_some,
        Option.getD_some]
    · show ((hardwiredView b.1 table).2.2 capacity).getD ((D.2.2 capacity).getD 0) =
        ((hardwiredView b.1 table).2.2 capacity).getD ((D'.2.2 capacity).getD 0)
      rw [show D.2.2 capacity = D'.2.2 capacity from hDD' (.rateKey capacity) hc]

/-- A nonzero entry of a sponge port of the table runtime keeps the table support. -/
theorem tableSponge_U_apply_ne_zero (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : SpongeKeyPort)
    {p p' : spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory}
    (h : (tableSponge Rate Capacity table memory₀).U port p p' ≠ 0)
    (hp' : p'.2 ∈ TableSupport Memory table) : p.2 ∈ TableSupport Memory table := by
  cases port with
  | capacityKeyIn =>
    change hardwiredPort _ p p' ≠ 0 at h
    refine ⟨fun cell hcell ↦ hardwiredPort_apply_ne_zero_cell _ cell
      (fun D D' b hDD' ↦ (tableSponge_read_congr table cell hcell D D' b hDD').1) h
      (hp'.1 cell hcell), ?_⟩
    rw [congrArg Prod.fst (hardwiredPort_apply_ne_zero_classical _ h)]
    exact hp'.2
  | capacityKeyOut =>
    change hardwiredPort _ p p' ≠ 0 at h
    refine ⟨fun cell hcell ↦ hardwiredPort_apply_ne_zero_cell _ cell
      (fun D D' b hDD' ↦ (tableSponge_read_congr table cell hcell D D' b hDD').2.1) h
      (hp'.1 cell hcell), ?_⟩
    rw [congrArg Prod.fst (hardwiredPort_apply_ne_zero_classical _ h)]
    exact hp'.2
  | rateKey =>
    change hardwiredPort _ p p' ≠ 0 at h
    refine ⟨fun cell hcell ↦ hardwiredPort_apply_ne_zero_cell _ cell
      (fun D D' b hDD' ↦ (tableSponge_read_congr table cell hcell D D' b hDD').2.2) h
      (hp'.1 cell hcell), ?_⟩
    rw [congrArg Prod.fst (hardwiredPort_apply_ne_zero_classical _ h)]
    exact hp'.2

/-- A nonzero entry of a read port of the table runtime keeps the table support. -/
theorem tableReadPortKraus_apply_ne_zero (table : HardwiredCells Rate Capacity)
    (port : ReadPort Rate Capacity Memory) (r : port.Result)
    {p p' : Unit × HardwiredRegister Rate Capacity Memory}
    (h : tableReadPortKraus table port r p p' ≠ 0) (hp' : p'.2 ∈ TableSupport Memory table) :
    p.2 ∈ TableSupport Memory table := by
  obtain ⟨h₁, h₂, h₃⟩ := cellRead_kronecker_eq_spongeCellOp (hardwiredView p'.2.2.1 table)
  cases port with
  | readCapacityKeyIn block update =>
    simp only [tableReadPortKraus, tableReadKrausCapacityKeyIn, classicalKraus] at h
    rw [kroneckerMap_apply, of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · rw [h₁] at h'
      refine ⟨spongeCellOp_readCell_view_apply_ne_zero table _ _ _ h' hp'.1, ?_⟩
      rw [hacc.2]
      exact hp'.2
    · exact absurd rfl h'
  | readCapacityKeyOut rateMid update =>
    simp only [tableReadPortKraus, tableReadKrausCapacityKeyOut, classicalKraus] at h
    rw [kroneckerMap_apply, of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · rw [h₂] at h'
      refine ⟨spongeCellOp_readCell_view_apply_ne_zero table _ _ _ h' hp'.1, ?_⟩
      rw [hacc.2]
      exact hp'.2
    · exact absurd rfl h'
  | readRateKey capacity update =>
    simp only [tableReadPortKraus, tableReadKrausRateKey, classicalKraus] at h
    rw [kroneckerMap_apply, of_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc
    · rw [h₃] at h'
      refine ⟨spongeCellOp_readCell_view_apply_ne_zero table _ _ _ h' hp'.1, ?_⟩
      rw [hacc.2]
      exact hp'.2
    · exact absurd rfl h'

/-- Recording a table value keeps the recorded cells under the table. -/
theorem underTable_update (table : HardwiredCells Rate Capacity) {W : HardwiredCells Rate Capacity}
    (hW : UnderTable table W) (cell : SpongeCell Rate Capacity) (value : cell.Value)
    (hvalue : table.cell cell = some value) : UnderTable table (W.setCell cell (some value)) := by
  intro cell'
  by_cases hc : cell' = cell
  · subst hc
    rw [SpongeDatabaseRegister.cell_setCell_self, hvalue, Option.some_or]
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne W hc]
    exact hW cell'

/-- Emptying a cell keeps the content of every table cell empty. -/
theorem cell_update_none {table : HardwiredCells Rate Capacity}
    {D : SpongeDatabaseRegister Rate Capacity}
    (hD : ∀ cell, (table.cell cell).isSome → D.cell cell = none)
    (cell : SpongeCell Rate Capacity) (cell' : SpongeCell Rate Capacity)
    (hcell' : (table.cell cell').isSome) : (D.setCell cell none).cell cell' = none := by
  by_cases hc : cell' = cell
  · subst hc
    exact SpongeDatabaseRegister.cell_setCell_self D cell' none
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne D hc]
    exact hD cell' hcell'

/-- A nonzero entry of an allowed program port of the table runtime keeps the table support. -/
theorem programPortKraus_apply_ne_zero (table : HardwiredCells Rate Capacity)
    (port : ProgramPort Rate Capacity)
    (hport : tableCharge table (Memory := Memory) (.inr port) = 0)
    (r : port.Result) {p p' : Unit × HardwiredRegister Rate Capacity Memory}
    (h : programPortKraus port r p p' ≠ 0) (hp' : p'.2 ∈ TableSupport Memory table) :
    p.2 ∈ TableSupport Memory table := by
  cases port with
  | programCapacityKeyIn block value =>
    have hvalue : table.1 block = some value := by
      simp only [tableCharge] at hport
      split_ifs at hport with hv
      · exact hv
    simp only [programPortKraus, programKrausCapacityKeyIn, kroneckerMap_apply, classicalKraus,
      of_apply, cellDiscard, Matrix.one_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc hdisc hone
    · obtain ⟨hD, hD'⟩ := hdisc
      refine ⟨fun cell hcell ↦ ?_, ?_⟩
      · have hset : p.2.1 = p'.2.1.setCell (.capacityKeyIn block) none :=
          Prod.ext hD' hone
        rw [hset]
        exact cell_update_none hp'.1 _ cell hcell
      · rw [hacc.2]
        exact underTable_update table hp'.2 (.capacityKeyIn block) value hvalue
    all_goals simp at h'
  | programCapacityKeyOut rateMid value =>
    have hvalue : table.2.1 rateMid = some value := by
      simp only [tableCharge] at hport
      split_ifs at hport with hv
      · exact hv
    simp only [programPortKraus, programKrausCapacityKeyOut, kroneckerMap_apply, classicalKraus,
      of_apply, cellDiscard, Matrix.one_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc hone₁ hdisc hone₂
    · obtain ⟨hD, hD'⟩ := hdisc
      refine ⟨fun cell hcell ↦ ?_, ?_⟩
      · have hset : p.2.1 = p'.2.1.setCell (.capacityKeyOut rateMid) none :=
          Prod.ext hone₁ (Prod.ext hD' hone₂)
        rw [hset]
        exact cell_update_none hp'.1 _ cell hcell
      · rw [hacc.2]
        exact underTable_update table hp'.2 (.capacityKeyOut rateMid) value hvalue
    all_goals simp at h'
  | programRateKey capacity value =>
    have hvalue : table.2.2 capacity = some value := by
      simp only [tableCharge] at hport
      split_ifs at hport with hv
      · exact hv
    simp only [programPortKraus, programKrausRateKey, kroneckerMap_apply, classicalKraus,
      of_apply, cellDiscard, Matrix.one_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with hacc hone₁ hone₂ hdisc
    · obtain ⟨hD, hD'⟩ := hdisc
      refine ⟨fun cell hcell ↦ ?_, ?_⟩
      · have hset : p.2.1 = p'.2.1.setCell (.rateKey capacity) none :=
          Prod.ext hone₁ (Prod.ext hone₂ hD')
        rw [hset]
        exact cell_update_none hp'.1 _ cell hcell
      · rw [hacc.2]
        exact underTable_update table hp'.2 (.rateKey capacity) value hvalue
    all_goals simp at h'

/-- **A nonzero entry of an allowed port of the table runtime keeps the table support.** -/
theorem tableKraus_apply_ne_zero (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port) (hport : tableCharge table port = 0)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {p p' : (hardwiredSpec Rate Capacity Memory).In port × HardwiredRegister Rate Capacity Memory}
    (h : tableKraus Rate Capacity table memory₀ port r p p' ≠ 0)
    (hp' : p'.2 ∈ TableSupport Memory table) : p.2 ∈ TableSupport Memory table := by
  rcases port with (port | port) | port
  · exact tableSponge_U_apply_ne_zero table memory₀ port h hp'
  · exact tableReadPortKraus_apply_ne_zero table port r h hp'
  · exact programPortKraus_apply_ne_zero table port hport r h hp'

/-! ## The invariant along a run -/

/-- One allowed call of the table runtime keeps support on the table support, with any remainder
`E` carried along. -/
theorem querySupportedOn_queryStep_tableRuntime (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {A : QReg} (port : (hardwiredSpec Rate Capacity Memory).Port)
    (hport : tableCharge table port = 0) (E : QReg)
    (ℓ : A ≃ (hardwiredSpec Rate Capacity Memory).In port × E)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {ρ : Matrix (A × HardwiredRegister Rate Capacity Memory)
      (A × HardwiredRegister Rate Capacity Memory) ℂ}
    (h : QuerySupportedOn (fun m : A × HardwiredRegister Rate Capacity Memory ↦ m.2)
      (TableSupport Memory table) ρ) :
    QuerySupportedOn
      (fun m : ((hardwiredSpec Rate Capacity Memory).Out port × E) ×
        HardwiredRegister Rate Capacity Memory ↦ m.2) (TableSupport Memory table)
      (((tableRuntime Rate Capacity table memory₀).queryStep port E ℓ).branch r ρ) := by
  rw [QuantumRuntime.queryStep_branch_apply, DSubInstrument.branch_frame_apply]
  have h₁ := (h.branch_relabel (QuantumRuntime.queryEquivIn ℓ
    (HardwiredRegister Rate Capacity Memory))).imp
    (q' := fun m : ((hardwiredSpec Rate Capacity Memory).In port ×
      HardwiredRegister Rate Capacity Memory) × E ↦ m.1.2) (S' := TableSupport Memory table)
    fun m hm ↦ by
      obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivIn ℓ
        (HardwiredRegister Rate Capacity Memory)).surjective m
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm
  have h₂ := QuerySupportedOn.amplify_fst
    (q := fun m : (hardwiredSpec Rate Capacity Memory).In port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
    (q' := fun m : (hardwiredSpec Rate Capacity Memory).Out port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2)
    (Φ := ((tableRuntime Rate Capacity table memory₀).step port).branch r)
    (fun σ hσ ↦ by
      rw [tableRuntime_branch]
      exact hσ.conj fun p p' hK hp' ↦ tableKraus_apply_ne_zero table memory₀ port hport r hK hp')
    h₁
  refine (h₂.branch_relabel (QuantumRuntime.queryEquivOut _ _ E)).imp fun m hm ↦ ?_
  obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivOut _ _ E).surjective m
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm

variable {L : LocalSig.{u, v}} {W : QReg → Type w}

/-- **The invariant at the calls.** Every call of a program of budget `0` under `tableCharge`,
run against the table runtime from an operator supported on the table support, is an allowed
port and receives an operator supported on the table support. -/
theorem forallQueries_tableRuntime (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (I : L.Interp) {A : QReg} {x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A}
    (hx : IFreeM.IsChargeBound x (portCharge (tableCharge table)) 0)
    {ρ : Matrix (A × HardwiredRegister Rate Capacity Memory)
      (A × HardwiredRegister Rate Capacity Memory) ℂ}
    (hρ : QuerySupportedOn (fun m : A × HardwiredRegister Rate Capacity Memory ↦ m.2)
      (TableSupport Memory table) ρ) :
    (tableRuntime Rate Capacity table memory₀).ForallQueries I
      (fun port E σ ↦ tableCharge table port = 0 ∧
        QuerySupportedOn (fun m : ((hardwiredSpec Rate Capacity Memory).In port ×
          HardwiredRegister Rate Capacity Memory) × E ↦ m.1.2) (TableSupport Memory table) σ)
      x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ _ => trivial
  | primBind _ o k ih =>
    rw [isChargeBound_portCharge_primBind_iff] at hx
    exact fun b ↦ ih b (hx b) (QuerySupportedOn.amplify_second hρ ((I o).branch b))
  | queryBind _ port E ℓ k ih =>
    obtain ⟨hport, hk⟩ := (isChargeBound_portCharge_queryBind_iff _ port E ℓ k _).mp hx
    have hport' : tableCharge table port = 0 := Nat.le_zero.mp hport
    refine ⟨⟨hport', (hρ.branch_relabel _).imp fun m hm ↦ ?_⟩, fun r ↦ ih r
      (by simpa [hport'] using hk r)
      (querySupportedOn_queryStep_tableRuntime table memory₀ port hport' E ℓ r hρ)⟩
    obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivIn ℓ
      (HardwiredRegister Rate Capacity Memory)).surjective m
    rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm

/-! ## The two runtimes agree on the table support -/

/-- The sponge ports of the two runtimes agree after the projector on the table support. -/
theorem tableSponge_U_mul_supportProjector (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort) :
    (tableSponge Rate Capacity table memory₀).U port *
        diagonal (fun m : spongeKeyRegister Rate Capacity port ×
          HardwiredRegister Rate Capacity Memory ↦ (TableSupport Memory table).indicator 1 m.2) =
      (fixedTableSponge Rate Capacity table memory₀).U port *
        diagonal (fun m : spongeKeyRegister Rate Capacity port ×
          HardwiredRegister Rate Capacity Memory ↦
            (TableSupport Memory table).indicator 1 m.2) := by
  have key : ∀ {Cell Value : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value]
      [DecidableEq Value] [AddCommGroup Value]
      (read₁ read₂ : HardwiredRegister Rate Capacity Memory → Cell → Value),
      (∀ (D : SpongeDatabaseRegister Rate Capacity) (b : HardwiredCells Rate Capacity × Memory),
        UnderTable table b.1 → read₁ (D, b) = read₂ (D, b)) →
      hardwiredPort read₁ * diagonal (fun m : (Cell × Value) ×
          HardwiredRegister Rate Capacity Memory ↦ (TableSupport Memory table).indicator 1 m.2) =
        hardwiredPort read₂ * diagonal (fun m : (Cell × Value) ×
          HardwiredRegister Rate Capacity Memory ↦
            (TableSupport Memory table).indicator 1 m.2) := by
    intro Cell Value _ _ _ _ _ read₁ read₂ hread
    ext p p'
    rw [mul_diagonal, mul_diagonal]
    by_cases hp' : p'.2 ∈ TableSupport Memory table
    · rw [Set.indicator_of_mem hp', Pi.one_apply, mul_one, mul_one, hardwiredPort_eq_liftBlocks,
        hardwiredPort_eq_liftBlocks]
      simp only [liftBlocks, submatrix_apply, blockDiagonal_apply, hardwiredSplit,
        Equiv.prodAssoc_symm_apply]
      split_ifs with hb
      · rw [hb]
        have hfun : (fun D ↦ read₁ (D, p'.2.2)) = fun D ↦ read₂ (D, p'.2.2) :=
          funext fun D ↦ hread D p'.2.2 hp'.2
        rw [hfun]
      · rfl
    · rw [Set.indicator_of_notMem hp', mul_zero, mul_zero]
  cases port with
  | capacityKeyIn =>
    exact key _ _ fun D b hb ↦ by rw [hardwiredView_eq_of_underTable hb]
  | capacityKeyOut =>
    exact key _ _ fun D b hb ↦ by rw [hardwiredView_eq_of_underTable hb]
  | rateKey =>
    exact key _ _ fun D b hb ↦ by rw [hardwiredView_eq_of_underTable hb]

/-- The read ports of the two runtimes agree after the projector on the table support. -/
theorem tableReadPortKraus_mul_supportProjector (table : HardwiredCells Rate Capacity)
    (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    tableReadPortKraus table port r *
        diagonal (fun m : Unit × HardwiredRegister Rate Capacity Memory ↦
          (TableSupport Memory table).indicator 1 m.2) =
      fixedTableReadPortKraus table port r *
        diagonal (fun m : Unit × HardwiredRegister Rate Capacity Memory ↦
          (TableSupport Memory table).indicator 1 m.2) := by
  ext p p'
  rw [mul_diagonal, mul_diagonal]
  by_cases hp' : p'.2 ∈ TableSupport Memory table
  · rw [Set.indicator_of_mem hp', Pi.one_apply, mul_one, mul_one]
    cases port with
    | readCapacityKeyIn block update =>
      simp only [tableReadPortKraus, fixedTableReadPortKraus, tableReadKrausCapacityKeyIn,
        fixedTableReadKrausCapacityKeyIn, kroneckerMap_apply, classicalKraus, of_apply,
        hardwiredView_eq_of_underTable hp'.2]
    | readCapacityKeyOut rateMid update =>
      simp only [tableReadPortKraus, fixedTableReadPortKraus, tableReadKrausCapacityKeyOut,
        fixedTableReadKrausCapacityKeyOut, kroneckerMap_apply, classicalKraus, of_apply,
        hardwiredView_eq_of_underTable hp'.2]
    | readRateKey capacity update =>
      simp only [tableReadPortKraus, fixedTableReadPortKraus, tableReadKrausRateKey,
        fixedTableReadKrausRateKey, kroneckerMap_apply, classicalKraus, of_apply,
        hardwiredView_eq_of_underTable hp'.2]
  · rw [Set.indicator_of_notMem hp', mul_zero, mul_zero]

/-- Discarding the content of an empty cell is the identity under the outcome `none`. -/
theorem cellDiscard_apply_of_none {Cell Value : Type} [Fintype Cell] [DecidableEq Cell]
    [Fintype Value] [DecidableEq Value] (cell : Cell)
    (outcome : Option Value) {D D' : Database Cell Value} (hD : D cell = none) :
    cellDiscard cell outcome D' D = if outcome = none ∧ D' = D then 1 else 0 := by
  show (Matrix.of fun D' D ↦ if D cell = outcome ∧ D' = Function.update D cell none then (1 : ℂ)
    else 0) D' D = _
  rw [of_apply, hD]
  have hup : Function.update D cell none = D := by
    conv_lhs => rw [← hD]
    exact Function.update_eq_self cell D
  rw [hup]
  exact if_congr (and_congr eq_comm Iff.rfl) rfl rfl

/-- The allowed program ports of the two runtimes agree after the projector on the table
support. -/
theorem programPortKraus_mul_supportProjector (table : HardwiredCells Rate Capacity)
    (port : ProgramPort Rate Capacity)
    (hport : tableCharge table (Memory := Memory) (.inr port) = 0)
    (r : port.Result) :
    programPortKraus port r *
        diagonal (fun m : Unit × HardwiredRegister Rate Capacity Memory ↦
          (TableSupport Memory table).indicator 1 m.2) =
      recordPortKraus (SpongeDatabaseRegister Rate Capacity) port r *
        diagonal (fun m : Unit × HardwiredRegister Rate Capacity Memory ↦
          (TableSupport Memory table).indicator 1 m.2) := by
  ext p p'
  rw [mul_diagonal, mul_diagonal]
  by_cases hp' : p'.2 ∈ TableSupport Memory table
  · rw [Set.indicator_of_mem hp', Pi.one_apply, mul_one, mul_one]
    cases port with
    | programCapacityKeyIn block value =>
      have hnone : p'.2.1.1 block = none := hp'.1 (.capacityKeyIn block) (by
        simp only [tableCharge] at hport
        split_ifs at hport with hv
        · show (table.1 block).isSome = true
          rw [hv, Option.isSome_some])
      simp only [programPortKraus, programKrausCapacityKeyIn, recordPortKraus, recordMove,
        classicalMove, programTest, programMove, updateCapacityKeyIn, kroneckerMap_apply,
        classicalKraus, of_apply, cellDiscard_apply_of_none block r.1 hnone, Matrix.one_apply,
        decide_eq_true_eq, Prod.ext_iff]
      by_cases hr : r.1 = none <;> by_cases hacc : p'.2.2.1.1 block = r.2 <;>
        by_cases h₁ : p.2.1.1 = p'.2.1.1 <;> by_cases h₂ : p.2.1.2.1 = p'.2.1.2.1 <;>
        by_cases h₃ : p.2.1.2.2 = p'.2.1.2.2 <;> simp [hr, hacc, h₁, h₂, h₃]
    | programCapacityKeyOut rateMid value =>
      have hnone : p'.2.1.2.1 rateMid = none := hp'.1 (.capacityKeyOut rateMid) (by
        simp only [tableCharge] at hport
        split_ifs at hport with hv
        · show (table.2.1 rateMid).isSome = true
          rw [hv, Option.isSome_some])
      simp only [programPortKraus, programKrausCapacityKeyOut, recordPortKraus, recordMove,
        classicalMove, programTest, programMove, updateCapacityKeyOut, kroneckerMap_apply,
        classicalKraus, of_apply, cellDiscard_apply_of_none rateMid r.1 hnone, Matrix.one_apply,
        decide_eq_true_eq, Prod.ext_iff]
      by_cases hr : r.1 = none <;> by_cases hacc : p'.2.2.1.2.1 rateMid = r.2 <;>
        by_cases h₁ : p.2.1.1 = p'.2.1.1 <;> by_cases h₂ : p.2.1.2.1 = p'.2.1.2.1 <;>
        by_cases h₃ : p.2.1.2.2 = p'.2.1.2.2 <;> simp [hr, hacc, h₁, h₂, h₃]
    | programRateKey capacity value =>
      have hnone : p'.2.1.2.2 capacity = none := hp'.1 (.rateKey capacity) (by
        simp only [tableCharge] at hport
        split_ifs at hport with hv
        · show (table.2.2 capacity).isSome = true
          rw [hv, Option.isSome_some])
      simp only [programPortKraus, programKrausRateKey, recordPortKraus, recordMove,
        classicalMove, programTest, programMove, updateRateKey, kroneckerMap_apply,
        classicalKraus, of_apply, cellDiscard_apply_of_none capacity r.1 hnone, Matrix.one_apply,
        decide_eq_true_eq, Prod.ext_iff]
      by_cases hr : r.1 = none <;> by_cases hacc : p'.2.2.1.2.2 capacity = r.2 <;>
        by_cases h₁ : p.2.1.1 = p'.2.1.1 <;> by_cases h₂ : p.2.1.2.1 = p'.2.1.2.1 <;>
        by_cases h₃ : p.2.1.2.2 = p'.2.1.2.2 <;> simp [hr, hacc, h₁, h₂, h₃]
  · rw [Set.indicator_of_notMem hp', mul_zero, mul_zero]

/-- **The Kraus operators of the two runtimes agree after the projector on the table support**
at every allowed port. -/
theorem tableKraus_mul_supportProjector (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (hport : tableCharge table port = 0) (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    tableKraus Rate Capacity table memory₀ port r *
        diagonal (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
          HardwiredRegister Rate Capacity Memory ↦ (TableSupport Memory table).indicator 1 m.2) =
      fixedTableKraus Rate Capacity table memory₀ port r *
        diagonal (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
          HardwiredRegister Rate Capacity Memory ↦
            (TableSupport Memory table).indicator 1 m.2) := by
  rcases port with (port | port) | port
  · exact tableSponge_U_mul_supportProjector table memory₀ port
  · exact tableReadPortKraus_mul_supportProjector table port r
  · exact programPortKraus_mul_supportProjector table port hport r

/-! ## The law -/

/-- **The joint post-states agree.** A program of budget `0` under `tableCharge` runs to the
same joint post-states against the table runtime and against the fixed-table runtime. -/
theorem jointPost_tableRuntime_eq_fixedTable (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (I : L.Interp) {A : QReg}
    {x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A}
    (hx : IFreeM.IsChargeBound x (portCharge (tableCharge table)) 0) (ρ : SubState A)
    (p : Σ u, W u) :
    (tableRuntime Rate Capacity table memory₀).jointPost I x ρ p =
      (fixedTableRuntime Rate Capacity table memory₀).jointPost I x ρ p := by
  refine QuantumRuntime.jointPost_eq_of_forallQueries I (fun port E σ hσ r ↦ ?_)
    (forallQueries_tableRuntime table memory₀ I hx ?_) p
  · change (((tableRuntime Rate Capacity table memory₀).step port).branch r).amplify E.carrier σ =
      (((fixedTableRuntime Rate Capacity table memory₀).step port).branch r).amplify E.carrier σ
    rw [tableRuntime_branch, fixedTableRuntime_branch]
    exact amplify_conj_eq_of_mul_diagonal (TableSupport Memory table)
      (tableKraus_mul_supportProjector table memory₀ port hσ.1 r) hσ.2
  · rw [SubState.matrix_prod]
    exact querySupportedOn_kronecker_single ρ.matrix (hybridStart_mem_tableSupport table memory₀)

/-- **The laws agree.** A program of budget `0` under `tableCharge` has the same observed law
against the table runtime and against the fixed-table runtime. -/
theorem evalDistMap_tableRuntime_eq_fixedTable (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (I : L.Interp) {A : QReg}
    {x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A}
    (hx : IFreeM.IsChargeBound x (portCharge (tableCharge table)) 0) (ρ : SubState A)
    {γ : Type*} [MeasurableSpace γ] (f : (Σ u, W u) → γ) :
    (tableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f =
      (fixedTableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f := by
  simp only [QuantumRuntime.evalDistMap, jointPost_tableRuntime_eq_fixedTable table memory₀ I hx ρ]

/-- **The table runtime is the average over the keys consistent with the table.** A program of
budget `0` under `tableCharge` has, against the table runtime, the law of the uniform mixture of
the fixed-keys runtimes of the keys consistent with `table`. -/
theorem evalDistMap_tableRuntime_eq_average_consistent (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (I : L.Interp) {A : QReg}
    {x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A}
    (hx : IFreeM.IsChargeBound x (portCharge (tableCharge table)) 0) (ρ : SubState A)
    {γ : Type*} [MeasurableSpace γ] (f : (Σ u, W u) → γ) :
    (tableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f =
      ∑ triple ∈ Finset.univ.filter (ConsistentWith table),
        ((Finset.univ.filter (ConsistentWith table)).card : ℝ≥0∞)⁻¹ •
          (fixedKeysRuntime (SpongeKeys.equivProd.symm triple) memory₀).evalDistMap I x ρ f := by
  rw [evalDistMap_tableRuntime_eq_fixedTable table memory₀ I hx ρ f,
    evalDistMap_fixedTableRuntime_eq_average_consistent]

end leanSphincs.Quantum
