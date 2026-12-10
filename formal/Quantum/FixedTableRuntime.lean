module

public import Quantum.HardwiredAverage
public import Quantum.HiddenHybrid
public import Quantum.CellOperators
public import Quantum.FixedKeysGame

@[expose] public section

/-!
# The fixed-table runtime is the average over keys consistent with the table

Slice S7 of `quantum-security/qrpm-design.md` (§3.3, §3.8), part 4: the table runtime
(`tableRuntime`, `Quantum/HiddenHybrid.lean`) hardwires every cell of a table `table` from the
start, but its program ports still measure and discard the database content of the programmed
cell, and its sponge and read ports read the programmed cells `W` of the register before `table`.
Along a run that only programs cells of `table` with their table values, the database content of
the table cells stays empty and `W` stays inside `table`, so neither matters. This file defines
the runtime that makes this explicit and computes its law.

* **The fixed-table runtime** (`fixedTableRuntime table memory₀`): the sponge ports are the
  hardwired ports of `table` over the databases (`fixedTableSponge`), the read ports read
  `table` over the databases (`fixedTableReadPortKraus`), and the program ports only record the
  programmed cell in `W` (`recordPortKraus`), under the outcome that reports no database content
  and the old recorded value. It ignores `W` except for recording.
* **The purified table runtime** (`purifiedTableRuntime table memory₀`): the same with the
  databases replaced by a key register holding a uniform key triple, read through
  `overwriteKeys table`: the purified oracle of the overwritten keys
  (`spongePurifiedOverwritten`, `Quantum/HardwiredAverage.lean`) beside the classical register.
* Tabulating and compressing the key register (`tabulateKeys ⊗ 1`) intertwines the purified
  table runtime with the fixed-table runtime (`fixedTableRuntime_step_tabulate`), and the rows
  `⟨triple| ⊗ 1` of the key register intertwine the purified table runtime with the fixed-keys
  runtime of `overwriteKeys table triple` (`fixedKeysRuntime_step_rowB`,
  `Quantum/FixedKeysGame.lean`). By the mixture form of row intertwiners
  (`evalDistMap_eq_sum_of_rows`), every program over the hardwired signature has, against the
  fixed-table runtime, the law of the uniform mixture of the fixed-keys runtimes of the keys
  consistent with `table` (`evalDistMap_fixedTableRuntime_eq_average_consistent`).

The comparison of the table runtime with the fixed-table runtime along runs that only program
table cells with their table values is the next part. No security theorem is proved in this
file.
-/

open Matrix
open scoped Kronecker ENNReal NNReal

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Operators acting beside an inner register -/

section extendRight

variable {I I' I'' D T U B : Type} [Fintype I] [Fintype I'] [Fintype I''] [Fintype D] [Fintype T]
  [Fintype U] [Fintype B] [DecidableEq I] [DecidableEq I'] [DecidableEq I''] [DecidableEq D]
  [DecidableEq T] [DecidableEq U] [DecidableEq B]

variable (B) in
/-- The operator `X` on `I × D`, extended by the identity on a register `B` placed inside the
second factor: `X ⊗ 1` regrouped from `(I × D) × B` to `I × (D × B)`. -/
def extendRight (X : Matrix (I × D) (I' × T) ℂ) : Matrix (I × (D × B)) (I' × (T × B)) ℂ :=
  (X ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc I D B).symm (Equiv.prodAssoc I' T B).symm

theorem extendRight_apply (X : Matrix (I × D) (I' × T) ℂ) (i : I) (d : D) (b : B) (i' : I')
    (t : T) (b' : B) :
    extendRight B X (i, (d, b)) (i', (t, b')) = if b = b' then X (i, d) (i', t) else 0 := by
  simp only [extendRight, submatrix_apply, Equiv.prodAssoc_symm_apply, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]

theorem extendRight_mul (X : Matrix (I × D) (I' × T) ℂ) (Y : Matrix (I' × T) (I'' × U) ℂ) :
    extendRight B X * extendRight B Y = extendRight B (X * Y) := by
  simp only [extendRight]
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

theorem conjTranspose_extendRight (X : Matrix (I × D) (I' × T) ℂ) :
    (extendRight B X)ᴴ = extendRight B Xᴴ := by
  simp only [extendRight, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

theorem extendRight_one : extendRight B (1 : Matrix (I × D) (I × D) ℂ) = 1 := by
  rw [extendRight, one_kronecker_one, submatrix_one_equiv]

/-- An operator on the inner register alone, extended, is `1 ⊗ (V ⊗ 1)`. -/
theorem extendRight_one_kronecker (V : Matrix D T ℂ) :
    extendRight B ((1 : Matrix I I ℂ) ⊗ₖ V) =
      (1 : Matrix I I ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix B B ℂ)) := by
  ext ⟨i, d, b⟩ ⟨i', t, b'⟩
  rw [extendRight_apply]
  simp only [kroneckerMap_apply, Matrix.one_apply]
  by_cases hb : b = b' <;> by_cases hi : i = i' <;> simp [hb, hi]

theorem extendRight_mem_unitaryGroup {X : Matrix (I × D) (I × D) ℂ}
    (hX : X ∈ unitaryGroup (I × D) ℂ) : extendRight B X ∈ unitaryGroup (I × (D × B)) ℂ := by
  rw [mem_unitaryGroup_iff'] at hX ⊢
  rw [star_eq_conjTranspose, conjTranspose_extendRight, extendRight_mul, ← star_eq_conjTranspose]
  exact (congrArg (extendRight B) hX).trans extendRight_one

/-- Lifting the same block to every classical datum is the extension. -/
theorem liftBlocks_const (X : Matrix (I × D) (I × D) ℂ) :
    liftBlocks (Equiv.prodAssoc I D B).symm (fun _ : B ↦ X) = extendRight B X := by
  ext ⟨i, d, b⟩ ⟨i', d', b'⟩
  rw [extendRight_apply]
  simp only [liftBlocks, submatrix_apply, Equiv.prodAssoc_symm_apply, blockDiagonal_apply]

end extendRight

/-! ## Classical moves -/

section classicalMove

variable {QuantumPart ClassicalPart T B : Type} [Fintype QuantumPart] [DecidableEq QuantumPart]
  [Fintype ClassicalPart] [DecidableEq ClassicalPart] [Fintype T] [DecidableEq T] [Fintype B]
  [DecidableEq B]

/-- The partial permutation `|move b⟩⟨b|` of the classical register on the states `b` accepted
by `accepts`. -/
def classicalMove (accepts : ClassicalPart → Prop) [DecidablePred accepts]
    (move : ClassicalPart → ClassicalPart) : Matrix ClassicalPart ClassicalPart ℂ :=
  Matrix.of fun b' b ↦ if accepts b ∧ b' = move b then 1 else 0

/-- A classical Kraus operator whose quantum part does not depend on the classical state is the
quantum part beside the classical move. -/
theorem classicalKraus_const (accepts : ClassicalPart → Prop) [DecidablePred accepts]
    (move : ClassicalPart → ClassicalPart) (K : Matrix QuantumPart QuantumPart ℂ) :
    classicalKraus accepts move (fun _ ↦ K) = K ⊗ₖ classicalMove accepts move := by
  ext ⟨q', b'⟩ ⟨q, b⟩
  rw [classicalKraus_apply, kroneckerMap_apply, classicalMove, of_apply]
  split_ifs <;> simp

/-- A complete family of classical steps has complete classical moves. -/
theorem sum_conjTranspose_classicalMove_mul_self {ι : Type} [Fintype ι]
    (accepts : ι → ClassicalPart → Prop) [∀ r, DecidablePred (accepts r)]
    (move : ι → ClassicalPart → ClassicalPart)
    (h : ∑ r, (classicalStep (accepts r) (move r))ᴴ * classicalStep (accepts r) (move r) = 1) :
    ∑ r, (classicalMove (accepts r) (move r))ᴴ * classicalMove (accepts r) (move r) = 1 := by
  simp only [classicalStep, classicalKraus_const, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, sum_kronecker_right] at h
  ext b b'
  have := congrFun (congrFun h ((), b)) ((), b')
  simpa [kroneckerMap_apply, Matrix.one_apply] using this

/-- The classical move beside the identity on a quantum part `Q`, as a family, is complete when
the moves are. -/
theorem sum_one_kronecker_classicalMove {ι : Type} [Fintype ι]
    (accepts : ι → ClassicalPart → Prop) [∀ r, DecidablePred (accepts r)]
    (move : ι → ClassicalPart → ClassicalPart)
    (h : ∑ r, (classicalMove (accepts r) (move r))ᴴ * classicalMove (accepts r) (move r) = 1) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ
        ((1 : Matrix QuantumPart QuantumPart ℂ) ⊗ₖ classicalMove (accepts r) (move r)))ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ
        ((1 : Matrix QuantumPart QuantumPart ℂ) ⊗ₖ classicalMove (accepts r) (move r))) = 1 := by
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    sum_kronecker_right, h, one_kronecker_one]

/-- The row `⟨t| ⊗ 1` reading the register `T` at `t` beside a register `B`. -/
def rowB (t : T) : Matrix B (T × B) ℂ :=
  Matrix.of fun b p ↦ if p = (t, b) then 1 else 0

/-- The rows of `T` resolve the identity. -/
theorem sum_conjTranspose_rowB_mul_self :
    ∑ t : T, (rowB (B := B) t)ᴴ * rowB t = 1 := by
  ext ⟨t₁, b₁⟩ ⟨t₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, rowB, of_apply,
    Prod.mk.injEq, Matrix.one_apply]
  by_cases h : t₁ = t₂ ∧ b₁ = b₂
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single t₁ (fun t _ ht ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ht])
      (by simp)]
    rw [Finset.sum_eq_single b₁ (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases h₁ : t₁ = t ∧ b₁ = b
    · obtain ⟨rfl, rfl⟩ := h₁
      have : ¬ (t₂ = t₁ ∧ b₂ = b₁) := fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩
      simp [this]
    · simp [h₁]

/-- Reading `T` at `t` after a classical move whose test on `t` is `f t` is the classical move
after reading, with the test as a projector on `T`. -/
theorem classicalMove_mul_rowB (test : B → Prop) [DecidablePred test] (accepts : B → Prop)
    [DecidablePred accepts] (f : T → Prop) [DecidablePred f] (move : B → B) (t : T)
    (h : ∀ b, test b ↔ accepts b ∧ f t) :
    classicalMove test move * rowB t =
      rowB t * ((diagonal fun t' ↦ if f t' then (1 : ℂ) else 0) ⊗ₖ classicalMove accepts move) := by
  ext b' ⟨t'', b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single b (fun x _ hx ↦ by simp [rowB, Ne.symm hx]) (by simp),
    Finset.sum_eq_single (t, b') (fun p _ hp ↦ by simp [rowB, hp]) (by simp)]
  simp only [classicalMove, rowB, of_apply, kroneckerMap_apply, diagonal_apply, Prod.mk.injEq,
    h b, and_true]
  by_cases ha : accepts b <;> by_cases hm : b' = move b <;> by_cases hf : f t <;>
    by_cases ht : t = t'' <;> simp [ha, hm, hf, ht, Ne.symm]

/-- Reading `T` at `t` after a classical move not testing `t` is the move beside reading. -/
theorem classicalMove_mul_rowB' (accepts : B → Prop) [DecidablePred accepts] (move : B → B)
    (t : T) :
    classicalMove accepts move * rowB t =
      rowB t * ((1 : Matrix T T ℂ) ⊗ₖ classicalMove accepts move) := by
  have h := classicalMove_mul_rowB accepts accepts (fun _ : T ↦ True) move t fun b ↦ by simp
  simpa using h

/-- Reading `T` at `t` of a product operator leaves the diagonal entry at `t` times the other
factor. -/
theorem conj_rowB_kronecker (t : T) (σ : Matrix T T ℂ) (β : Matrix B B ℂ) :
    MatrixMap.conj (rowB t) (σ ⊗ₖ β) = σ t t • β := by
  ext b b'
  rw [MatrixMap.conj_apply, Matrix.mul_apply,
    Finset.sum_eq_single (t, b') (fun p _ hp ↦ by simp [rowB, hp]) (by simp), Matrix.mul_apply,
    Finset.sum_eq_single (t, b) (fun p _ hp ↦ by simp [rowB, hp]) (by simp)]
  simp [rowB, kroneckerMap_apply]

end classicalMove

/-! ## Reads of the table against the key register -/

section keyCells

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- The value of a key triple at a cell. -/
def KeyTriple.at (triple : KeyTriple Rate Capacity) :
    (cell : SpongeCell Rate Capacity) → cell.Value
  | .capacityKeyIn block => triple.1 block
  | .capacityKeyOut rateMid => triple.2.1 rateMid
  | .rateKey capacity => triple.2.2 capacity

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem ofKeyTriple_cell (triple : KeyTriple Rate Capacity) (cell : SpongeCell Rate Capacity) :
    (ofKeyTriple triple).cell cell = some (triple.at cell) := by
  cases cell <;> rfl

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem overwriteKeys_at (table : HardwiredCells Rate Capacity) (triple : KeyTriple Rate Capacity)
    (cell : SpongeCell Rate Capacity) :
    (overwriteKeys table triple).at cell = (table.cell cell).getD (triple.at cell) := by
  cases cell <;> rfl

/-- A diagonal operator moved through a basis matrix is the diagonal of the composite. -/
theorem diagonal_mul_basisMatrix {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (d : B → ℂ) (f : A → B) :
    diagonal d * basisMatrix f = basisMatrix f * diagonal (d ∘ f) := by
  ext b a
  rw [mul_basisMatrix_apply, mul_diagonal, diagonal_apply, basisMatrix_apply, Function.comp_apply]
  by_cases h : b = f a <;> simp [h]

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **A read of a table cell on tabulated keys** is the projector on the keys whose overwritten
value at the cell is the outcome. -/
theorem spongeCellOp_readCell_mul_tabulateKeys (table : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) (outcome : Option cell.Value) :
    spongeCellOp cell (readCell cell.Value (table.cell cell) outcome) * tabulateKeys Rate Capacity =
      tabulateKeys Rate Capacity * diagonal fun triple : KeyTriple Rate Capacity ↦
        if outcome = some ((overwriteKeys table triple).at cell) then (1 : ℂ) else 0 := by
  simp only [overwriteKeys_at]
  rcases h : table.cell cell with _ | value
  · simp only [readCell, Option.getD_none]
    rw [tabulateKeys, ← Matrix.mul_assoc, ← compressSpongeDatabases_mul_spongeCellOp,
      ← diagonal_cell_eq_spongeCellOp, Matrix.mul_assoc, Matrix.mul_assoc,
      diagonal_mul_basisMatrix]
    congr 3
    funext triple
    simp only [Function.comp_apply, ofKeyTriple_cell]
    exact if_congr eq_comm rfl rfl
  · simp only [readCell, Option.getD_some]
    split_ifs
    · simp
    · simp

end keyCells

/-! ## The fixed-table runtime -/

section fixedTable

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The Kraus operator of a read of the cell `block` of `capacityKeyIn` against the fixed table:
the read of `table` over the databases. -/
noncomputable def fixedTableReadKrausCapacityKeyIn (table : HardwiredCells Rate Capacity)
    (block : Rate) (update : Memory → Option Capacity → Memory) (r : Option Capacity × Memory) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
    (fun b ↦ (b.1, update r.2 r.1))
    fun _ ↦ cellRead table.1 block r.1 ⊗ₖ
      (1 : Matrix (Database Rate Capacity × Database Capacity Rate) _ ℂ)

/-- The Kraus operator of a read of the cell `rateMid` of `capacityKeyOut` against the fixed
table. -/
noncomputable def fixedTableReadKrausCapacityKeyOut (table : HardwiredCells Rate Capacity)
    (rateMid : Rate) (update : Memory → Option Capacity → Memory) (r : Option Capacity × Memory) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
    (fun b ↦ (b.1, update r.2 r.1))
    fun _ ↦ (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      (cellRead table.2.1 rateMid r.1 ⊗ₖ
        (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ))

/-- The Kraus operator of a read of the cell `capacity` of `rateKey` against the fixed table. -/
noncomputable def fixedTableReadKrausRateKey (table : HardwiredCells Rate Capacity)
    (capacity : Capacity) (update : Memory → Option Rate → Memory) (r : Option Rate × Memory) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
    (fun b ↦ (b.1, update r.2 r.1))
    fun _ ↦ (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
        cellRead table.2.2 capacity r.1)

/-- The Kraus operators of the read ports against the fixed table, with their trivial public
register. -/
noncomputable def fixedTableReadPortKraus (table : HardwiredCells Rate Capacity) :
    (port : ReadPort Rate Capacity Memory) → port.Result →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ
  | .readCapacityKeyIn block update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ fixedTableReadKrausCapacityKeyIn table block update r
  | .readCapacityKeyOut rateMid update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ fixedTableReadKrausCapacityKeyOut table rateMid update r
  | .readRateKey capacity update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ fixedTableReadKrausRateKey table capacity update r

theorem sum_fixedTableReadKrausCapacityKeyIn [Nonempty Capacity]
    (table : HardwiredCells Rate Capacity) (block : Rate)
    (update : Memory → Option Capacity → Memory) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ fixedTableReadKrausCapacityKeyIn table block update r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ fixedTableReadKrausCapacityKeyIn table block update r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [sum_kronecker_left, sum_conjTranspose_cellRead_mul_self, one_kronecker_one]

theorem sum_fixedTableReadKrausCapacityKeyOut [Nonempty Capacity]
    (table : HardwiredCells Rate Capacity) (rateMid : Rate)
    (update : Memory → Option Capacity → Memory) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ fixedTableReadKrausCapacityKeyOut table rateMid update r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ fixedTableReadKrausCapacityKeyOut table rateMid update r) =
        1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [sum_kronecker_right, sum_kronecker_left, sum_conjTranspose_cellRead_mul_self,
    one_kronecker_one, one_kronecker_one]

theorem sum_fixedTableReadKrausRateKey [Nonempty Rate] (table : HardwiredCells Rate Capacity)
    (capacity : Capacity) (update : Memory → Option Rate → Memory) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ fixedTableReadKrausRateKey table capacity update r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ fixedTableReadKrausRateKey table capacity update r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [sum_kronecker_right, sum_kronecker_right, sum_conjTranspose_cellRead_mul_self,
    one_kronecker_one, one_kronecker_one]

/-- The read ports against the fixed table as subinstruments. -/
noncomputable def fixedTableReadStep [Nonempty Rate] [Nonempty Capacity]
    (table : HardwiredCells Rate Capacity) :
    (port : ReadPort Rate Capacity Memory) →
      SubInstrument (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) port.Result
  | .readCapacityKeyIn block update =>
    SubInstrument.ofKraus (fixedTableReadPortKraus table (.readCapacityKeyIn block update))
      (sum_fixedTableReadKrausCapacityKeyIn table block update)
  | .readCapacityKeyOut rateMid update =>
    SubInstrument.ofKraus (fixedTableReadPortKraus table (.readCapacityKeyOut rateMid update))
      (sum_fixedTableReadKrausCapacityKeyOut table rateMid update)
  | .readRateKey capacity update =>
    SubInstrument.ofKraus (fixedTableReadPortKraus table (.readRateKey capacity update))
      (sum_fixedTableReadKrausRateKey table capacity update)

theorem fixedTableReadStep_branch [Nonempty Rate] [Nonempty Capacity]
    (table : HardwiredCells Rate Capacity) (port : ReadPort Rate Capacity Memory)
    (r : port.Result) :
    (fixedTableReadStep table port).branch r =
      MatrixMap.conj (fixedTableReadPortKraus table port r) := by
  cases port <;> rfl

variable [AddCommGroup Rate] [AddCommGroup Capacity]

/-- The classical moves of the program ports: the recorded cells updated, under the outcome that
reports no database content and the old recorded value (`programTest`, `programMove`). -/
noncomputable def recordMove (port : ProgramPort Rate Capacity) (r : port.Result) :
    Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ :=
  classicalMove (fun b ↦ programTest Memory port r b = true) (programMove Memory port r)

variable (Q : Type) [Fintype Q] [DecidableEq Q] in
/-- The Kraus operators of a program port that only records: the record move beside the identity
on the quantum part `Q` and the trivial public register. -/
noncomputable def recordPortKraus (port : ProgramPort Rate Capacity) (r : port.Result) :
    Matrix (Unit × (Q × FixedRegister Rate Capacity Memory))
      (Unit × (Q × FixedRegister Rate Capacity Memory)) ℂ :=
  (1 : Matrix Unit Unit ℂ) ⊗ₖ ((1 : Matrix Q Q ℂ) ⊗ₖ recordMove port r)

variable (Q : Type) [Fintype Q] [DecidableEq Q] in
/-- The recording operators of a `capacityKeyIn` program form a complete family: the program
ports at fixed keys do. -/
theorem sum_recordPortKraus_capacityKeyIn (block : Rate) (value : Capacity) :
    ∑ r, (recordPortKraus (Memory := Memory) Q (.programCapacityKeyIn block value) r)ᴴ *
      recordPortKraus Q (.programCapacityKeyIn block value) r = 1 :=
  sum_one_kronecker_classicalMove _ _ (sum_conjTranspose_classicalMove_mul_self _ _
    (sum_fixedProgramKraus_capacityKeyIn block value))

variable (Q : Type) [Fintype Q] [DecidableEq Q] in
/-- The recording operators of a `capacityKeyOut` program form a complete family. -/
theorem sum_recordPortKraus_capacityKeyOut (rateMid : Rate) (value : Capacity) :
    ∑ r, (recordPortKraus (Memory := Memory) Q (.programCapacityKeyOut rateMid value) r)ᴴ *
      recordPortKraus Q (.programCapacityKeyOut rateMid value) r = 1 :=
  sum_one_kronecker_classicalMove _ _ (sum_conjTranspose_classicalMove_mul_self _ _
    (sum_fixedProgramKraus_capacityKeyOut rateMid value))

variable (Q : Type) [Fintype Q] [DecidableEq Q] in
/-- The recording operators of a `rateKey` program form a complete family. -/
theorem sum_recordPortKraus_rateKey (capacity : Capacity) (value : Rate) :
    ∑ r, (recordPortKraus (Memory := Memory) Q (.programRateKey capacity value) r)ᴴ *
      recordPortKraus Q (.programRateKey capacity value) r = 1 :=
  sum_one_kronecker_classicalMove _ _ (sum_conjTranspose_classicalMove_mul_self _ _
    (sum_fixedProgramKraus_rateKey capacity value))

variable (Q : Type) [Fintype Q] [DecidableEq Q] in
/-- The recording program ports as subinstruments. -/
noncomputable def recordStep :
    (port : ProgramPort Rate Capacity) →
      SubInstrument (Unit × (Q × FixedRegister Rate Capacity Memory))
        (Unit × (Q × FixedRegister Rate Capacity Memory)) port.Result
  | .programCapacityKeyIn block value =>
    SubInstrument.ofKraus (recordPortKraus Q (.programCapacityKeyIn block value))
      (sum_recordPortKraus_capacityKeyIn Q block value)
  | .programCapacityKeyOut rateMid value =>
    SubInstrument.ofKraus (recordPortKraus Q (.programCapacityKeyOut rateMid value))
      (sum_recordPortKraus_capacityKeyOut Q rateMid value)
  | .programRateKey capacity value =>
    SubInstrument.ofKraus (recordPortKraus Q (.programRateKey capacity value))
      (sum_recordPortKraus_rateKey Q capacity value)

variable (Q : Type) [Fintype Q] [DecidableEq Q] in
theorem recordStep_branch (port : ProgramPort Rate Capacity) (r : port.Result) :
    (recordStep (Memory := Memory) Q port).branch r =
      MatrixMap.conj (recordPortKraus Q port r) := by
  cases port <;> rfl

variable (Rate Capacity) in
/-- The sponge ports of the fixed-table runtime: the hardwired ports of `table` over the
databases, on the register of the table runtime started at `(∅, ∅, memory₀)`. -/
@[reducible]
noncomputable def fixedTableSponge (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    EmulatedOracle SpongeKeyPort (spongeKeyRegister Rate Capacity) where
  S := QReg.of (HardwiredRegister Rate Capacity Memory)
  init := hybridStart Rate Capacity memory₀
  U
    | .capacityKeyIn => hardwiredPort fun s : HardwiredRegister Rate Capacity Memory ↦
        fun block ↦ (table.1 block).getD (s.1.1.lookup block)
    | .capacityKeyOut => hardwiredPort fun s : HardwiredRegister Rate Capacity Memory ↦
        fun rateMid ↦ (table.2.1 rateMid).getD (s.1.2.1.lookup rateMid)
    | .rateKey => hardwiredPort fun s : HardwiredRegister Rate Capacity Memory ↦
        fun capacity ↦ (table.2.2 capacity).getD (s.1.2.2.lookup capacity)
  unitary
    | .capacityKeyIn => hardwiredPort_mem_unitaryGroup _
    | .capacityKeyOut => hardwiredPort_mem_unitaryGroup _
    | .rateKey => hardwiredPort_mem_unitaryGroup _

/-- The sponge ports of the fixed-table runtime are the ports of the block oracle of `table`
beside the classical register. -/
theorem fixedTableSponge_U (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : SpongeKeyPort) :
    (fixedTableSponge Rate Capacity table memory₀).U port =
      extendRight (FixedRegister Rate Capacity Memory)
        ((hardwiredBlock Rate Capacity table).U port) := by
  cases port <;>
  · change hardwiredPort _ = _
    rw [hardwiredPort_eq_liftBlocks, ← liftBlocks_const]
    rfl

variable [Nonempty Rate] [Nonempty Capacity]

variable (Rate Capacity) in
/-- **The fixed-table runtime.** The sponge ports read `table` over the databases, the read
ports read `table` over the databases, the program ports only record. -/
@[reducible]
noncomputable def fixedTableRuntime (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    QuantumRuntime (hardwiredSpec Rate Capacity Memory) where
  D := QReg.of (HardwiredRegister Rate Capacity Memory)
  init := hybridStart Rate Capacity memory₀
  step := ((((fixedTableSponge Rate Capacity table memory₀).toRuntime :
    QuantumRuntime (spongeKeySpec Rate Capacity)).extend
      (t := readPortSpec Rate Capacity Memory) (fixedTableReadStep table)).extend
      (t := programPortSpec Rate Capacity)
      (recordStep (SpongeDatabaseRegister Rate Capacity))).step

variable (Rate Capacity) in
/-- The Kraus operators of the fixed-table runtime. -/
noncomputable def fixedTableKraus (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      (hardwiredSpec Rate Capacity Memory).Result port →
        Matrix ((hardwiredSpec Rate Capacity Memory).Out port ×
            QReg.of (HardwiredRegister Rate Capacity Memory))
          ((hardwiredSpec Rate Capacity Memory).In port ×
            QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ
  | .inl (.inl port), _ => (fixedTableSponge Rate Capacity table memory₀).U port
  | .inl (.inr port), r => fixedTableReadPortKraus table port r
  | .inr port, r => recordPortKraus (SpongeDatabaseRegister Rate Capacity) port r

theorem fixedTableRuntime_branch (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((fixedTableRuntime Rate Capacity table memory₀).step port).branch r =
      MatrixMap.conj (fixedTableKraus Rate Capacity table memory₀ port r) := by
  rcases port with (port | port) | port
  · exact (fixedTableSponge Rate Capacity table memory₀).toRuntime_step_branch port r
  · exact fixedTableReadStep_branch table port r
  · exact recordStep_branch _ port r

/-! ## The purified table runtime -/

variable (Rate Capacity Memory) in
/-- The register of the purified table runtime: a key triple beside the classical register. -/
abbrev PurifiedRegister : Type := KeyTriple Rate Capacity × FixedRegister Rate Capacity Memory

/-- Equality of the purified register with its trivial public register is decidable (a shortcut
for instance search). -/
instance instDecidableEqUnitProdPurifiedRegister :
    DecidableEq (Unit × PurifiedRegister Rate Capacity Memory) :=
  instDecidableEqProd

variable (Rate Capacity) in
/-- The sponge ports of the purified table runtime: the purified oracle of the keys overwritten
by `table`, beside the classical register started at `(∅, memory₀)`. -/
@[reducible]
noncomputable def purifiedTableSponge (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    EmulatedOracle SpongeKeyPort (spongeKeyRegister Rate Capacity) where
  S := QReg.of (PurifiedRegister Rate Capacity Memory)
  init := (spongePurified Rate Capacity).init.prod
    (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀))
  U port := extendRight (FixedRegister Rate Capacity Memory)
    ((spongePurifiedOverwritten Rate Capacity table).U port)
  unitary port := extendRight_mem_unitaryGroup
    ((spongePurifiedOverwritten Rate Capacity table).unitary port)

/-- The projector on the key triples whose overwritten value at `cell` is `outcome`. -/
noncomputable def keyProjector (table : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) (outcome : Option cell.Value) :
    Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ :=
  diagonal fun triple ↦ if outcome = some ((overwriteKeys table triple).at cell) then 1 else 0

theorem sum_conjTranspose_keyProjector_mul_self (table : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) :
    ∑ outcome, (keyProjector table cell outcome)ᴴ * keyProjector table cell outcome = 1 := by
  ext triple triple'
  simp only [keyProjector, diagonal_conjTranspose, diagonal_mul_diagonal, Matrix.sum_apply,
    diagonal_apply, Pi.star_apply, Matrix.one_apply]
  by_cases h : triple = triple'
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (some ((overwriteKeys table triple).at cell))
      (fun outcome _ ho ↦ by simp [ho]) (by simp)]
    simp
  · simp [h]

/-- The Kraus operators of the read ports of the purified table runtime: the key projector of
the read cell beside the memory update. -/
noncomputable def purifiedReadPortKraus (table : HardwiredCells Rate Capacity) :
    (port : ReadPort Rate Capacity Memory) → port.Result →
      Matrix (Unit × PurifiedRegister Rate Capacity Memory)
        (Unit × PurifiedRegister Rate Capacity Memory) ℂ
  | .readCapacityKeyIn block update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
      b.2 = r.2) (fun b ↦ (b.1, update r.2 r.1))
      fun _ ↦ keyProjector table (.capacityKeyIn block) r.1
  | .readCapacityKeyOut rateMid update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
      b.2 = r.2) (fun b ↦ (b.1, update r.2 r.1))
      fun _ ↦ keyProjector table (.capacityKeyOut rateMid) r.1
  | .readRateKey capacity update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
      b.2 = r.2) (fun b ↦ (b.1, update r.2 r.1))
      fun _ ↦ keyProjector table (.rateKey capacity) r.1

/-- A read of a key cell beside any memory update is a complete family. -/
theorem sum_keyProjector_classicalKraus (table : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) (update : Memory → Option cell.Value → Memory) :
    ∑ r : Option cell.Value × Memory,
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
        b.2 = r.2) (fun b ↦ (b.1, update r.2 r.1)) fun _ ↦ keyProjector table cell r.1)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
        b.2 = r.2) (fun b ↦ (b.1, update r.2 r.1)) fun _ ↦ keyProjector table cell r.1) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact sum_conjTranspose_keyProjector_mul_self table cell

/-- The read ports of the purified table runtime as subinstruments. -/
noncomputable def purifiedReadStep (table : HardwiredCells Rate Capacity) :
    (port : ReadPort Rate Capacity Memory) →
      SubInstrument (Unit × PurifiedRegister Rate Capacity Memory)
        (Unit × PurifiedRegister Rate Capacity Memory) port.Result
  | .readCapacityKeyIn block update =>
    SubInstrument.ofKraus (purifiedReadPortKraus table (.readCapacityKeyIn block update))
      (sum_keyProjector_classicalKraus table (.capacityKeyIn block) update)
  | .readCapacityKeyOut rateMid update =>
    SubInstrument.ofKraus (purifiedReadPortKraus table (.readCapacityKeyOut rateMid update))
      (sum_keyProjector_classicalKraus table (.capacityKeyOut rateMid) update)
  | .readRateKey capacity update =>
    SubInstrument.ofKraus (purifiedReadPortKraus table (.readRateKey capacity update))
      (sum_keyProjector_classicalKraus table (.rateKey capacity) update)

theorem purifiedReadStep_branch (table : HardwiredCells Rate Capacity)
    (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    (purifiedReadStep table port).branch r =
      MatrixMap.conj (purifiedReadPortKraus table port r) := by
  cases port <;> rfl

variable (Rate Capacity) in
/-- **The purified table runtime.** The fixed-table runtime with the databases replaced by a
uniform key triple read through `overwriteKeys table`. -/
@[reducible]
noncomputable def purifiedTableRuntime (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    QuantumRuntime (hardwiredSpec Rate Capacity Memory) where
  D := QReg.of (PurifiedRegister Rate Capacity Memory)
  init := (spongePurified Rate Capacity).init.prod
    (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀))
  step := ((((purifiedTableSponge Rate Capacity table memory₀).toRuntime :
    QuantumRuntime (spongeKeySpec Rate Capacity)).extend
      (t := readPortSpec Rate Capacity Memory) (purifiedReadStep table)).extend
      (t := programPortSpec Rate Capacity) (recordStep (KeyTriple Rate Capacity))).step

variable (Rate Capacity) in
/-- The Kraus operators of the purified table runtime. -/
noncomputable def purifiedTableKraus (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      (hardwiredSpec Rate Capacity Memory).Result port →
        Matrix ((hardwiredSpec Rate Capacity Memory).Out port ×
            QReg.of (PurifiedRegister Rate Capacity Memory))
          ((hardwiredSpec Rate Capacity Memory).In port ×
            QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ
  | .inl (.inl port), _ => (purifiedTableSponge Rate Capacity table memory₀).U port
  | .inl (.inr port), r => purifiedReadPortKraus table port r
  | .inr port, r => recordPortKraus (KeyTriple Rate Capacity) port r

theorem purifiedTableRuntime_branch (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((purifiedTableRuntime Rate Capacity table memory₀).step port).branch r =
      MatrixMap.conj (purifiedTableKraus Rate Capacity table memory₀ port r) := by
  rcases port with (port | port) | port
  · exact (purifiedTableSponge Rate Capacity table memory₀).toRuntime_step_branch port r
  · exact purifiedReadStep_branch table port r
  · exact recordStep_branch _ port r

/-! ## Tabulating the keys intertwines the two runtimes -/

variable (Rate Capacity Memory) in
/-- Tabulating and compressing the key register beside the classical register. -/
noncomputable def tabulateBeside :
    Matrix (HardwiredRegister Rate Capacity Memory) (PurifiedRegister Rate Capacity Memory) ℂ :=
  tabulateKeys Rate Capacity ⊗ₖ (1 : Matrix (FixedRegister Rate Capacity Memory) _ ℂ)

theorem conjTranspose_tabulateBeside_mul_self :
    (tabulateBeside Rate Capacity Memory)ᴴ * tabulateBeside Rate Capacity Memory = 1 := by
  rw [tabulateBeside, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, conjTranspose_tabulateKeys_mul_self, one_kronecker_one]

/-- The read of a cell of the fixed table, on the databases, as a one-cell operator. -/
theorem fixedTableRead_eq_spongeCellOp (table : HardwiredCells Rate Capacity) :
    (∀ (block : Rate) (outcome : Option Capacity),
      cellRead table.1 block outcome ⊗ₖ
          (1 : Matrix (Database Rate Capacity × Database Capacity Rate) _ ℂ) =
        spongeCellOp (.capacityKeyIn block)
          (readCell Capacity (table.cell (.capacityKeyIn block)) outcome)) ∧
    (∀ (rateMid : Rate) (outcome : Option Capacity),
      (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
          (cellRead table.2.1 rateMid outcome ⊗ₖ
            (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ)) =
        spongeCellOp (.capacityKeyOut rateMid)
          (readCell Capacity (table.cell (.capacityKeyOut rateMid)) outcome)) ∧
    (∀ (capacity : Capacity) (outcome : Option Rate),
      (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
          ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
            cellRead table.2.2 capacity outcome) =
        spongeCellOp (.rateKey capacity)
          (readCell Rate (table.cell (.rateKey capacity)) outcome)) :=
  ⟨fun block outcome ↦ by rw [cellRead_eq_oneCell]; rfl,
    fun rateMid outcome ↦ by rw [cellRead_eq_oneCell]; rfl,
    fun capacity outcome ↦ by rw [cellRead_eq_oneCell]; rfl⟩

/-- The sponge ports after tabulating are tabulating after the purified sponge ports. -/
theorem fixedTableSponge_U_mul_tabulateBeside (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort) :
    (fixedTableSponge Rate Capacity table memory₀).U port *
        (1 ⊗ₖ tabulateBeside Rate Capacity Memory) =
      (1 ⊗ₖ tabulateBeside Rate Capacity Memory) *
        (purifiedTableSponge Rate Capacity table memory₀).U port := by
  rw [fixedTableSponge_U, tabulateBeside, ← extendRight_one_kronecker, extendRight_mul,
    extendRight_mul, hardwiredBlock_U_mul_one_kronecker]

/-- The read ports after tabulating are tabulating after the purified read ports. -/
theorem fixedTableReadPortKraus_mul_tabulateBeside (table : HardwiredCells Rate Capacity)
    (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    fixedTableReadPortKraus table port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ tabulateBeside Rate Capacity Memory) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ tabulateBeside Rate Capacity Memory) *
        purifiedReadPortKraus table port r := by
  obtain ⟨h₁, h₂, h₃⟩ := fixedTableRead_eq_spongeCellOp table
  cases port with
  | readCapacityKeyIn block update =>
    simp only [fixedTableReadPortKraus, purifiedReadPortKraus, fixedTableReadKrausCapacityKeyIn]
    rw [classicalKraus_const, classicalKraus_const, tabulateBeside, h₁, keyProjector]
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact congrArg (fun M ↦ (1 : Matrix Unit Unit ℂ) ⊗ₖ (M ⊗ₖ classicalMove _ _))
      (spongeCellOp_readCell_mul_tabulateKeys table (.capacityKeyIn block) r.1)
  | readCapacityKeyOut rateMid update =>
    simp only [fixedTableReadPortKraus, purifiedReadPortKraus, fixedTableReadKrausCapacityKeyOut]
    rw [classicalKraus_const, classicalKraus_const, tabulateBeside, h₂, keyProjector]
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact congrArg (fun M ↦ (1 : Matrix Unit Unit ℂ) ⊗ₖ (M ⊗ₖ classicalMove _ _))
      (spongeCellOp_readCell_mul_tabulateKeys table (.capacityKeyOut rateMid) r.1)
  | readRateKey capacity update =>
    simp only [fixedTableReadPortKraus, purifiedReadPortKraus, fixedTableReadKrausRateKey]
    rw [classicalKraus_const, classicalKraus_const, tabulateBeside, h₃, keyProjector]
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact congrArg (fun M ↦ (1 : Matrix Unit Unit ℂ) ⊗ₖ (M ⊗ₖ classicalMove _ _))
      (spongeCellOp_readCell_mul_tabulateKeys table (.rateKey capacity) r.1)

/-- The program ports after tabulating are tabulating after the purified program ports. -/
theorem recordPortKraus_mul_tabulateBeside (port : ProgramPort Rate Capacity) (r : port.Result) :
    recordPortKraus (Memory := Memory) (SpongeDatabaseRegister Rate Capacity) port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ tabulateBeside Rate Capacity Memory) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ tabulateBeside Rate Capacity Memory) *
        recordPortKraus (KeyTriple Rate Capacity) port r := by
  simp only [recordPortKraus, tabulateBeside, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- **Every step of the fixed-table runtime after tabulating is tabulating after the matching
step of the purified table runtime.** -/
theorem fixedTableKraus_mul_tabulateBeside (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    fixedTableKraus Rate Capacity table memory₀ port r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).In port) _ ℂ) ⊗ₖ
          tabulateBeside Rate Capacity Memory) =
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out port) _ ℂ) ⊗ₖ
          tabulateBeside Rate Capacity Memory) *
        purifiedTableKraus Rate Capacity table memory₀ port r := by
  rcases port with (port | port) | port
  · exact fixedTableSponge_U_mul_tabulateBeside table memory₀ port
  · exact fixedTableReadPortKraus_mul_tabulateBeside table port r
  · exact recordPortKraus_mul_tabulateBeside port r

theorem fixedTableRuntime_step_tabulate (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((fixedTableRuntime Rate Capacity table memory₀).step port).branch r ∘ₗ
        (MatrixMap.conj (tabulateBeside Rate Capacity Memory)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).In port) =
      (MatrixMap.conj (tabulateBeside Rate Capacity Memory)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).Out port) ∘ₗ
        ((purifiedTableRuntime Rate Capacity table memory₀).step port).branch r := by
  rw [fixedTableRuntime_branch, purifiedTableRuntime_branch]
  simp only [MatrixMap.amplifyLeft_conj]
  rw [← MatrixMap.conj_mul, ← MatrixMap.conj_mul, fixedTableKraus_mul_tabulateBeside]

/-- Tabulating the uniform keys gives the empty databases: the initial states match. -/
theorem conj_tabulateBeside_init (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    MatrixMap.conj (tabulateBeside Rate Capacity Memory)
        (purifiedTableRuntime Rate Capacity table memory₀).init.matrix =
      (fixedTableRuntime Rate Capacity table memory₀).init.matrix := by
  change MatrixMap.conj (tabulateBeside Rate Capacity Memory)
      ((spongePurified Rate Capacity).init.prod
        (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀))).matrix =
    (hybridStart Rate Capacity memory₀).matrix
  rw [SubState.matrix_prod, tabulateBeside, conj_kronecker_kronecker, conj_tabulateKeys_init,
    MatrixMap.conj_one, LinearMap.id_apply, ← SubState.matrix_prod, SubState.basis_prod_basis]
  rfl

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- **The fixed-table runtime is the purified table runtime.** -/
theorem evalDistMap_fixedTableRuntime_eq_purified {γ : Type*} [MeasurableSpace γ]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (fixedTableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f =
      (purifiedTableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f := by
  refine ((evalDistMap_eq_sum_of_rows (purifiedTableRuntime Rate Capacity table memory₀)
    (fun _ : Unit ↦ fixedTableRuntime Rate Capacity table memory₀)
    (fun _ ↦ tabulateBeside Rate Capacity Memory) (fun _ ↦ 1)
    (by simp [conjTranspose_tabulateBeside_mul_self])
    (fun _ port r ↦ fixedTableRuntime_step_tabulate table memory₀ port r)
    (fun _ ↦ by rw [conj_tabulateBeside_init]; simp) I x ρ f).trans ?_).symm
  simp

/-! ## The rows of the key register -/

/-- The oracle unitary of `read t` beside `B`, after reading `T` at `t`, is reading at `t` after
the table oracle of `read` extended by `B`. -/
theorem oracleUnitary_kronecker_one_mul_one_kronecker_rowB {X Y T B : Type} [Fintype X]
    [Fintype Y] [Fintype T] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq T]
    [DecidableEq B] [AddCommGroup Y] (read : T → X → Y) (t : T) :
    (oracleUnitary (read t) ⊗ₖ (1 : Matrix B B ℂ)) *
        ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ rowB t) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ rowB t) * extendRight B (tableOracle read) := by
  ext ⟨m, b⟩ ⟨m', t', b'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (m', b') (fun p _ hp ↦ by
      obtain ⟨p₁, p₂⟩ := p
      by_cases h₁ : p₁ = m'
      · subst h₁
        have h₂ : p₂ ≠ b' := fun h ↦ hp (by rw [h])
        simp [kroneckerMap_apply, rowB, h₂.symm]
      · simp [kroneckerMap_apply, Matrix.one_apply, h₁]) (by simp),
    Finset.sum_eq_single (m, (t, b)) (fun q _ hq ↦ by
      obtain ⟨q₁, q₂⟩ := q
      by_cases h₁ : m = q₁
      · subst h₁
        have h₂ : q₂ ≠ (t, b) := fun h ↦ hq (by rw [h])
        simp [kroneckerMap_apply, rowB, h₂]
      · simp [kroneckerMap_apply, h₁]) (by simp)]
  simp only [kroneckerMap_apply, rowB, of_apply, Matrix.one_apply_eq, extendRight_apply,
    tableOracle_apply, tableOracleEquiv_apply, oracleEquiv_apply, oracleUnitary_apply,
    Prod.mk.injEq, and_true, ite_true, mul_one, one_mul]
  by_cases ht : t = t'
  · subst ht
    by_cases hb : b = b' <;> simp [hb, Matrix.one_apply]
  · simp [ht, Ne.symm ht]

/-- The uniform key triple has diagonal entries `1 / #triples`. -/
theorem spongePurified_init_apply_self (triple : KeyTriple Rate Capacity) :
    (spongePurified Rate Capacity).init.matrix triple triple =
      (((Fintype.card (KeyTriple Rate Capacity) : ℝ≥0)⁻¹ : ℝ) : ℂ) := by
  have h := conj_rowAt_uniform (Rate := Rate) (Capacity := Capacity) triple
  rw [conj_rowAt] at h
  have h' := congrFun (congrFun h ()) ()
  simpa [SubState.matrix_basis] using h'

/-- Reading the key register at `triple` sends the initial state of the purified table runtime
to `1 / #triples` times that of the fixed-keys runtime. -/
theorem conj_rowB_purifiedTableRuntime_init (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (triple : KeyTriple Rate Capacity) :
    MatrixMap.conj (rowB triple) (purifiedTableRuntime Rate Capacity table memory₀).init.matrix =
      (((Fintype.card (KeyTriple Rate Capacity) : ℝ≥0)⁻¹ : ℝ) : ℂ) •
        (fixedKeysRuntime (SpongeKeys.equivProd.symm (overwriteKeys table triple))
          memory₀).init.matrix := by
  change MatrixMap.conj (rowB triple) ((spongePurified Rate Capacity).init.prod
      (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀))).matrix =
    _ • (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀)).matrix
  rw [SubState.matrix_prod, conj_rowB_kronecker, spongePurified_init_apply_self]
  rfl

/-- The key gate of the overwritten keys after reading the key register at `triple` is reading
after the purified sponge port. -/
theorem keyGate_frame_branch_rowB (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (triple : KeyTriple Rate Capacity) (port : SpongeKeyPort) :
    ((keyGate (SpongeKeys.equivProd.symm (overwriteKeys table triple)) port).frame
          (FixedRegister Rate Capacity Memory)).branch () ∘ₗ
        (MatrixMap.conj (rowB triple)).amplifyLeft ((spongeKeySpec Rate Capacity).In port) =
      (MatrixMap.conj (rowB triple)).amplifyLeft ((spongeKeySpec Rate Capacity).Out port) ∘ₗ
        MatrixMap.conj ((purifiedTableSponge Rate Capacity table memory₀).U port) := by
  cases port
  · change (MatrixMap.conj (oracleUnitary (overwriteKeys table triple).1)).amplify
        (FixedRegister Rate Capacity Memory) ∘ₗ
        (MatrixMap.conj (rowB triple)).amplifyLeft (Rate × Capacity) =
      (MatrixMap.conj (rowB triple)).amplifyLeft (Rate × Capacity) ∘ₗ
        MatrixMap.conj (extendRight (FixedRegister Rate Capacity Memory)
          (tableOracle fun triple : KeyTriple Rate Capacity ↦ (overwriteKeys table triple).1))
    rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_rowB
        (fun triple : KeyTriple Rate Capacity ↦ (overwriteKeys table triple).1)]
  · change (MatrixMap.conj (oracleUnitary (overwriteKeys table triple).2.1)).amplify
        (FixedRegister Rate Capacity Memory) ∘ₗ
        (MatrixMap.conj (rowB triple)).amplifyLeft (Rate × Capacity) =
      (MatrixMap.conj (rowB triple)).amplifyLeft (Rate × Capacity) ∘ₗ
        MatrixMap.conj (extendRight (FixedRegister Rate Capacity Memory)
          (tableOracle fun triple : KeyTriple Rate Capacity ↦ (overwriteKeys table triple).2.1))
    rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_rowB
        (fun triple : KeyTriple Rate Capacity ↦ (overwriteKeys table triple).2.1)]
  · change (MatrixMap.conj (oracleUnitary (overwriteKeys table triple).2.2)).amplify
        (FixedRegister Rate Capacity Memory) ∘ₗ
        (MatrixMap.conj (rowB triple)).amplifyLeft (Capacity × Rate) =
      (MatrixMap.conj (rowB triple)).amplifyLeft (Capacity × Rate) ∘ₗ
        MatrixMap.conj (extendRight (FixedRegister Rate Capacity Memory)
          (tableOracle fun triple : KeyTriple Rate Capacity ↦ (overwriteKeys table triple).2.2))
    rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_rowB
        (fun triple : KeyTriple Rate Capacity ↦ (overwriteKeys table triple).2.2)]

/-- A read at the overwritten keys after reading the key register at `triple` is reading after
the purified read. -/
theorem fixedReadKraus_mul_one_kronecker_rowB (table : HardwiredCells Rate Capacity)
    (triple : KeyTriple Rate Capacity) (port : ReadPort Rate Capacity Memory)
    (r : port.Result) :
    fixedReadKraus (SpongeKeys.equivProd.symm (overwriteKeys table triple)) port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ rowB triple) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ rowB triple) * purifiedReadPortKraus table port r := by
  cases port with
  | readCapacityKeyIn block update =>
    rw [fixedReadKraus, purifiedReadPortKraus, classicalStep, classicalKraus_const,
      classicalKraus_const, keyProjector]
    simp only [← mul_kronecker_mul, Matrix.one_mul]
    rw [classicalMove_mul_rowB (fun b ↦ readTest (SpongeKeys.equivProd.symm
        (overwriteKeys table triple)) (.readCapacityKeyIn block update) r b = true)
      (fun b : FixedRegister Rate Capacity Memory ↦ b.2 = r.2)
      (fun t ↦ r.1 = some ((overwriteKeys table t).at (.capacityKeyIn block))) _ triple
      fun b ↦ decide_eq_true_iff]
    rfl
  | readCapacityKeyOut rateMid update =>
    rw [fixedReadKraus, purifiedReadPortKraus, classicalStep, classicalKraus_const,
      classicalKraus_const, keyProjector]
    simp only [← mul_kronecker_mul, Matrix.one_mul]
    rw [classicalMove_mul_rowB (fun b ↦ readTest (SpongeKeys.equivProd.symm
        (overwriteKeys table triple)) (.readCapacityKeyOut rateMid update) r b = true)
      (fun b : FixedRegister Rate Capacity Memory ↦ b.2 = r.2)
      (fun t ↦ r.1 = some ((overwriteKeys table t).at (.capacityKeyOut rateMid))) _ triple
      fun b ↦ decide_eq_true_iff]
    rfl
  | readRateKey capacity update =>
    rw [fixedReadKraus, purifiedReadPortKraus, classicalStep, classicalKraus_const,
      classicalKraus_const, keyProjector]
    simp only [← mul_kronecker_mul, Matrix.one_mul]
    rw [classicalMove_mul_rowB (fun b ↦ readTest (SpongeKeys.equivProd.symm
        (overwriteKeys table triple)) (.readRateKey capacity update) r b = true)
      (fun b : FixedRegister Rate Capacity Memory ↦ b.2 = r.2)
      (fun t ↦ r.1 = some ((overwriteKeys table t).at (.rateKey capacity))) _ triple
      fun b ↦ decide_eq_true_iff]
    rfl

/-- A program at fixed keys after reading the key register at `triple` is reading after the
record. -/
theorem fixedProgramKraus_mul_one_kronecker_rowB (triple : KeyTriple Rate Capacity)
    (port : ProgramPort Rate Capacity) (r : port.Result) :
    fixedProgramKraus Memory port r * ((1 : Matrix Unit Unit ℂ) ⊗ₖ rowB triple) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ rowB triple) *
        recordPortKraus (KeyTriple Rate Capacity) port r := by
  rw [fixedProgramKraus, classicalStep, classicalKraus_const, recordPortKraus, recordMove]
  simp only [← mul_kronecker_mul, Matrix.one_mul]
  rw [classicalMove_mul_rowB']

/-- The read steps at the overwritten keys after reading the key register at `triple` are
reading after the purified read steps. -/
theorem fixedReadStep_branch_rowB (table : HardwiredCells Rate Capacity)
    (triple : KeyTriple Rate Capacity) (port : ReadPort Rate Capacity Memory)
    (r : port.Result) :
    (fixedReadStep (SpongeKeys.equivProd.symm (overwriteKeys table triple)) port).branch r ∘ₗ
        (MatrixMap.conj (rowB triple)).amplifyLeft Unit =
      (MatrixMap.conj (rowB triple)).amplifyLeft Unit ∘ₗ
        (purifiedReadStep table port).branch r := by
  rw [fixedReadStep_branch, purifiedReadStep_branch, MatrixMap.amplifyLeft_conj,
    ← MatrixMap.conj_mul, ← MatrixMap.conj_mul, fixedReadKraus_mul_one_kronecker_rowB]

/-- The program steps at fixed keys after reading the key register at `triple` are reading
after the record steps. -/
theorem fixedProgramStep_branch_rowB (triple : KeyTriple Rate Capacity)
    (port : ProgramPort Rate Capacity) (r : port.Result) :
    (fixedProgramStep Memory port).branch r ∘ₗ
        (MatrixMap.conj (rowB triple)).amplifyLeft Unit =
      (MatrixMap.conj (rowB triple)).amplifyLeft Unit ∘ₗ
        (recordStep (KeyTriple Rate Capacity) port).branch r := by
  rw [fixedProgramStep_branch, recordStep_branch, MatrixMap.amplifyLeft_conj,
    ← MatrixMap.conj_mul, ← MatrixMap.conj_mul, fixedProgramKraus_mul_one_kronecker_rowB]

/-- **Every step of the fixed-keys runtime of `overwriteKeys table triple` after reading the key
register at `triple` is reading after the matching step of the purified table runtime.** -/
theorem fixedKeysRuntime_step_rowB (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (triple : KeyTriple Rate Capacity) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((fixedKeysRuntime (SpongeKeys.equivProd.symm (overwriteKeys table triple)) memory₀).step
          port).branch r ∘ₗ
        (MatrixMap.conj (rowB triple)).amplifyLeft ((hardwiredSpec Rate Capacity Memory).In port) =
      (MatrixMap.conj (rowB triple)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).Out port) ∘ₗ
        ((purifiedTableRuntime Rate Capacity table memory₀).step port).branch r := by
  rcases port with (port | port) | port
  · exact keyGate_frame_branch_rowB table memory₀ triple port
  · exact fixedReadStep_branch_rowB table triple port r
  · exact fixedProgramStep_branch_rowB triple port r

/-- **The purified table runtime is the mixture of the fixed-keys runtimes of the overwritten
keys.** -/
theorem evalDistMap_purifiedTableRuntime_eq_average {γ : Type*} [MeasurableSpace γ]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (purifiedTableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f =
      ∑ triple : KeyTriple Rate Capacity, (Fintype.card (KeyTriple Rate Capacity) : ℝ≥0∞)⁻¹ •
        (fixedKeysRuntime (SpongeKeys.equivProd.symm (overwriteKeys table triple))
          memory₀).evalDistMap I x ρ f := by
  refine (evalDistMap_eq_sum_of_rows (purifiedTableRuntime Rate Capacity table memory₀)
    (fun triple ↦ fixedKeysRuntime (SpongeKeys.equivProd.symm (overwriteKeys table triple))
      memory₀)
    (fun triple ↦ rowB triple) (fun _ ↦ (Fintype.card (KeyTriple Rate Capacity) : ℝ≥0)⁻¹)
    (by exact sum_conjTranspose_rowB_mul_self)
    (fun triple port r ↦ fixedKeysRuntime_step_rowB table memory₀ triple port r)
    (fun triple ↦ conj_rowB_purifiedTableRuntime_init table memory₀ triple) I x ρ f).trans ?_
  refine Finset.sum_congr rfl fun triple _ ↦ ?_
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]

/-- **The fixed-table runtime is the uniform mixture of the fixed-keys runtimes of the keys
consistent with the table.** -/
theorem evalDistMap_fixedTableRuntime_eq_average_consistent {γ : Type*} [MeasurableSpace γ]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (fixedTableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f =
      ∑ triple ∈ Finset.univ.filter (ConsistentWith table),
        ((Finset.univ.filter (ConsistentWith table)).card : ℝ≥0∞)⁻¹ •
          (fixedKeysRuntime (SpongeKeys.equivProd.symm triple) memory₀).evalDistMap I x ρ f := by
  rw [evalDistMap_fixedTableRuntime_eq_purified, evalDistMap_purifiedTableRuntime_eq_average]
  exact sum_overwriteKeys_eq_sum_consistent table fun triple ↦
    (fixedKeysRuntime (SpongeKeys.equivProd.symm triple) memory₀).evalDistMap I x ρ f

end fixedTable

end leanSphincs.Quantum

end
