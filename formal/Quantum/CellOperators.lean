module

public import Quantum.HardwiredRuntime

@[expose] public section

/-!
# One-cell operators on the database registers

Slice T3 of `quantum-security/qrpm-design.md` (§3.3, G3), a toolkit for the read error: the
operators of the hardwired runtime (`Quantum/HardwiredRuntime.lean`) that touch one cell of one
database, as an algebra.

* `oneCell cell M` is the operator `M` on the cell `cell` of a database `Database Cell Value`
  and the identity on every other cell (the pi-tensor product `Quantum.piKron` of
  `Pi.mulSingle cell M`). Operators on the same cell multiply cell-wise (`oneCell_mul`), on
  different cells they commute (`oneCell_comm`), and a diagonal operator that does not look at
  the cell commutes with them (`diagonal_mul_oneCell`). The compression of one cell, the read of
  a cell (`cellRead`) and the discard of a cell (`cellDiscard`) are one-cell operators
  (`compressAt_eq_oneCell`, `cellRead_eq_oneCell`, `cellDiscard_eq_oneCell`).
* `readCell hardwired outcome` is the one-cell operator of a read: the projector
  `C |outcome⟩⟨outcome| C` in the decompressed basis when the cell is not hardwired, the
  identity or zero when it is. The reads of a cell form a complete projective measurement
  (`sum_readCell`). A read with outcome `some value` leaves the compressed cell at `some value`
  except for the weight `2 / |Value| - 1 / |Value|²` (`readCell_mul_offProj_mul_readCell`): this
  is the read error. The read with outcome `none` is the projector on the empty cell of the
  decompressed basis (`botCell`), which the compression carries to the projector on the empty
  cell of the compressed basis (`compressAll_mul_oneCell_sandwich`).
* `SpongeCell Rate Capacity` names a cell of one of the three databases of the sponge register
  `SpongeDatabaseRegister`, and `spongeCellOp cell M` is the one-cell operator on that register:
  the same algebra, cell by cell (`spongeCellOp_mul`, `spongeCellOp_comm`,
  `diagonal_mul_spongeCellOp`), with the compression of the three databases
  (`compressSpongeDatabases_mul_spongeCellOp_sandwich`).

Status: a toolkit result. No security statement about leanSphincs is proved in this file.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Operators on one cell of a database -/

section oneCell

variable {Cell Value : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value] [DecidableEq Value]

/-- The operator `M` on the cell `cell` of a database, the identity on the other cells. -/
noncomputable def oneCell (cell : Cell) (M : Matrix (Option Value) (Option Value) ℂ) :
    Matrix (Database Cell Value) (Database Cell Value) ℂ :=
  piKron (Pi.mulSingle cell M)

/-- The entry of a one-cell operator: the entry of `M` at the cell when the two databases agree
away from it, and zero otherwise. -/
theorem oneCell_apply (cell : Cell) (M : Matrix (Option Value) (Option Value) ℂ)
    (D D' : Database Cell Value) :
    oneCell cell M D D' = if ∀ j ≠ cell, D j = D' j then M (D cell) (D' cell) else 0 := by
  rw [oneCell, piKron_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ cell),
    Pi.mulSingle_eq_same,
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply],
    Finset.prod_boole]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, mul_boole]

@[simp]
theorem oneCell_one (cell : Cell) :
    oneCell cell (1 : Matrix (Option Value) (Option Value) ℂ) = 1 := by
  rw [oneCell, Pi.mulSingle_one]
  exact piKron_one

@[simp]
theorem oneCell_zero (cell : Cell) :
    oneCell cell (0 : Matrix (Option Value) (Option Value) ℂ) = 0 := by
  ext D D'
  rw [oneCell_apply]
  simp

theorem oneCell_mul (cell : Cell) (M N : Matrix (Option Value) (Option Value) ℂ) :
    oneCell cell M * oneCell cell N = oneCell cell (M * N) := by
  rw [oneCell, oneCell, oneCell, piKron_mul, Pi.mulSingle_mul]
  rfl

theorem conjTranspose_oneCell (cell : Cell) (M : Matrix (Option Value) (Option Value) ℂ) :
    (oneCell cell M)ᴴ = oneCell cell Mᴴ := by
  rw [oneCell, oneCell, conjTranspose_piKron]
  congr 1
  funext j
  by_cases h : j = cell
  · subst h
    simp
  · simp [Pi.mulSingle_eq_of_ne h]

/-- Operators on different cells commute. -/
theorem oneCell_comm {cell cell' : Cell} (h : cell ≠ cell')
    (M N : Matrix (Option Value) (Option Value) ℂ) :
    oneCell cell M * oneCell cell' N = oneCell cell' N * oneCell cell M := by
  rw [oneCell, oneCell, piKron_mul, piKron_mul]
  congr 1
  funext j
  exact congrFun (Pi.mulSingle_commute (f := fun _ : Cell ↦ Matrix (Option Value) (Option Value) ℂ)
    h M N).eq j

theorem oneCell_smul (cell : Cell) (c : ℂ) (M : Matrix (Option Value) (Option Value) ℂ) :
    oneCell cell (c • M) = c • oneCell cell M := by
  ext D D'
  simp only [oneCell_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem oneCell_add (cell : Cell) (M N : Matrix (Option Value) (Option Value) ℂ) :
    oneCell cell (M + N) = oneCell cell M + oneCell cell N := by
  ext D D'
  simp only [oneCell_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem oneCell_sub (cell : Cell) (M N : Matrix (Option Value) (Option Value) ℂ) :
    oneCell cell (M - N) = oneCell cell M - oneCell cell N := by
  ext D D'
  simp only [oneCell_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem oneCell_sum (cell : Cell) {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Option Value) (Option Value) ℂ) :
    oneCell cell (∑ i ∈ s, M i) = ∑ i ∈ s, oneCell cell (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, oneCell_add, ih]

/-- A nonzero entry of a one-cell operator leaves the other cells unchanged. -/
theorem oneCell_apply_ne_zero {cell : Cell} {M : Matrix (Option Value) (Option Value) ℂ}
    {D D' : Database Cell Value} (h : oneCell cell M D D' ≠ 0) (j : Cell) (hj : j ≠ cell) :
    D j = D' j := by
  rw [oneCell_apply] at h
  split_ifs at h with hD
  · exact hD j hj
  · exact absurd rfl h

/-- A diagonal operator that does not look at the cell commutes with every operator on it. -/
theorem diagonal_mul_oneCell (cell : Cell) (M : Matrix (Option Value) (Option Value) ℂ)
    (g : Database Cell Value → ℂ) (hg : ∀ D D', (∀ j ≠ cell, D j = D' j) → g D = g D') :
    diagonal g * oneCell cell M = oneCell cell M * diagonal g := by
  ext D D'
  rw [diagonal_mul, mul_diagonal]
  by_cases h : oneCell cell M D D' = 0
  · rw [h, mul_zero, zero_mul]
  · rw [hg D D' (oneCell_apply_ne_zero h), mul_comm]

/-- The projector on the databases whose cell holds `outcome` is a one-cell operator. -/
theorem diagonal_cell_eq_oneCell (cell : Cell) (outcome : Option Value) :
    (diagonal fun D : Database Cell Value ↦ if D cell = outcome then (1 : ℂ) else 0) =
      oneCell cell (diagonal fun u ↦ if u = outcome then 1 else 0) := by
  ext D D'
  rw [oneCell_apply, diagonal_apply, diagonal_apply]
  by_cases h : D = D'
  · subst h
    simp
  · have h' : ¬ ((∀ j ≠ cell, D j = D' j) ∧ D cell = D' cell) := fun h'' ↦
      h (funext fun j ↦ by
        by_cases hj : j = cell
        · exact hj ▸ h''.2
        · exact h''.1 j hj)
    simp only [h, ↓reduceIte]
    by_cases h₁ : ∀ j ≠ cell, D j = D' j
    · by_cases h₂ : D cell = D' cell
      · exact absurd ⟨h₁, h₂⟩ h'
      · simp [h₂]
    · simp [h₁]

theorem compressAt_eq_oneCell (cell : Cell) :
    compressAt Value cell = oneCell cell (cellCompress Value) :=
  rfl

theorem compressAll_eq_piKron :
    compressAll Cell Value = piKron fun _ : Cell ↦ cellCompress Value :=
  rfl

/-- A pi-tensor product followed by a one-cell operator. -/
theorem piKron_mul_oneCell (F : Cell → Matrix (Option Value) (Option Value) ℂ) (cell : Cell)
    (M : Matrix (Option Value) (Option Value) ℂ) :
    piKron F * oneCell cell M = piKron (Function.update F cell (F cell * M)) := by
  rw [oneCell, piKron_mul]
  congr 1
  funext j
  by_cases h : j = cell
  · subst h
    simp
  · simp [Pi.mulSingle_eq_of_ne h, Function.update_of_ne h]

/-- A one-cell operator followed by a pi-tensor product. -/
theorem oneCell_mul_piKron (F : Cell → Matrix (Option Value) (Option Value) ℂ) (cell : Cell)
    (M : Matrix (Option Value) (Option Value) ℂ) :
    oneCell cell M * piKron F = piKron (Function.update F cell (M * F cell)) := by
  rw [oneCell, piKron_mul]
  congr 1
  funext j
  by_cases h : j = cell
  · subst h
    simp
  · simp [Pi.mulSingle_eq_of_ne h, Function.update_of_ne h]

/-- A one-cell operator of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_oneCell (cell : Cell) {M : Matrix (Option Value) (Option Value) ℂ}
    (hM : M.PosSemidef) : (oneCell cell M).PosSemidef := by
  open scoped MatrixOrder in
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [hY, star_eq_conjTranspose, ← oneCell_mul, ← conjTranspose_oneCell]
  exact posSemidef_conjTranspose_mul_self _

/-- Compressing every cell carries the decompressed-basis sandwich `C M C` on one cell to `M`
on that cell: `C_all (C M C)_cell = M_cell C_all`. -/
theorem compressAll_mul_oneCell_sandwich [Nonempty Value] (cell : Cell)
    (M : Matrix (Option Value) (Option Value) ℂ) :
    compressAll Cell Value * oneCell cell (cellCompress Value * M * cellCompress Value) =
      oneCell cell M * compressAll Cell Value := by
  rw [compressAll_eq_piKron, piKron_mul_oneCell, oneCell_mul_piKron]
  congr 1
  funext j
  by_cases h : j = cell
  · subst h
    simp only [Function.update_self]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cellCompress_mul_self, Matrix.one_mul]
  · simp [Function.update_of_ne h]

/-- Compressing every cell carries `M` on one cell to the sandwich `C M C` on that cell. -/
theorem compressAll_mul_oneCell [Nonempty Value] (cell : Cell)
    (M : Matrix (Option Value) (Option Value) ℂ) :
    compressAll Cell Value * oneCell cell M =
      oneCell cell (cellCompress Value * M * cellCompress Value) * compressAll Cell Value := by
  rw [compressAll_eq_piKron, piKron_mul_oneCell, oneCell_mul_piKron]
  congr 1
  funext j
  by_cases h : j = cell
  · subst h
    simp only [Function.update_self]
    rw [Matrix.mul_assoc (cellCompress Value * M), cellCompress_mul_self, Matrix.mul_one]
  · simp [Function.update_of_ne h]

end oneCell

/-! ## The one-cell operator of a read -/

section readCell

variable {Value : Type} [Fintype Value] [DecidableEq Value]

variable (Value) in
/-- The projector on the basis vector `outcome` of one cell. -/
noncomputable def cellProj (outcome : Option Value) : Matrix (Option Value) (Option Value) ℂ :=
  diagonal fun u ↦ if u = outcome then 1 else 0

variable (Value) in
/-- The one-cell operator of a read of a cell hardwired to `hardwired` with outcome `outcome`:
the projector `C |outcome⟩⟨outcome| C` of the decompressed basis when the cell is not hardwired;
the identity on the hardwired value and zero on the other outcomes when it is. -/
noncomputable def readCell (hardwired outcome : Option Value) :
    Matrix (Option Value) (Option Value) ℂ :=
  match hardwired with
  | some value => if outcome = some value then 1 else 0
  | none => cellCompress Value * cellProj Value outcome * cellCompress Value

variable (Value) in
/-- The projector on the empty cell of the decompressed basis. -/
noncomputable def botCell : Matrix (Option Value) (Option Value) ℂ :=
  readCell Value none none

variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]

/-- The read of a cell is the one-cell operator of `readCell`. -/
theorem cellRead_eq_oneCell (hardwired : Database Cell Value) (cell : Cell)
    (outcome : Option Value) :
    cellRead hardwired cell outcome = oneCell cell (readCell Value (hardwired cell) outcome) := by
  rcases h : hardwired cell with _ | value
  · simp only [cellRead, readCell, h]
    rw [compressAt_eq_oneCell, diagonal_cell_eq_oneCell, oneCell_mul, oneCell_mul]
    rfl
  · simp only [cellRead, readCell, h]
    split_ifs <;> simp

/-- The discard of a cell is the one-cell operator sending `outcome` to the empty cell. -/
theorem cellDiscard_eq_oneCell (cell : Cell) (outcome : Option Value) :
    cellDiscard cell outcome =
      oneCell cell (Matrix.of fun u u' ↦ if u' = outcome ∧ u = none then (1 : ℂ) else 0) := by
  ext D' D
  rw [cellDiscard, of_apply, oneCell_apply, of_apply]
  by_cases h : D cell = outcome ∧ D' = Function.update D cell none
  · obtain ⟨h₁, rfl⟩ := h
    simp [h₁]
    exact fun j hj ↦ Function.update_of_ne hj _ _
  · simp only [h, ↓reduceIte]
    split_ifs with h₁ h₂
    · exact absurd ⟨h₂.1, funext fun j ↦ by
        by_cases hj : j = cell
        · subst hj
          simp [h₂.2]
        · rw [Function.update_of_ne hj, h₁ j hj]⟩ h
    · rfl
    · rfl

theorem conjTranspose_cellProj (outcome : Option Value) :
    (cellProj Value outcome)ᴴ = cellProj Value outcome := by
  rw [cellProj, diagonal_conjTranspose]
  congr 1
  funext u
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem cellProj_mul_self (outcome : Option Value) :
    cellProj Value outcome * cellProj Value outcome = cellProj Value outcome := by
  rw [cellProj, diagonal_mul_diagonal]
  congr 1
  funext u
  split_ifs <;> simp

theorem sum_cellProj : ∑ outcome, cellProj Value outcome = 1 := by
  ext u u'
  by_cases h : u = u'
  · subst h
    simp [cellProj, Matrix.sum_apply]
  · simp [cellProj, Matrix.sum_apply, h]

theorem conjTranspose_readCell (hardwired outcome : Option Value) :
    (readCell Value hardwired outcome)ᴴ = readCell Value hardwired outcome := by
  rcases hardwired with _ | value <;> simp only [readCell]
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_cellCompress, conjTranspose_cellProj,
      Matrix.mul_assoc]
  · split_ifs <;> simp

variable [Nonempty Value]

theorem readCell_mul_self (hardwired outcome : Option Value) :
    readCell Value hardwired outcome * readCell Value hardwired outcome =
      readCell Value hardwired outcome := by
  rcases hardwired with _ | value <;> simp only [readCell]
  · calc cellCompress Value * cellProj Value outcome * cellCompress Value *
          (cellCompress Value * cellProj Value outcome * cellCompress Value)
        = cellCompress Value * cellProj Value outcome *
            (cellCompress Value * cellCompress Value) * cellProj Value outcome *
            cellCompress Value := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [cellCompress_mul_self, Matrix.mul_one, Matrix.mul_assoc (cellCompress Value),
            cellProj_mul_self]
  · split_ifs <;> simp

/-- The reads of a cell form a complete projective measurement. -/
theorem sum_readCell (hardwired : Option Value) :
    ∑ outcome, readCell Value hardwired outcome = 1 := by
  rcases hardwired with _ | value <;> simp only [readCell]
  · rw [← Finset.sum_mul, ← Finset.mul_sum, sum_cellProj, Matrix.mul_one, cellCompress_mul_self]
  · rw [Finset.sum_eq_single (some value) (fun outcome _ ho ↦ by simp [ho]) (by simp)]
    simp

theorem posSemidef_readCell (hardwired outcome : Option Value) :
    (readCell Value hardwired outcome).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (readCell Value hardwired outcome)
  rwa [conjTranspose_readCell, readCell_mul_self] at h

/-- Reads of the same cell commute. -/
theorem readCell_comm (hardwired hardwired' outcome outcome' : Option Value) :
    readCell Value hardwired outcome * readCell Value hardwired' outcome' =
      readCell Value hardwired' outcome' * readCell Value hardwired outcome := by
  rcases hardwired with _ | value <;> rcases hardwired' with _ | value' <;> simp only [readCell]
  · calc cellCompress Value * cellProj Value outcome * cellCompress Value *
          (cellCompress Value * cellProj Value outcome' * cellCompress Value)
        = cellCompress Value * (cellProj Value outcome * cellProj Value outcome') *
            cellCompress Value := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (cellCompress Value) (cellCompress Value), cellCompress_mul_self,
            Matrix.one_mul]
      _ = cellCompress Value * (cellProj Value outcome' * cellProj Value outcome) *
            cellCompress Value := by
          rw [cellProj, cellProj, diagonal_mul_diagonal, diagonal_mul_diagonal,
            show (fun u : Option Value ↦ (if u = outcome then (1 : ℂ) else 0) *
                if u = outcome' then 1 else 0) =
              fun u ↦ (if u = outcome' then (1 : ℂ) else 0) * if u = outcome then 1 else 0 from
              funext fun u ↦ mul_comm _ _]
      _ = _ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (cellCompress Value) (cellCompress Value), cellCompress_mul_self,
            Matrix.one_mul]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> simp

/-- The decompressed empty-cell projector annihilates the discard of a cell. -/
theorem botCell_mul_discard (outcome : Option Value) :
    botCell Value * Matrix.of (fun u u' ↦ if u' = outcome ∧ u = none then (1 : ℂ) else 0) = 0 := by
  have h : cellProj Value none * (cellCompress Value *
      Matrix.of (fun u u' ↦ if u' = outcome ∧ u = none then (1 : ℂ) else 0)) = 0 := by
    ext u u'
    rw [cellProj, diagonal_mul, Matrix.zero_apply]
    split_ifs with hu
    · subst hu
      rw [one_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [of_apply]
      split_ifs with hw
      · rw [hw.2, cellCompress_none_none, zero_mul]
      · rw [mul_zero]
    · rw [zero_mul]
  show cellCompress Value * cellProj Value none * cellCompress Value * _ = 0
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_zero]

/-- The compressed-basis projector on `some value` sandwiched by the compression:
`P C P = (1 - 1/|Value|) P`. -/
theorem cellProj_mul_cellCompress_mul_cellProj (value : Value) :
    cellProj Value (some value) * cellCompress Value * cellProj Value (some value) =
      (1 - (Fintype.card Value : ℂ)⁻¹) • cellProj Value (some value) := by
  ext u u'
  simp only [cellProj, mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hu : u = some value <;> by_cases hu' : u' = some value
  · subst hu hu'
    simp
  · simp [hu, hu', Ne.symm hu']
  · simp [hu, hu']
  · simp [hu, hu']

/-- **The read error of one cell.** After a read with outcome `some value`, the weight of the
compressed cell away from `some value` is `2 / |Value| - 1 / |Value|²` times the read. -/
theorem readCell_mul_offProj_mul_readCell (value : Value) :
    readCell Value none (some value) * (1 - cellProj Value (some value)) *
        readCell Value none (some value) =
      (2 * (Fintype.card Value : ℂ)⁻¹ - (Fintype.card Value : ℂ)⁻¹ * (Fintype.card Value : ℂ)⁻¹) •
        readCell Value none (some value) := by
  set C := cellCompress Value
  set P := cellProj Value (some value)
  have hCC : C * C = 1 := cellCompress_mul_self Value
  have hPP : P * P = P := cellProj_mul_self (some value)
  have hPCP : P * C * P = (1 - (Fintype.card Value : ℂ)⁻¹) • P :=
    cellProj_mul_cellCompress_mul_cellProj value
  have hR : readCell Value none (some value) = C * P * C := rfl
  rw [hR, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have h₁ : C * P * C * (C * P * C) = C * P * C := by
    calc C * P * C * (C * P * C) = C * P * (C * C) * P * C := by simp only [Matrix.mul_assoc]
      _ = C * P * C := by rw [hCC, Matrix.mul_one, Matrix.mul_assoc C P P, hPP]
  have h₂ : C * P * C * P * (C * P * C) = (1 - (Fintype.card Value : ℂ)⁻¹) ^ 2 • (C * P * C) := by
    calc C * P * C * P * (C * P * C) = C * (P * C * P) * (C * P) * C := by
          simp only [Matrix.mul_assoc]
      _ = (1 - (Fintype.card Value : ℂ)⁻¹) • (C * (P * (C * P)) * C) := by
          rw [hPCP, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = (1 - (Fintype.card Value : ℂ)⁻¹) • ((1 - (Fintype.card Value : ℂ)⁻¹) • (C * P * C)) := by
          rw [← Matrix.mul_assoc P C P, hPCP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [smul_smul, sq]
  rw [h₁, h₂, show (2 * (Fintype.card Value : ℂ)⁻¹ -
      (Fintype.card Value : ℂ)⁻¹ * (Fintype.card Value : ℂ)⁻¹) =
      1 - (1 - (Fintype.card Value : ℂ)⁻¹) ^ 2 by ring, sub_smul, one_smul]

end readCell

/-! ## The cells of the sponge register -/

section sponge

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

variable (Rate Capacity) in
/-- A cell of one of the three databases of the sponge register, in the order of
`SpongeDatabaseRegister`. -/
inductive SpongeCell where
  /-- The cell `block` of `capacityKeyIn`. -/
  | capacityKeyIn (block : Rate)
  /-- The cell `rateMid` of `capacityKeyOut`. -/
  | capacityKeyOut (rateMid : Rate)
  /-- The cell `capacity` of `rateKey`. -/
  | rateKey (capacity : Capacity)
  deriving DecidableEq

/-- The type of the values of a cell. -/
@[reducible]
def SpongeCell.Value : SpongeCell Rate Capacity → Type
  | .capacityKeyIn _ => Capacity
  | .capacityKeyOut _ => Capacity
  | .rateKey _ => Rate

instance (cell : SpongeCell Rate Capacity) : Fintype cell.Value := by
  cases cell <;> assumption

instance (cell : SpongeCell Rate Capacity) : DecidableEq cell.Value := by
  cases cell <;> assumption

instance [Nonempty Rate] [Nonempty Capacity] (cell : SpongeCell Rate Capacity) :
    Nonempty cell.Value := by
  cases cell <;> assumption

/-- The content of a cell of the register. -/
def SpongeDatabaseRegister.cell (register : SpongeDatabaseRegister Rate Capacity) :
    (cell : SpongeCell Rate Capacity) → Option cell.Value
  | .capacityKeyIn block => register.1 block
  | .capacityKeyOut rateMid => register.2.1 rateMid
  | .rateKey capacity => register.2.2 capacity

/-- The register with the cell `cell` set to `value`. -/
def SpongeDatabaseRegister.setCell (register : SpongeDatabaseRegister Rate Capacity) :
    (cell : SpongeCell Rate Capacity) → Option cell.Value → SpongeDatabaseRegister Rate Capacity
  | .capacityKeyIn block, value =>
    (Function.update register.1 block value, register.2.1, register.2.2)
  | .capacityKeyOut rateMid, value =>
    (register.1, Function.update register.2.1 rateMid value, register.2.2)
  | .rateKey capacity, value =>
    (register.1, register.2.1, Function.update register.2.2 capacity value)

@[simp]
theorem SpongeDatabaseRegister.cell_setCell_self (register : SpongeDatabaseRegister Rate Capacity)
    (cell : SpongeCell Rate Capacity) (value : Option cell.Value) :
    (register.setCell cell value).cell cell = value := by
  cases cell <;> simp [SpongeDatabaseRegister.cell, SpongeDatabaseRegister.setCell]

theorem SpongeDatabaseRegister.cell_setCell_of_ne (register : SpongeDatabaseRegister Rate Capacity)
    {cell cell' : SpongeCell Rate Capacity} (h : cell' ≠ cell) (value : Option cell.Value) :
    (register.setCell cell value).cell cell' = register.cell cell' := by
  cases cell <;> cases cell' <;>
    simp_all [SpongeDatabaseRegister.cell, SpongeDatabaseRegister.setCell, Function.update_of_ne]

/-- Two registers agreeing on every cell are equal. -/
theorem SpongeDatabaseRegister.ext_cell {register register' : SpongeDatabaseRegister Rate Capacity}
    (h : ∀ cell, register.cell cell = register'.cell cell) : register = register' := by
  obtain ⟨a, b, c⟩ := register
  obtain ⟨a', b', c'⟩ := register'
  refine Prod.ext (funext fun block ↦ h (.capacityKeyIn block)) (Prod.ext
    (funext fun rateMid ↦ h (.capacityKeyOut rateMid))
    (funext fun capacity ↦ h (.rateKey capacity)))

/-- The operator `M` on the cell `cell` of the sponge register, the identity on the other
cells. -/
noncomputable def spongeCellOp :
    (cell : SpongeCell Rate Capacity) → Matrix (Option cell.Value) (Option cell.Value) ℂ →
      Matrix (SpongeDatabaseRegister Rate Capacity) (SpongeDatabaseRegister Rate Capacity) ℂ
  | .capacityKeyIn block, M =>
    oneCell block M ⊗ₖ (1 : Matrix (Database Rate Capacity × Database Capacity Rate) _ ℂ)
  | .capacityKeyOut rateMid, M =>
    (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      (oneCell rateMid M ⊗ₖ (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ))
  | .rateKey capacity, M =>
    (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ oneCell capacity M)

@[simp]
theorem spongeCellOp_one (cell : SpongeCell Rate Capacity) : spongeCellOp cell 1 = 1 := by
  cases cell <;> simp [spongeCellOp]

@[simp]
theorem spongeCellOp_zero (cell : SpongeCell Rate Capacity) : spongeCellOp cell 0 = 0 := by
  cases cell <;> simp [spongeCellOp]

theorem spongeCellOp_mul (cell : SpongeCell Rate Capacity)
    (M N : Matrix (Option cell.Value) (Option cell.Value) ℂ) :
    spongeCellOp cell M * spongeCellOp cell N = spongeCellOp cell (M * N) := by
  cases cell <;> simp [spongeCellOp, ← mul_kronecker_mul, oneCell_mul]

theorem conjTranspose_spongeCellOp (cell : SpongeCell Rate Capacity)
    (M : Matrix (Option cell.Value) (Option cell.Value) ℂ) :
    (spongeCellOp cell M)ᴴ = spongeCellOp cell Mᴴ := by
  cases cell <;> simp [spongeCellOp, conjTranspose_kronecker, conjTranspose_oneCell]

theorem spongeCellOp_smul (cell : SpongeCell Rate Capacity) (c : ℂ)
    (M : Matrix (Option cell.Value) (Option cell.Value) ℂ) :
    spongeCellOp cell (c • M) = c • spongeCellOp cell M := by
  cases cell <;> simp [spongeCellOp, oneCell_smul, smul_kronecker, kronecker_smul]

theorem spongeCellOp_add (cell : SpongeCell Rate Capacity)
    (M N : Matrix (Option cell.Value) (Option cell.Value) ℂ) :
    spongeCellOp cell (M + N) = spongeCellOp cell M + spongeCellOp cell N := by
  cases cell <;> simp [spongeCellOp, oneCell_add, add_kronecker, kronecker_add]

theorem spongeCellOp_sub (cell : SpongeCell Rate Capacity)
    (M N : Matrix (Option cell.Value) (Option cell.Value) ℂ) :
    spongeCellOp cell (M - N) = spongeCellOp cell M - spongeCellOp cell N := by
  rw [sub_eq_add_neg, spongeCellOp_add, ← neg_one_smul ℂ N, spongeCellOp_smul, neg_one_smul,
    ← sub_eq_add_neg]

theorem spongeCellOp_sum (cell : SpongeCell Rate Capacity) {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Option cell.Value) (Option cell.Value) ℂ) :
    spongeCellOp cell (∑ i ∈ s, M i) = ∑ i ∈ s, spongeCellOp cell (M i) := by
  cases cell <;> simp [spongeCellOp, oneCell_sum, sum_kronecker_left, sum_kronecker_right]

/-- Operators on different cells commute. -/
theorem spongeCellOp_comm {cell cell' : SpongeCell Rate Capacity} (h : cell ≠ cell')
    (M : Matrix (Option cell.Value) (Option cell.Value) ℂ)
    (N : Matrix (Option cell'.Value) (Option cell'.Value) ℂ) :
    spongeCellOp cell M * spongeCellOp cell' N = spongeCellOp cell' N * spongeCellOp cell M := by
  cases cell <;> cases cell' <;>
    simp only [spongeCellOp, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  · rw [oneCell_comm (fun h' ↦ h (congrArg _ h'))]
  · rw [oneCell_comm (fun h' ↦ h (congrArg _ h'))]
  · rw [oneCell_comm (fun h' ↦ h (congrArg _ h'))]

theorem spongeCellOp_capacityKeyIn_apply_ne_zero {block : Rate}
    {M : Matrix (Option Capacity) (Option Capacity) ℂ} {D D' : SpongeDatabaseRegister Rate Capacity}
    (h : spongeCellOp (.capacityKeyIn block) M D D' ≠ 0) :
    (∀ j ≠ block, D.1 j = D'.1 j) ∧ D.2.1 = D'.2.1 ∧ D.2.2 = D'.2.2 := by
  simp only [spongeCellOp, kroneckerMap_apply] at h
  have h₁ := left_ne_zero_of_mul h
  have h₂ := right_ne_zero_of_mul h
  rw [Matrix.one_apply] at h₂
  split_ifs at h₂ with he
  · exact ⟨oneCell_apply_ne_zero h₁, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
  · exact absurd rfl h₂

theorem spongeCellOp_capacityKeyOut_apply_ne_zero {rateMid : Rate}
    {M : Matrix (Option Capacity) (Option Capacity) ℂ} {D D' : SpongeDatabaseRegister Rate Capacity}
    (h : spongeCellOp (.capacityKeyOut rateMid) M D D' ≠ 0) :
    D.1 = D'.1 ∧ (∀ j ≠ rateMid, D.2.1 j = D'.2.1 j) ∧ D.2.2 = D'.2.2 := by
  simp only [spongeCellOp, kroneckerMap_apply] at h
  have h₁ := left_ne_zero_of_mul h
  have h₂ := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have h₃ := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  rw [Matrix.one_apply] at h₁ h₃
  split_ifs at h₁ with he₁
  · split_ifs at h₃ with he₃
    · exact ⟨he₁, oneCell_apply_ne_zero h₂, he₃⟩
    · exact absurd rfl h₃
  · exact absurd rfl h₁

theorem spongeCellOp_rateKey_apply_ne_zero {capacity : Capacity}
    {M : Matrix (Option Rate) (Option Rate) ℂ} {D D' : SpongeDatabaseRegister Rate Capacity}
    (h : spongeCellOp (.rateKey capacity) M D D' ≠ 0) :
    D.1 = D'.1 ∧ D.2.1 = D'.2.1 ∧ ∀ j ≠ capacity, D.2.2 j = D'.2.2 j := by
  simp only [spongeCellOp, kroneckerMap_apply] at h
  have h₁ := left_ne_zero_of_mul h
  have h₂ := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have h₃ := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  rw [Matrix.one_apply] at h₁ h₂
  split_ifs at h₁ with he₁
  · split_ifs at h₂ with he₂
    · exact ⟨he₁, he₂, oneCell_apply_ne_zero h₃⟩
    · exact absurd rfl h₂
  · exact absurd rfl h₁

/-- A nonzero entry of a one-cell operator leaves the other cells unchanged. -/
theorem spongeCellOp_apply_ne_zero {cell : SpongeCell Rate Capacity}
    {M : Matrix (Option cell.Value) (Option cell.Value) ℂ}
    {D D' : SpongeDatabaseRegister Rate Capacity} (h : spongeCellOp cell M D D' ≠ 0)
    (cell' : SpongeCell Rate Capacity) (h' : cell' ≠ cell) : D.cell cell' = D'.cell cell' := by
  cases cell with
  | capacityKeyIn block =>
    obtain ⟨h₁, h₂, h₃⟩ := spongeCellOp_capacityKeyIn_apply_ne_zero h
    cases cell' with
    | capacityKeyIn block' => exact h₁ block' fun hb ↦ h' (congrArg _ hb)
    | capacityKeyOut rateMid' => exact congrFun h₂ rateMid'
    | rateKey capacity' => exact congrFun h₃ capacity'
  | capacityKeyOut rateMid =>
    obtain ⟨h₁, h₂, h₃⟩ := spongeCellOp_capacityKeyOut_apply_ne_zero h
    cases cell' with
    | capacityKeyIn block' => exact congrFun h₁ block'
    | capacityKeyOut rateMid' => exact h₂ rateMid' fun hb ↦ h' (congrArg _ hb)
    | rateKey capacity' => exact congrFun h₃ capacity'
  | rateKey capacity =>
    obtain ⟨h₁, h₂, h₃⟩ := spongeCellOp_rateKey_apply_ne_zero h
    cases cell' with
    | capacityKeyIn block' => exact congrFun h₁ block'
    | capacityKeyOut rateMid' => exact congrFun h₂ rateMid'
    | rateKey capacity' => exact h₃ capacity' fun hb ↦ h' (congrArg _ hb)

/-- A diagonal operator that does not look at the cell commutes with every operator on it. -/
theorem diagonal_mul_spongeCellOp (cell : SpongeCell Rate Capacity)
    (M : Matrix (Option cell.Value) (Option cell.Value) ℂ)
    (g : SpongeDatabaseRegister Rate Capacity → ℂ)
    (hg : ∀ D D', (∀ cell' ≠ cell, D.cell cell' = D'.cell cell') → g D = g D') :
    diagonal g * spongeCellOp cell M = spongeCellOp cell M * diagonal g := by
  ext D D'
  rw [diagonal_mul, mul_diagonal]
  by_cases h : spongeCellOp cell M D D' = 0
  · rw [h, mul_zero, zero_mul]
  · rw [hg D D' (spongeCellOp_apply_ne_zero h), mul_comm]

/-- The projector on the registers whose cell holds `outcome` is a one-cell operator. -/
theorem diagonal_cell_eq_spongeCellOp (cell : SpongeCell Rate Capacity)
    (outcome : Option cell.Value) :
    (diagonal fun D : SpongeDatabaseRegister Rate Capacity ↦
        if D.cell cell = outcome then (1 : ℂ) else 0) =
      spongeCellOp cell (cellProj cell.Value outcome) := by
  cases cell with
  | capacityKeyIn block =>
    show _ = oneCell block (cellProj Capacity outcome) ⊗ₖ
      (1 : Matrix (Database Rate Capacity × Database Capacity Rate) _ ℂ)
    rw [cellProj, ← diagonal_cell_eq_oneCell, ← diagonal_one, diagonal_kronecker_diagonal]
    congr 1
    funext ⟨a, b, c⟩
    simp [SpongeDatabaseRegister.cell]
    exact if_congr Iff.rfl rfl rfl
  | capacityKeyOut rateMid =>
    show _ = (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      (oneCell rateMid (cellProj Capacity outcome) ⊗ₖ
        (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ))
    rw [cellProj, ← diagonal_cell_eq_oneCell, ← diagonal_one, ← diagonal_one,
      diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
    congr 1
    funext ⟨a, b, c⟩
    simp [SpongeDatabaseRegister.cell]
    exact if_congr Iff.rfl rfl rfl
  | rateKey capacity =>
    show _ = (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
        oneCell capacity (cellProj Rate outcome))
    rw [cellProj, ← diagonal_cell_eq_oneCell, ← diagonal_one,
      diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
    congr 1
    funext ⟨a, b, c⟩
    simp [SpongeDatabaseRegister.cell]
    exact if_congr Iff.rfl rfl rfl

theorem posSemidef_spongeCellOp (cell : SpongeCell Rate Capacity)
    {M : Matrix (Option cell.Value) (Option cell.Value) ℂ} (hM : M.PosSemidef) :
    (spongeCellOp cell M).PosSemidef := by
  cases cell with
  | capacityKeyIn block => exact (posSemidef_oneCell _ hM).kronecker PosSemidef.one
  | capacityKeyOut rateMid =>
    exact PosSemidef.one.kronecker ((posSemidef_oneCell _ hM).kronecker PosSemidef.one)
  | rateKey capacity =>
    exact PosSemidef.one.kronecker (PosSemidef.one.kronecker (posSemidef_oneCell _ hM))

variable [AddCommGroup Rate] [AddCommGroup Capacity]

/-- Compressing the three databases carries the decompressed-basis sandwich `C M C` on one cell
to `M` on that cell. -/
theorem compressSpongeDatabases_mul_spongeCellOp_sandwich [Nonempty Rate] [Nonempty Capacity]
    (cell : SpongeCell Rate Capacity) (M : Matrix (Option cell.Value) (Option cell.Value) ℂ) :
    compressSpongeDatabases Rate Capacity *
        spongeCellOp cell (cellCompress cell.Value * M * cellCompress cell.Value) =
      spongeCellOp cell M * compressSpongeDatabases Rate Capacity := by
  cases cell <;>
    simp only [spongeCellOp, compressSpongeDatabases, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, compressAll_mul_oneCell_sandwich]

/-- Compressing the three databases carries `M` on one cell to the sandwich `C M C` on that
cell. -/
theorem compressSpongeDatabases_mul_spongeCellOp [Nonempty Rate] [Nonempty Capacity]
    (cell : SpongeCell Rate Capacity) (M : Matrix (Option cell.Value) (Option cell.Value) ℂ) :
    compressSpongeDatabases Rate Capacity * spongeCellOp cell M =
      spongeCellOp cell (cellCompress cell.Value * M * cellCompress cell.Value) *
        compressSpongeDatabases Rate Capacity := by
  cases cell <;>
    simp only [spongeCellOp, compressSpongeDatabases, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, compressAll_mul_oneCell]

end sponge

end leanSphincs.Quantum

end
