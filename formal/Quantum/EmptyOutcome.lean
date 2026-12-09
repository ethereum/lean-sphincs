module

public import Quantum.HardwiredReadError

@[expose] public section

/-!
# The empty read outcome weighs nothing

Slice S4 of `quantum-security/qrpm-design.md` (§3.3, §3.5), part 8. A read of a cell of the
hardwired runtime (`Quantum/HardwiredRuntime.lean`) that is not hardwired measures the cell in
the decompressed basis, and one of its outcomes is the empty cell `none`
(`Quantum/CellOperators.lean`, `botCell`). On the states the runtime reaches that outcome never
occurs: the physical oracle register has no component along the decompressed empty cell. This
file proves it.

* `botProjector cell` is the projector of the hardwired register on the decompressed empty
  cell `cell`; `NoEmptyCell ρ` says that its potential (`Quantum.potential`) vanishes on `ρ`
  for every cell. The runtime starts in such a state (`noEmptyCell_init`: the compressed empty
  database has no such component, `botCell_apply_none`), and every port keeps it: the sponge
  ports commute with the projector (`hardwiredPort_mul_one_kronecker_botProjector`, through the
  compression, where the decompressed empty cell becomes the compressed one,
  `compressHardwiredRegister_mul_botProjector`, a diagonal that the table oracle leaves alone),
  the reads keep it (`sum_readBlock_botCell`), and hardwiring a cell discards the component
  (`sum_programBlock_le`, from `botCell_mul_discard`). Hence `NoEmptyCell` holds along every
  run of every program (`noEmptyCell_run`, through the generic `tsum_potential_run_le`).
* The branch of a read with the empty outcome has trace at most the potential of
  `botProjector` before it (`potential_one_conj_readPortKraus_le`), hence zero on such states.
* `BadBelowEmpty bad x` is the syntactic shape of a program whose leaves satisfying `bad` all
  lie below a read with the empty outcome. The verifier's program `verifyReads` has it for the
  leaves that stopped reading (`badBelowEmpty_verifyReads`), so those leaves have weight zero
  from any state without empty cells (`potential_one_verifyReads_eq_zero`): the verifier's leaf
  log always determines the trace of its run (`verifyReads_leaf`).

**Status.** Toolkit results about the hardwired runtime and the verifier's program: no security
bound about leanSphincs is stated. No theorem concludes `QuantumStronglyUnforgeableRpm` at this
stage.
-/

open IPFunctor Matrix
open scoped Kronecker ENNReal ComplexOrder MatrixOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## The decompressed empty cell -/

section botCell

variable {Value : Type} [Fintype Value] [DecidableEq Value]

theorem conjTranspose_botCell : (botCell Value)ᴴ = botCell Value :=
  conjTranspose_readCell none none

/-- The decompressed empty cell has no component on the compressed empty cell. -/
theorem botCell_apply_none (u : Option Value) : botCell Value u none = 0 := by
  show (cellCompress Value * cellProj Value none * cellCompress Value) u none = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [cellProj, mul_diagonal]
  by_cases hv : v = none
  · subst hv
    rw [cellCompress_none_none, mul_zero]
  · simp [hv]

variable [Nonempty Value]

theorem botCell_mul_self : botCell Value * botCell Value = botCell Value :=
  readCell_mul_self none none

theorem posSemidef_botCell : (botCell Value).PosSemidef :=
  posSemidef_readCell none none

/-- The compression carries the decompressed empty cell to the compressed one. -/
theorem cellCompress_mul_botCell_mul_cellCompress :
    cellCompress Value * botCell Value * cellCompress Value = cellProj Value none := by
  show cellCompress Value * (cellCompress Value * cellProj Value none * cellCompress Value) *
    cellCompress Value = cellProj Value none
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cellCompress_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, cellCompress_mul_self, Matrix.mul_one]

/-- Two compressed-basis projectors multiply to the projector or to zero. -/
theorem cellProj_mul_cellProj (outcome outcome' : Option Value) :
    cellProj Value outcome * cellProj Value outcome' =
      if outcome = outcome' then cellProj Value outcome else 0 := by
  simp only [cellProj]
  rw [diagonal_mul_diagonal]
  split_ifs with h
  · subst h
    congr 1
    funext u
    split_ifs <;> simp
  · ext u u'
    rw [diagonal_apply, Matrix.zero_apply]
    split_ifs <;> simp_all

/-- A read of a cell that is not hardwired keeps the decompressed empty cell exactly on the
empty outcome. -/
theorem readCell_mul_botCell_mul_readCell (outcome : Option Value) :
    readCell Value none outcome * botCell Value * readCell Value none outcome =
      if outcome = none then botCell Value else 0 := by
  show cellCompress Value * cellProj Value outcome * cellCompress Value *
      (cellCompress Value * cellProj Value none * cellCompress Value) *
      (cellCompress Value * cellProj Value outcome * cellCompress Value) = _
  have hCC := cellCompress_mul_self Value
  calc cellCompress Value * cellProj Value outcome * cellCompress Value *
        (cellCompress Value * cellProj Value none * cellCompress Value) *
        (cellCompress Value * cellProj Value outcome * cellCompress Value)
      = cellCompress Value * cellProj Value outcome * (cellCompress Value * cellCompress Value) *
          cellProj Value none * (cellCompress Value * cellCompress Value) *
          cellProj Value outcome * cellCompress Value := by
        simp only [Matrix.mul_assoc]
    _ = cellCompress Value * (cellProj Value outcome * cellProj Value none *
          cellProj Value outcome) * cellCompress Value := by
        rw [hCC, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [cellProj_mul_cellProj]
        split_ifs with h
        · subst h
          rw [cellProj_mul_self]
          rfl
        · rw [Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]

/-- The discard of a cell content, on one cell: `|none⟩⟨outcome|`. -/
noncomputable def discardCell (outcome : Option Value) : Matrix (Option Value) (Option Value) ℂ :=
  Matrix.of fun u u' ↦ if u' = outcome ∧ u = none then (1 : ℂ) else 0

theorem botCell_mul_discardCell (outcome : Option Value) :
    botCell Value * discardCell outcome = 0 :=
  botCell_mul_discard outcome

/-- The discards of a cell form a complete family: their Gram operators are the projectors. -/
theorem conjTranspose_discardCell_mul_self (outcome : Option Value) :
    (discardCell outcome)ᴴ * discardCell outcome = cellProj Value outcome := by
  ext u u'
  simp only [Matrix.mul_apply, conjTranspose_apply, discardCell, of_apply, cellProj, diagonal_apply]
  rw [Finset.sum_eq_single none (fun w _ hw ↦ by simp [hw]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rcases eq_or_ne u outcome with rfl | hu
  · rcases eq_or_ne u' u with rfl | hu'
    · simp
    · simp [hu', Ne.symm hu']
  · simp [hu]

end botCell

/-! ## The projector on the register -/

section projector

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- A Kronecker product with the identity is block diagonal with constant blocks. -/
theorem kronecker_one_eq_blockDiagonal {Index Block : Type} [Fintype Index] [DecidableEq Index]
    [Fintype Block] [DecidableEq Block] (M : Matrix Index Index ℂ) :
    M ⊗ₖ (1 : Matrix Block Block ℂ) = blockDiagonal fun _ ↦ M := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp [blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply]

variable (Rate Capacity Memory) in
/-- **The projector on the decompressed empty cell** `cell` of the hardwired register. -/
noncomputable def botProjector (cell : SpongeCell Rate Capacity) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  spongeCellOp cell (botCell cell.Value) ⊗ₖ
    (1 : Matrix (HardwiredCells Rate Capacity × Memory) (HardwiredCells Rate Capacity × Memory) ℂ)

variable (Rate Capacity Memory) in
/-- The projector on the compressed empty cell `cell` of the hardwired register. -/
noncomputable def emptyProjector (cell : SpongeCell Rate Capacity) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  spongeCellOp cell (cellProj cell.Value none) ⊗ₖ
    (1 : Matrix (HardwiredCells Rate Capacity × Memory) (HardwiredCells Rate Capacity × Memory) ℂ)

theorem emptyProjector_eq_diagonal (cell : SpongeCell Rate Capacity) :
    emptyProjector Rate Capacity Memory cell =
      diagonal fun s : HardwiredRegister Rate Capacity Memory ↦
        if s.1.cell cell = none then (1 : ℂ) else 0 := by
  rw [emptyProjector, ← diagonal_cell_eq_spongeCellOp, ← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  funext s
  simp

theorem botProjector_eq_blockDiagonal (cell : SpongeCell Rate Capacity) :
    botProjector Rate Capacity Memory cell =
      blockDiagonal fun _ : HardwiredCells Rate Capacity × Memory ↦
        spongeCellOp cell (botCell cell.Value) :=
  kronecker_one_eq_blockDiagonal _

variable [Nonempty Rate] [Nonempty Capacity]

theorem conjTranspose_botProjector_mul_self (cell : SpongeCell Rate Capacity) :
    (botProjector Rate Capacity Memory cell)ᴴ * botProjector Rate Capacity Memory cell =
      botProjector Rate Capacity Memory cell := by
  rw [botProjector, conjTranspose_kronecker, conjTranspose_one, conjTranspose_spongeCellOp,
    conjTranspose_botCell, ← mul_kronecker_mul, spongeCellOp_mul, botCell_mul_self, Matrix.one_mul]

theorem posSemidef_botProjector (cell : SpongeCell Rate Capacity) :
    (botProjector Rate Capacity Memory cell).PosSemidef :=
  (posSemidef_spongeCellOp cell posSemidef_botCell).kronecker PosSemidef.one

/-- The potential of the identity is the trace. -/
theorem potential_one_eq {D : Type} [Fintype D] [DecidableEq D] {A : Type} [Fintype A]
    [DecidableEq A] (ρ : Matrix (A × D) (A × D) ℂ) :
    potential (1 : Matrix D D ℂ) ρ = ENNReal.ofReal ρ.trace.re := by
  rw [potential_eq, conjTranspose_one, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]

variable [AddCommGroup Rate] [AddCommGroup Capacity]

/-- The compression carries the decompressed empty cell to the compressed one. -/
theorem compressHardwiredRegister_mul_botProjector (cell : SpongeCell Rate Capacity) :
    compressHardwiredRegister Rate Capacity Memory * botProjector Rate Capacity Memory cell =
      emptyProjector Rate Capacity Memory cell *
        compressHardwiredRegister Rate Capacity Memory := by
  rw [compressHardwiredRegister, botProjector, emptyProjector, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, compressSpongeDatabases_mul_spongeCellOp,
    cellCompress_mul_botCell_mul_cellCompress]

/-- The compression carries the compressed empty cell to the decompressed one. -/
theorem botProjector_mul_compressHardwiredRegister (cell : SpongeCell Rate Capacity) :
    botProjector Rate Capacity Memory cell * compressHardwiredRegister Rate Capacity Memory =
      compressHardwiredRegister Rate Capacity Memory *
        emptyProjector Rate Capacity Memory cell := by
  rw [compressHardwiredRegister, botProjector, emptyProjector, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, compressSpongeDatabases_mul_spongeCellOp]
  rfl

end projector

/-! ## The sponge ports -/

section sponge

variable {Cell Value Register : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value]
  [DecidableEq Value] [AddCommGroup Value] [Fintype Register] [DecidableEq Register]

/-- A table oracle commutes with every diagonal operator of the table register. -/
theorem tableOracle_mul_one_kronecker_diagonal (read : Register → Cell → Value)
    (d : Register → ℂ) :
    tableOracle read * ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ diagonal d) =
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ diagonal d) * tableOracle read := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  ext ⟨m, t⟩ ⟨m', t'⟩
  rw [mul_diagonal, diagonal_mul, tableOracle_apply]
  by_cases h : (m, t) = tableOracleEquiv read (m', t')
  · have ht : t = t' := by
      rw [tableOracleEquiv_apply] at h
      exact (Prod.mk.inj h).2
    subst ht
    simp [h]
  · simp only [h, ↓reduceIte, zero_mul, mul_zero]

theorem one_kronecker_mul_one_kronecker {Query : Type} [Fintype Query] [DecidableEq Query]
    (M N : Matrix Register Register ℂ) :
    ((1 : Matrix Query Query ℂ) ⊗ₖ M) * ((1 : Matrix Query Query ℂ) ⊗ₖ N) =
      (1 : Matrix Query Query ℂ) ⊗ₖ (M * N) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **A hardwired port commutes with the projector on a decompressed empty cell.** -/
theorem hardwiredPort_mul_one_kronecker_botProjector
    (read : HardwiredRegister Rate Capacity Memory → Cell → Value)
    (cell : SpongeCell Rate Capacity) :
    hardwiredPort read *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ botProjector Rate Capacity Memory cell) =
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ botProjector Rate Capacity Memory cell) *
        hardwiredPort read := by
  have h1 : ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
      compressHardwiredRegister Rate Capacity Memory) *
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ botProjector Rate Capacity Memory cell) =
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ emptyProjector Rate Capacity Memory cell) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
          compressHardwiredRegister Rate Capacity Memory) := by
    rw [one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker,
      compressHardwiredRegister_mul_botProjector]
  have h2 : ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
      botProjector Rate Capacity Memory cell) *
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
        compressHardwiredRegister Rate Capacity Memory) =
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
        compressHardwiredRegister Rate Capacity Memory) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
          emptyProjector Rate Capacity Memory cell) := by
    rw [one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker,
      botProjector_mul_compressHardwiredRegister]
  have h3 : tableOracle read *
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ emptyProjector Rate Capacity Memory cell) =
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ emptyProjector Rate Capacity Memory cell) *
        tableOracle read := by
    rw [emptyProjector_eq_diagonal]
    exact tableOracle_mul_one_kronecker_diagonal read _
  rw [hardwiredPort, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (tableOracle read), h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h2]
  simp only [Matrix.mul_assoc]

/-- The sponge ports of the hardwired runtime commute with the projector on a decompressed
empty cell. -/
theorem spongeHardwired_U_mul_one_kronecker_botProjector (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort) (cell : SpongeCell Rate Capacity) :
    (spongeHardwired Rate Capacity hardwired₀ memory₀).U port *
        ((1 : Matrix (spongeKeyRegister Rate Capacity port)
          (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ botProjector Rate Capacity Memory cell) =
      ((1 : Matrix (spongeKeyRegister Rate Capacity port)
          (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ botProjector Rate Capacity Memory cell) *
        (spongeHardwired Rate Capacity hardwired₀ memory₀).U port := by
  cases port <;> exact hardwiredPort_mul_one_kronecker_botProjector _ cell

/-- **A sponge port keeps the potential of a decompressed empty cell.** -/
theorem potential_botProjector_conj_spongeHardwired_U (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort) (cell : SpongeCell Rate Capacity)
    (σ : Matrix (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory)
      (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory) ℂ) :
    potential (botProjector Rate Capacity Memory cell)
        (MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port) σ) =
      potential (botProjector Rate Capacity Memory cell) σ := by
  have hU : ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port)ᴴ *
      (spongeHardwired Rate Capacity hardwired₀ memory₀).U port = 1 := by
    have := mem_unitaryGroup_iff'.1
      ((spongeHardwired Rate Capacity hardwired₀ memory₀).unitary port)
    rwa [star_eq_conjTranspose] at this
  rw [potential_projector_eq (conjTranspose_botProjector_mul_self _),
    potential_projector_eq (conjTranspose_botProjector_mul_self _), MatrixMap.conj_apply,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← spongeHardwired_U_mul_one_kronecker_botProjector hardwired₀ memory₀ port cell,
    trace_mul_cycle, ← Matrix.mul_assoc, hU, Matrix.one_mul]

end sponge

/-! ## The reads and the programs -/

section classicalPorts

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [Nonempty Rate] [Nonempty Capacity]

/-- The sum of the reads of `cell` sandwiching the decompressed empty cell `cell'`. -/
theorem sum_readBlock_botCell (cell cell' : SpongeCell Rate Capacity)
    (hardwired : HardwiredCells Rate Capacity) :
    ∑ outcome : Option cell.Value,
      (spongeCellOp cell (readCell cell.Value (hardwired.cell cell) outcome))ᴴ *
        spongeCellOp cell' (botCell cell'.Value) *
        spongeCellOp cell (readCell cell.Value (hardwired.cell cell) outcome) =
      spongeCellOp cell' (botCell cell'.Value) := by
  by_cases hc : cell = cell'
  · subst hc
    rcases h : hardwired.cell cell with _ | w
    · simp only [conjTranspose_spongeCellOp, conjTranspose_readCell, spongeCellOp_mul,
        readCell_mul_botCell_mul_readCell, ← spongeCellOp_sum]
      congr 1
      simp
    · have hread : ∀ outcome : Option cell.Value,
          spongeCellOp cell (readCell cell.Value (some w) outcome) =
            if outcome = some w then 1 else 0 := fun outcome ↦ by
        simp only [readCell]
        split_ifs <;> simp
      simp only [hread]
      rw [Finset.sum_eq_single (some w) (fun outcome _ ho ↦ by simp [ho])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
  · have hcomm : ∀ outcome : Option cell.Value,
        spongeCellOp cell' (botCell cell'.Value) *
          spongeCellOp cell (readCell cell.Value (hardwired.cell cell) outcome) =
        spongeCellOp cell (readCell cell.Value (hardwired.cell cell) outcome) *
          spongeCellOp cell' (botCell cell'.Value) := fun outcome ↦
      spongeCellOp_comm (Ne.symm hc) _ _
    calc ∑ outcome : Option cell.Value,
          (spongeCellOp cell (readCell cell.Value (hardwired.cell cell) outcome))ᴴ *
            spongeCellOp cell' (botCell cell'.Value) *
            spongeCellOp cell (readCell cell.Value (hardwired.cell cell) outcome)
        = ∑ outcome : Option cell.Value, spongeCellOp cell' (botCell cell'.Value) *
            spongeCellOp cell (readCell cell.Value (hardwired.cell cell) outcome) :=
          Finset.sum_congr rfl fun outcome _ ↦ by
            rw [conjTranspose_spongeCellOp, conjTranspose_readCell, Matrix.mul_assoc, hcomm,
              ← Matrix.mul_assoc, spongeCellOp_mul, readCell_mul_self]
      _ = _ := by rw [← Finset.mul_sum, ← spongeCellOp_sum, sum_readCell, spongeCellOp_one,
            Matrix.mul_one]

/-- **The reads keep the decompressed empty cells.** -/
theorem sum_conjTranspose_readKraus_mul_botProjector (cell : SpongeCell Rate Capacity)
    (update : Memory → Option cell.Value → Memory) (cell' : SpongeCell Rate Capacity) :
    ∑ r : Option cell.Value × Memory, (readKraus cell update r)ᴴ *
        botProjector Rate Capacity Memory cell' * readKraus cell update r =
      botProjector Rate Capacity Memory cell' := by
  have hP : ∀ b : HardwiredCells Rate Capacity × Memory,
      (spongeCellOp cell' (botCell cell'.Value))ᴴ * spongeCellOp cell' (botCell cell'.Value) =
        spongeCellOp cell' (botCell cell'.Value) := fun _ ↦ by
    rw [conjTranspose_spongeCellOp, conjTranspose_botCell, spongeCellOp_mul, botCell_mul_self]
  calc ∑ r : Option cell.Value × Memory, (readKraus cell update r)ᴴ *
        botProjector Rate Capacity Memory cell' * readKraus cell update r
      = ∑ r : Option cell.Value × Memory, blockDiagonal
          fun b : HardwiredCells Rate Capacity × Memory ↦ if b.2 = r.2 then
            (spongeCellOp cell (readCell cell.Value (b.1.cell cell) r.1))ᴴ *
              spongeCellOp cell' (botCell cell'.Value) *
              spongeCellOp cell (readCell cell.Value (b.1.cell cell) r.1) else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [readKraus, botProjector_eq_blockDiagonal,
            conjTranspose_classicalKraus_mul_blockDiagonal_mul _ _ _
            (fun b b' hb hb' h ↦ Prod.ext (Prod.mk.inj h).1 (hb.trans hb'.symm)) _ hP]
    _ = blockDiagonal fun b : HardwiredCells Rate Capacity × Memory ↦
          ∑ outcome : Option cell.Value,
            (spongeCellOp cell (readCell cell.Value (b.1.cell cell) outcome))ᴴ *
              spongeCellOp cell' (botCell cell'.Value) *
              spongeCellOp cell (readCell cell.Value (b.1.cell cell) outcome) := by
        rw [sum_blockDiagonal]
        congr 1
        funext b
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun outcome _ ↦ by
          rw [Finset.sum_ite_eq]
          simp
    _ = _ := by
        rw [botProjector_eq_blockDiagonal]
        congr 1
        funext b
        exact sum_readBlock_botCell cell cell' b.1

/-- The potentials of a decompressed empty cell after a read add up to at most the potential
before. -/
theorem tsum_potential_botProjector_readKraus_le (cell : SpongeCell Rate Capacity)
    (update : Memory → Option cell.Value → Memory) (cell' : SpongeCell Rate Capacity)
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    ∑' r : Option cell.Value × Memory, potential (botProjector Rate Capacity Memory cell')
        (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus cell update r) σ) ≤
      potential (botProjector Rate Capacity Memory cell') σ := by
  have h := tsum_potential_conj_le (readKraus cell update)
    (Q' := fun _ ↦ botProjector Rate Capacity Memory cell')
    (fun _ ↦ conjTranspose_botProjector_mul_self _) (conjTranspose_botProjector_mul_self _)
    (le_refl (0 : ℝ)) (by
      rw [Complex.ofReal_zero, zero_smul, add_zero]
      exact le_of_eq (sum_conjTranspose_readKraus_mul_botProjector cell update cell')) hσ
  simpa using h

/-- **A read port keeps the decompressed empty cells.** -/
theorem tsum_potential_botProjector_readPortKraus_le (port : ReadPort Rate Capacity Memory)
    (cell : SpongeCell Rate Capacity)
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    ∑' r, potential (botProjector Rate Capacity Memory cell)
        (MatrixMap.conj (readPortKraus port r) σ) ≤
      potential (botProjector Rate Capacity Memory cell) σ := by
  cases port with
  | readCapacityKeyIn block update =>
    simp only [readPortKraus, readKrausCapacityKeyIn_eq_readKraus]
    exact tsum_potential_botProjector_readKraus_le (.capacityKeyIn block) update cell hσ
  | readCapacityKeyOut rateMid update =>
    simp only [readPortKraus, readKrausCapacityKeyOut_eq_readKraus]
    exact tsum_potential_botProjector_readKraus_le (.capacityKeyOut rateMid) update cell hσ
  | readRateKey capacity update =>
    simp only [readPortKraus, readKrausRateKey_eq_readKraus]
    exact tsum_potential_botProjector_readKraus_le (.rateKey capacity) update cell hσ

/-- **The empty outcome of a read weighs at most the decompressed empty cell before it.** -/
theorem potential_one_conj_readKraus_none_le (cell : SpongeCell Rate Capacity)
    (update : Memory → Option cell.Value → Memory) (memory : Memory)
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    potential (1 : Matrix (HardwiredRegister Rate Capacity Memory)
        (HardwiredRegister Rate Capacity Memory) ℂ)
        (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus cell update (none, memory)) σ) ≤
      potential (botProjector Rate Capacity Memory cell) σ := by
  rw [potential_conj_one_kronecker (by rw [conjTranspose_one, Matrix.one_mul]),
    potential_projector_eq (conjTranspose_botProjector_mul_self _)]
  refine ENNReal.ofReal_le_ofReal (trace_re_one_kronecker_mul_mono ?_ hσ)
  rw [Matrix.mul_one, readKraus, conjTranspose_classicalKraus_mul_self _ _ _
    (fun b b' hb hb' h ↦ Prod.ext (Prod.mk.inj h).1 (hb.trans hb'.symm)),
    botProjector_eq_blockDiagonal]
  refine blockDiagonal_le_blockDiagonal fun b ↦ ?_
  have hbot : (0 : Matrix (SpongeDatabaseRegister Rate Capacity)
      (SpongeDatabaseRegister Rate Capacity) ℂ) ≤ spongeCellOp cell (botCell cell.Value) :=
    Matrix.nonneg_iff_posSemidef.2 (posSemidef_spongeCellOp cell posSemidef_botCell)
  split_ifs
  · rw [conjTranspose_spongeCellOp, conjTranspose_readCell, spongeCellOp_mul, readCell_mul_self]
    rcases h : b.1.cell cell with _ | w
    · exact le_rfl
    · simp only [readCell, reduceCtorEq, ↓reduceIte, spongeCellOp_zero]
      exact hbot
  · exact hbot

/-- The empty outcome of a read port weighs at most the decompressed empty cell of the port's
cell before it. -/
theorem potential_one_conj_readPortKraus_le (port : ReadPort Rate Capacity Memory)
    (r : port.Result) (hr : port.outcome r = none)
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    potential (1 : Matrix (HardwiredRegister Rate Capacity Memory)
        (HardwiredRegister Rate Capacity Memory) ℂ) (MatrixMap.conj (readPortKraus port r) σ) ≤
      potential (botProjector Rate Capacity Memory port.cell) σ := by
  cases port with
  | readCapacityKeyIn block update =>
    obtain ⟨outcome, memory⟩ := r
    simp only [ReadPort.outcome] at hr
    subst hr
    simp only [readPortKraus, readKrausCapacityKeyIn_eq_readKraus, ReadPort.cell]
    exact potential_one_conj_readKraus_none_le (.capacityKeyIn block) update memory hσ
  | readCapacityKeyOut rateMid update =>
    obtain ⟨outcome, memory⟩ := r
    simp only [ReadPort.outcome] at hr
    subst hr
    simp only [readPortKraus, readKrausCapacityKeyOut_eq_readKraus, ReadPort.cell]
    exact potential_one_conj_readKraus_none_le (.capacityKeyOut rateMid) update memory hσ
  | readRateKey capacity update =>
    obtain ⟨outcome, memory⟩ := r
    simp only [ReadPort.outcome] at hr
    subst hr
    simp only [readPortKraus, readKrausRateKey_eq_readKraus, ReadPort.cell]
    exact potential_one_conj_readKraus_none_le (.rateKey capacity) update memory hσ

/-- The Kraus operator of hardwiring `cell` to `value` with outcome `r = (old content, old
hardwired value)`, as a classical Kraus operator acting by the one-cell discard. -/
noncomputable def programKraus (cell : SpongeCell Rate Capacity) (value : cell.Value)
    (r : Option cell.Value × Option cell.Value) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.1.cell cell = r.2)
    (fun b ↦ (b.1.setCell cell (some value), b.2))
    fun _ ↦ spongeCellOp cell (discardCell r.1)

theorem programKrausCapacityKeyIn_eq_programKraus (block : Rate) (value : Capacity)
    (r : Option Capacity × Option Capacity) :
    programKrausCapacityKeyIn (Memory := Memory) block value r =
      programKraus (.capacityKeyIn block) value r := by
  ext s' s
  rw [programKrausCapacityKeyIn, programKraus, classicalKraus_apply, classicalKraus_apply,
    cellDiscard_eq_oneCell]
  rfl

theorem programKrausCapacityKeyOut_eq_programKraus (rateMid : Rate) (value : Capacity)
    (r : Option Capacity × Option Capacity) :
    programKrausCapacityKeyOut (Memory := Memory) rateMid value r =
      programKraus (.capacityKeyOut rateMid) value r := by
  ext s' s
  rw [programKrausCapacityKeyOut, programKraus, classicalKraus_apply, classicalKraus_apply,
    cellDiscard_eq_oneCell]
  rfl

theorem programKrausRateKey_eq_programKraus (capacity : Capacity) (value : Rate)
    (r : Option Rate × Option Rate) :
    programKrausRateKey (Memory := Memory) capacity value r =
      programKraus (.rateKey capacity) value r := by
  ext s' s
  rw [programKrausRateKey, programKraus, classicalKraus_apply, classicalKraus_apply,
    cellDiscard_eq_oneCell]
  rfl

/-- The sum of the discards of `cell` sandwiching the decompressed empty cell `cell'`: the
cell itself loses the component, the others keep it. -/
theorem sum_programBlock_le (cell cell' : SpongeCell Rate Capacity) :
    ∑ outcome : Option cell.Value, (spongeCellOp cell (discardCell outcome))ᴴ *
        spongeCellOp cell' (botCell cell'.Value) * spongeCellOp cell (discardCell outcome) ≤
      spongeCellOp cell' (botCell cell'.Value) := by
  have hbot : (0 : Matrix (SpongeDatabaseRegister Rate Capacity)
      (SpongeDatabaseRegister Rate Capacity) ℂ) ≤ spongeCellOp cell' (botCell cell'.Value) :=
    Matrix.nonneg_iff_posSemidef.2 (posSemidef_spongeCellOp cell' posSemidef_botCell)
  by_cases hc : cell = cell'
  · subst hc
    refine le_of_eq_of_le (Finset.sum_eq_zero fun outcome _ ↦ ?_) hbot
    rw [conjTranspose_spongeCellOp, spongeCellOp_mul, spongeCellOp_mul, Matrix.mul_assoc,
      botCell_mul_discardCell, Matrix.mul_zero, spongeCellOp_zero]
  · refine le_of_eq ?_
    have hcomm : ∀ M : Matrix (Option cell.Value) (Option cell.Value) ℂ,
        spongeCellOp cell' (botCell cell'.Value) * spongeCellOp cell M =
          spongeCellOp cell M * spongeCellOp cell' (botCell cell'.Value) := fun M ↦
      spongeCellOp_comm (Ne.symm hc) _ _
    calc ∑ outcome : Option cell.Value, (spongeCellOp cell (discardCell outcome))ᴴ *
          spongeCellOp cell' (botCell cell'.Value) * spongeCellOp cell (discardCell outcome)
        = ∑ outcome : Option cell.Value, spongeCellOp cell' (botCell cell'.Value) *
            spongeCellOp cell (cellProj cell.Value outcome) :=
          Finset.sum_congr rfl fun outcome _ ↦ by
            rw [conjTranspose_spongeCellOp, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc,
              spongeCellOp_mul, conjTranspose_discardCell_mul_self]
            exact (hcomm _).symm
      _ = _ := by
          rw [← Finset.mul_sum, ← spongeCellOp_sum, sum_cellProj, spongeCellOp_one, Matrix.mul_one]

/-- **Hardwiring a cell keeps the decompressed empty cells**, discarding the cell's own. -/
theorem sum_conjTranspose_programKraus_mul_botProjector_le (cell : SpongeCell Rate Capacity)
    (value : cell.Value) (cell' : SpongeCell Rate Capacity) :
    ∑ r : Option cell.Value × Option cell.Value, (programKraus (Memory := Memory) cell value r)ᴴ *
        botProjector Rate Capacity Memory cell' * programKraus cell value r ≤
      botProjector Rate Capacity Memory cell' := by
  have hP : ∀ b : HardwiredCells Rate Capacity × Memory,
      (spongeCellOp cell' (botCell cell'.Value))ᴴ * spongeCellOp cell' (botCell cell'.Value) =
        spongeCellOp cell' (botCell cell'.Value) := fun _ ↦ by
    rw [conjTranspose_spongeCellOp, conjTranspose_botCell, spongeCellOp_mul, botCell_mul_self]
  have hmove : ∀ r : Option cell.Value × Option cell.Value,
      ∀ b b' : HardwiredCells Rate Capacity × Memory, b.1.cell cell = r.2 → b'.1.cell cell = r.2 →
      (b.1.setCell cell (some value), b.2) = (b'.1.setCell cell (some value), b'.2) → b = b' := by
    intro r b b' hb hb' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine Prod.ext (SpongeDatabaseRegister.ext_cell fun c ↦ ?_) h₂
    by_cases hc : c = cell
    · subst hc
      rw [hb, hb']
    · have := congrArg (fun R : SpongeDatabaseRegister Rate Capacity ↦ R.cell c) h₁
      simpa only [SpongeDatabaseRegister.cell_setCell_of_ne _ hc] using this
  calc ∑ r : Option cell.Value × Option cell.Value,
        (programKraus (Memory := Memory) cell value r)ᴴ *
          botProjector Rate Capacity Memory cell' * programKraus cell value r
      = ∑ r : Option cell.Value × Option cell.Value, blockDiagonal
          fun b : HardwiredCells Rate Capacity × Memory ↦ if b.1.cell cell = r.2 then
            (spongeCellOp cell (discardCell r.1))ᴴ * spongeCellOp cell' (botCell cell'.Value) *
              spongeCellOp cell (discardCell r.1) else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [programKraus, botProjector_eq_blockDiagonal,
            conjTranspose_classicalKraus_mul_blockDiagonal_mul _ _ _ (hmove r) _ hP]
    _ = blockDiagonal fun _ : HardwiredCells Rate Capacity × Memory ↦
          ∑ outcome : Option cell.Value, (spongeCellOp cell (discardCell outcome))ᴴ *
            spongeCellOp cell' (botCell cell'.Value) * spongeCellOp cell (discardCell outcome) := by
        rw [sum_blockDiagonal]
        congr 1
        funext b
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun outcome _ ↦ by
          rw [Finset.sum_ite_eq]
          simp
    _ ≤ _ := by
        rw [botProjector_eq_blockDiagonal]
        exact blockDiagonal_le_blockDiagonal fun _ ↦ sum_programBlock_le cell cell'

theorem tsum_potential_botProjector_programKraus_le (cell : SpongeCell Rate Capacity)
    (value : cell.Value) (cell' : SpongeCell Rate Capacity)
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    ∑' r : Option cell.Value × Option cell.Value,
      potential (botProjector Rate Capacity Memory cell')
        (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ programKraus cell value r) σ) ≤
      potential (botProjector Rate Capacity Memory cell') σ := by
  have h := tsum_potential_conj_le (programKraus (Memory := Memory) cell value)
    (Q' := fun _ ↦ botProjector Rate Capacity Memory cell')
    (fun _ ↦ conjTranspose_botProjector_mul_self _) (conjTranspose_botProjector_mul_self _)
    (le_refl (0 : ℝ)) (by
      rw [Complex.ofReal_zero, zero_smul, add_zero]
      exact sum_conjTranspose_programKraus_mul_botProjector_le cell value cell') hσ
  simpa using h

/-- **A program port keeps the decompressed empty cells.** -/
theorem tsum_potential_botProjector_programPortKraus_le (port : ProgramPort Rate Capacity)
    (cell : SpongeCell Rate Capacity)
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    ∑' r, potential (botProjector Rate Capacity Memory cell)
        (MatrixMap.conj (programPortKraus port r) σ) ≤
      potential (botProjector Rate Capacity Memory cell) σ := by
  cases port with
  | programCapacityKeyIn block value =>
    simp only [programPortKraus, programKrausCapacityKeyIn_eq_programKraus]
    exact tsum_potential_botProjector_programKraus_le (.capacityKeyIn block) value cell hσ
  | programCapacityKeyOut rateMid value =>
    simp only [programPortKraus, programKrausCapacityKeyOut_eq_programKraus]
    exact tsum_potential_botProjector_programKraus_le (.capacityKeyOut rateMid) value cell hσ
  | programRateKey capacity value =>
    simp only [programPortKraus, programKrausRateKey_eq_programKraus]
    exact tsum_potential_botProjector_programKraus_le (.rateKey capacity) value cell hσ

end classicalPorts

/-! ## Potentials along a run -/

section run

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {X : QReg → Type w}

/-- **A potential that no step raises is not raised by any run.** -/
theorem tsum_potential_run_le (Q : Matrix R.D R.D ℂ)
    (hstep : ∀ (port : spec.Port) (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      σ.PosSemidef → ∑' r, potential Q ((R.step port).branch r σ) ≤ potential Q σ)
    {A : QReg} (x : QuantumComp L spec X A) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : ρ.PosSemidef) :
    ∑' p : Σ u, X u, potential Q ((R.run I x).branch p ρ) ≤ potential Q ρ := by
  induction x using QuantumComp.inductionOn with
  | pure B y =>
    rw [run_pure, tsum_eq_single (⟨_, y⟩ : Σ u, X u) fun p hp ↦ by
        rw [DSubInstrument.branch_ret_of_ne _ hp, LinearMap.zero_apply]
        simp [potential],
      DSubInstrument.branch_ret_self, LinearMap.id_apply]
  | primBind B o k ih =>
    have hρb := fun b ↦ ((I o).frame R.D).posSemidef_branch_apply b hρ
    have hL : ∀ p : Σ u, X u, potential Q ((R.run I (QuantumComp.primBind o k)).branch p ρ) =
        ∑' b, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)) := fun p ↦ by
      rw [run_primBind, DSubInstrument.branch_bind_apply]
      exact potential_tsum _ ((((I o).frame R.D).isCPTNIFamily.comp_eval
        (fun b ↦ (R.run I (k b)).isCPTNIFamily) p).summable_apply ρ)
        fun b ↦ (R.run I (k b)).posSemidef_branch_apply p (hρb b)
    simp only [hL]
    rw [tsum_comm]
    exact (tsum_le_tsum fun b ↦ ih b (hρb b)).trans (tsum_potential_frame_le _ (I o) hρ)
  | queryBind B port E ℓ k ih =>
    have hρr := fun r ↦ (R.queryStep port E ℓ).posSemidef_branch_apply r hρ
    have hL : ∀ p : Σ u, X u,
        potential Q ((R.run I (QuantumComp.queryBind port E ℓ k)).branch p ρ) =
        ∑' r, potential Q ((R.run I (k r)).branch p ((R.queryStep port E ℓ).branch r ρ)) :=
      fun p ↦ by
        rw [run_queryBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum _ (((R.queryStep port E ℓ).isCPTNIFamily.comp_eval
          (fun r ↦ (R.run I (k r)).isCPTNIFamily) p).summable_apply ρ)
          fun r ↦ (R.run I (k r)).posSemidef_branch_apply p (hρr r)
    simp only [hL]
    rw [tsum_comm]
    refine (tsum_le_tsum fun r ↦ ih r (hρr r)).trans ?_
    have h := hstep port (callInput ℓ R.D ρ) (posSemidef_callInput ℓ hρ)
    rw [potential_callInput] at h
    exact (le_of_eq (tsum_congr fun r ↦ potential_queryStep R Q port E ℓ r ρ)).trans h

/-- A vanishing potential that no step raises vanishes at every leaf of every run. -/
theorem potential_run_eq_zero (Q : Matrix R.D R.D ℂ)
    (hstep : ∀ (port : spec.Port) (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      σ.PosSemidef → ∑' r, potential Q ((R.step port).branch r σ) ≤ potential Q σ)
    {A : QReg} (x : QuantumComp L spec X A) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : ρ.PosSemidef) (h : potential Q ρ = 0) (p : Σ u, X u) :
    potential Q ((R.run I x).branch p ρ) = 0 :=
  le_antisymm ((le_tsum (fun p ↦ potential Q ((R.run I x).branch p ρ)) p).trans
    ((tsum_potential_run_le R I Q hstep x hρ).trans_eq h)) zero_le

end run

/-! ## No empty cell along a run of the hardwired runtime -/

section noEmptyCell

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

variable (Rate Capacity Memory) in
/-- **No decompressed empty cell**: the potential of every `botProjector` vanishes. -/
def NoEmptyCell {A : Type} [Fintype A]
    (ρ : Matrix (A × HardwiredRegister Rate Capacity Memory)
      (A × HardwiredRegister Rate Capacity Memory) ℂ) : Prop :=
  ∀ cell : SpongeCell Rate Capacity, potential (botProjector Rate Capacity Memory cell) ρ = 0

/-- The decompressed empty cell has no component on the empty databases. -/
theorem spongeCellOp_botCell_apply_empty (cell : SpongeCell Rate Capacity)
    (D : SpongeDatabaseRegister Rate Capacity) :
    spongeCellOp cell (botCell cell.Value) D
      (Database.empty, Database.empty, Database.empty) = 0 := by
  cases cell <;> simp [spongeCellOp, kroneckerMap_apply, oneCell_apply, Database.empty,
    botCell_apply_none]

variable [Nonempty Rate] [Nonempty Capacity]

/-- The start of the hardwired runtime has no decompressed empty cell. -/
theorem botProjector_mul_basis_hardwiredStart (cell : SpongeCell Rate Capacity)
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    botProjector Rate Capacity Memory cell *
      (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix = 0 := by
  rw [SubState.matrix_basis]
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    rw [mul_one, botProjector, kroneckerMap_apply, spongeCellOp_botCell_apply_empty, zero_mul]
  · rw [mul_zero]

/-- **The hardwired runtime starts without decompressed empty cells.** -/
theorem noEmptyCell_init {A : Type} [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ)
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    NoEmptyCell Rate Capacity Memory
      (ρ ⊗ₖ (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix) := fun cell ↦ by
  rw [potential, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply, ← mul_kronecker_mul,
    botProjector_mul_basis_hardwiredStart, kronecker_zero, Matrix.zero_mul, trace_zero,
    Complex.zero_re, ENNReal.ofReal_zero]

variable [AddCommGroup Rate] [AddCommGroup Capacity] (hardwired₀ : HardwiredCells Rate Capacity)
  (memory₀ : Memory)

/-- **No port of the hardwired runtime raises the potential of a decompressed empty cell.** -/
theorem tsum_potential_botProjector_step_le (cell : SpongeCell Rate Capacity)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
        (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D)
      ((hardwiredSpec Rate Capacity Memory).In port ×
        (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D) ℂ) (hσ : σ.PosSemidef) :
    ∑' r, potential (botProjector Rate Capacity Memory cell)
        (((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step port).branch r σ) ≤
      potential (botProjector Rate Capacity Memory cell) σ := by
  rcases port with (p | c) | c
  · have hs : ∑' r : Unit, potential (botProjector Rate Capacity Memory cell)
        (((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step (.inl (.inl p))).branch
          r σ) =
        potential (botProjector Rate Capacity Memory cell)
          (MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U p) σ) := by
      rw [tsum_fintype, Fintype.sum_unique, spongeHardwiredRuntime_step_sponge]
      rfl
    exact hs.trans_le
      (le_of_eq (potential_botProjector_conj_spongeHardwired_U hardwired₀ memory₀ p cell σ))
  · have hs : ∑' r : c.Result, potential (botProjector Rate Capacity Memory cell)
        (((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step (.inl (.inr c))).branch
          r σ) =
        ∑' r : c.Result, potential (botProjector Rate Capacity Memory cell)
          (MatrixMap.conj (readPortKraus c r) σ) :=
      tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_read]; rfl
    exact hs.trans_le (tsum_potential_botProjector_readPortKraus_le c cell hσ)
  · have hs : ∑' r : c.Result, potential (botProjector Rate Capacity Memory cell)
        (((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step (.inr c)).branch r σ) =
        ∑' r : c.Result, potential (botProjector Rate Capacity Memory cell)
          (MatrixMap.conj (programPortKraus c r) σ) :=
      tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_program]; rfl
    exact hs.trans_le (tsum_potential_botProjector_programPortKraus_le c cell hσ)

variable {L : LocalSig.{u, v}} (I : L.Interp) {X : QReg → Type w}

/-- **No run of the hardwired runtime creates a decompressed empty cell.** -/
theorem noEmptyCell_run {A : QReg} (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    {ρ : Matrix (A × (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D)
      (A × (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D) ℂ} (hρ : ρ.PosSemidef)
    (hρb : NoEmptyCell Rate Capacity Memory ρ) (p : Σ u, X u) :
    NoEmptyCell Rate Capacity Memory
      (((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).run I x).branch p ρ) :=
  fun cell ↦ potential_run_eq_zero (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀) I
    (botProjector Rate Capacity Memory cell)
    (fun port σ hσ ↦ tsum_potential_botProjector_step_le hardwired₀ memory₀ cell port σ hσ) x hρ
    (hρb cell) p

end noEmptyCell

/-! ## Leaves below an empty outcome -/

section badBelowEmpty

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  {L : LocalSig.{u, v}} {B : QReg} {α β : Type w}

/-- **Leaves below an empty outcome.** `BadBelowEmpty bad x`: the program `x` calls only read
ports, and every leaf `a` with `bad a` lies below a read whose outcome was empty. -/
inductive BadBelowEmpty (bad : α → Prop) :
    {A : QReg} → QuantumComp L (hardwiredSpec Rate Capacity Memory) (QuantumComp₂.Leaf B α) A →
      Prop
  /-- A leaf that is not bad. -/
  | pure (a : α) (h : ¬ bad a) :
      BadBelowEmpty bad (QuantumComp.pure (⟨rfl, a⟩ : QuantumComp₂.Leaf B α B))
  /-- A local operation. -/
  | primBind {A : QReg} (o : L.Op A)
      (k : (b : L.Outcome o) → QuantumComp L (hardwiredSpec Rate Capacity Memory)
        (QuantumComp₂.Leaf B α) (L.next o b))
      (ih : ∀ b, BadBelowEmpty bad (k b)) : BadBelowEmpty bad (QuantumComp.primBind o k)
  /-- A read: nothing is required below its empty outcome. -/
  | read {A : QReg} (port : ReadPort Rate Capacity Memory) (E : QReg)
      (ℓ : A ≃ (hardwiredSpec Rate Capacity Memory).In (.inl (.inr port)) × E)
      (k : (hardwiredSpec Rate Capacity Memory).Result (.inl (.inr port)) →
        QuantumComp L (hardwiredSpec Rate Capacity Memory) (QuantumComp₂.Leaf B α)
          (QReg.of ((hardwiredSpec Rate Capacity Memory).Out (.inl (.inr port)) × E)))
      (ih : ∀ r, port.outcome r ≠ none → BadBelowEmpty bad (k r)) :
      BadBelowEmpty bad (QuantumComp.queryBind (.inl (.inr port)) E ℓ k)

theorem BadBelowEmpty.bind {bad₁ : α → Prop} {bad : β → Prop} {A C : QReg}
    {x : QuantumComp₂ L (hardwiredSpec Rate Capacity Memory) A B α}
    {k : α → QuantumComp₂ L (hardwiredSpec Rate Capacity Memory) B C β}
    (h : BadBelowEmpty bad₁ x) (hk : ∀ a, ¬ bad₁ a → BadBelowEmpty bad (k a)) :
    BadBelowEmpty bad (x.bind k) := by
  induction h with
  | pure a ha => exact hk a ha
  | primBind o k' _ ih => exact .primBind o (fun b ↦ QuantumComp₂.bind (k' b) k) ih
  | read port E ℓ k' _ ih =>
    exact .read port E ℓ (fun r ↦ QuantumComp₂.bind (k' r) k) fun r hr ↦ ih r hr

theorem BadBelowEmpty.map {bad₁ : α → Prop} {bad : β → Prop} {A : QReg}
    {x : QuantumComp₂ L (hardwiredSpec Rate Capacity Memory) A B α} (f : α → β)
    (h : BadBelowEmpty bad₁ x) (hf : ∀ a, bad (f a) → bad₁ a) :
    BadBelowEmpty bad (x.map f) := by
  rw [QuantumComp₂.map_eq_bind_pure]
  exact h.bind fun a ha ↦ .pure _ fun hb ↦ ha (hf a hb)

variable (R : QuantumRuntime (hardwiredSpec Rate Capacity Memory)) (I : L.Interp)

/-- **The leaves below an empty outcome weigh nothing, for any runtime** whose ports keep the
projectors `Bot cell` at zero potential and whose reads with the empty outcome weigh at most
the potential of `Bot` on the port's cell. -/
theorem potential_one_run_eq_zero_of_badBelowEmpty
    (Bot : SpongeCell Rate Capacity → Matrix R.D R.D ℂ)
    (hbot : ∀ (port : (hardwiredSpec Rate Capacity Memory).Port)
      (σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port × R.D)
        ((hardwiredSpec Rate Capacity Memory).In port × R.D) ℂ), σ.PosSemidef →
      ∀ cell, ∑' r, potential (Bot cell) ((R.step port).branch r σ) ≤ potential (Bot cell) σ)
    (hnone : ∀ (port : ReadPort Rate Capacity Memory) (r : port.Result), port.outcome r = none →
      ∀ σ : Matrix ((hardwiredSpec Rate Capacity Memory).In (.inl (.inr port)) × R.D)
        ((hardwiredSpec Rate Capacity Memory).In (.inl (.inr port)) × R.D) ℂ, σ.PosSemidef →
      potential (1 : Matrix R.D R.D ℂ) ((R.step (.inl (.inr port))).branch r σ) ≤
        potential (Bot port.cell) σ)
    {bad : α → Prop} {A : QReg}
    {x : QuantumComp L (hardwiredSpec Rate Capacity Memory) (QuantumComp₂.Leaf B α) A}
    (hx : BadBelowEmpty bad x) :
    ∀ {ρ : Matrix (A × R.D) (A × R.D) ℂ}, ρ.PosSemidef → (∀ cell, potential (Bot cell) ρ = 0) →
    ∀ p : Σ u, QuantumComp₂.Leaf B α u, bad p.2.2 →
    potential (1 : Matrix R.D R.D ℂ) ((R.run I x).branch p ρ) = 0 := by
  induction hx with
  | pure a ha =>
    intro ρ hρ hρb p hp
    by_cases hpa : p = ⟨B, rfl, a⟩
    · subst hpa
      exact absurd hp ha
    · rw [run_pure, DSubInstrument.branch_ret_of_ne _ hpa, LinearMap.zero_apply]
      simp [potential]
  | @primBind A o k _ ih =>
    intro ρ hρ hρb p hp
    have hρb' : ∀ b cell, potential (Bot cell) (((I o).frame R.D).branch b ρ) = 0 :=
      fun b cell ↦ le_antisymm ((le_tsum (fun b ↦ potential (Bot cell)
        (((I o).frame R.D).branch b ρ)) b).trans
        ((tsum_potential_frame_le _ (I o) hρ).trans_eq (hρb cell))) zero_le
    have hL : potential (1 : Matrix R.D R.D ℂ) ((R.run I (QuantumComp.primBind o k)).branch p ρ) =
        ∑' b, potential (1 : Matrix R.D R.D ℂ)
          ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)) := by
      rw [run_primBind, DSubInstrument.branch_bind_apply]
      exact potential_tsum _ ((((I o).frame R.D).isCPTNIFamily.comp_eval
        (fun b ↦ (R.run I (k b)).isCPTNIFamily) p).summable_apply ρ)
        fun b ↦ (R.run I (k b)).posSemidef_branch_apply p
          (((I o).frame R.D).posSemidef_branch_apply b hρ)
    rw [hL]
    exact tsum_eq_zero_iff.2 fun b ↦
      ih b (((I o).frame R.D).posSemidef_branch_apply b hρ) (hρb' b) p hp
  | @read A port E ℓ k _ ih =>
    intro ρ hρ hρb p hp
    have hρr := fun r ↦ (R.queryStep (.inl (.inr port)) E ℓ).posSemidef_branch_apply r hρ
    have hσ := posSemidef_callInput ℓ hρ
    have hσb : ∀ cell, potential (Bot cell) (callInput ℓ R.D ρ) = 0 := fun cell ↦ by
      rw [potential_callInput]
      exact hρb cell
    have hL : potential (1 : Matrix R.D R.D ℂ)
        ((R.run I (QuantumComp.queryBind (.inl (.inr port)) E ℓ k)).branch p ρ) =
        ∑' r, potential (1 : Matrix R.D R.D ℂ)
          ((R.run I (k r)).branch p ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ)) := by
      rw [run_queryBind, DSubInstrument.branch_bind_apply]
      exact potential_tsum _ (((R.queryStep (.inl (.inr port)) E ℓ).isCPTNIFamily.comp_eval
        (fun r ↦ (R.run I (k r)).isCPTNIFamily) p).summable_apply ρ)
        fun r ↦ (R.run I (k r)).posSemidef_branch_apply p (hρr r)
    rw [hL]
    refine tsum_eq_zero_iff.2 fun r ↦ ?_
    by_cases hr : port.outcome r = none
    · -- The empty outcome: the branch has no weight at all.
      have hzero : potential (1 : Matrix R.D R.D ℂ)
          ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ) = 0 := by
        rw [potential_queryStep]
        exact le_antisymm ((hnone port r hr _ hσ).trans_eq (hσb _)) zero_le
      refine le_antisymm ((le_tsum (fun p ↦ potential (1 : Matrix R.D R.D ℂ)
        ((R.run I (k r)).branch p ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ))) p).trans
        ?_) zero_le
      rw [← hzero]
      simp only [potential_one_eq]
      exact (R.run I (k r)).isCPTNIFamily.tsum_ofReal_trace_re_le (hρr r)
    · -- Another outcome: the state after the read still has no empty cell.
      refine ih r hr (hρr r) (fun cell ↦ ?_) p hp
      rw [potential_queryStep]
      exact le_antisymm ((le_tsum (fun r ↦ potential (Bot cell)
        ((R.step (.inl (.inr port))).branch r (callInput ℓ R.D ρ))) r).trans
        ((hbot _ _ hσ cell).trans_eq (hσb cell))) zero_le

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]
  (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)

/-- **The leaves below an empty outcome weigh nothing** on the hardwired runtime, from a state
without decompressed empty cells. -/
theorem potential_one_run_eq_zero_of_badBelowEmpty_hardwired {bad : α → Prop} {A : QReg}
    {x : QuantumComp L (hardwiredSpec Rate Capacity Memory) (QuantumComp₂.Leaf B α) A}
    (hx : BadBelowEmpty bad x)
    {ρ : Matrix (A × (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D)
      (A × (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D) ℂ} (hρ : ρ.PosSemidef)
    (hρb : NoEmptyCell Rate Capacity Memory ρ) (p : Σ u, QuantumComp₂.Leaf B α u)
    (hp : bad p.2.2) :
    potential (1 : Matrix (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D
        (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D ℂ)
      (((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).run I x).branch p ρ) = 0 :=
  potential_one_run_eq_zero_of_badBelowEmpty
    (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀) I
    (fun cell ↦ botProjector Rate Capacity Memory cell)
    (fun port σ hσ cell ↦ tsum_potential_botProjector_step_le hardwired₀ memory₀ cell port σ hσ)
    (fun port r hr σ hσ ↦ by
      rw [spongeHardwiredRuntime_step_read]
      exact potential_one_conj_readPortKraus_le port r hr hσ)
    hx hρ hρb p hp

end badBelowEmpty

/-! ## The verifier -/

section verifierGeneric

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory] {B : QReg}

theorem badBelowEmpty_readCall (port : ReadPort Rate Capacity Memory) :
    BadBelowEmpty (fun r : port.Result ↦ port.outcome r = none) (readCall (B := B) port) := by
  rw [readCall, QuantumComp₂.query_bind]
  refine .read port B (readSplit port) _ fun r hr ↦ ?_
  rw [QComp.act_bind]
  exact .primBind _ _ fun _ ↦ .pure r hr

theorem badBelowEmpty_readCapacityKeyInCell (block : Rate) :
    BadBelowEmpty (fun outcome : Option Capacity ↦ outcome = none)
      (readCapacityKeyInCell (B := B) (Memory := Memory) block) := by
  unfold readCapacityKeyInCell
  exact (badBelowEmpty_readCall (.readCapacityKeyIn block keepMemory)).map Prod.fst fun _ h ↦ h

theorem badBelowEmpty_readCapacityKeyOutCell (rateMid : Rate) :
    BadBelowEmpty (fun outcome : Option Capacity ↦ outcome = none)
      (readCapacityKeyOutCell (B := B) (Memory := Memory) rateMid) := by
  unfold readCapacityKeyOutCell
  exact (badBelowEmpty_readCall (.readCapacityKeyOut rateMid keepMemory)).map Prod.fst fun _ h ↦ h

theorem badBelowEmpty_readRateKeyCell (capacity : Capacity) :
    BadBelowEmpty (fun outcome : Option Rate ↦ outcome = none)
      (readRateKeyCell (B := B) (Memory := Memory) capacity) := by
  unfold readRateKeyCell
  exact (badBelowEmpty_readCall (.readRateKey capacity keepMemory)).map Prod.fst fun _ h ↦ h

theorem badBelowEmpty_cachedRead {Value : Type} (logged : Option Value)
    {read : QComp (hardwiredSpec Rate Capacity Memory) B B (Option Value)}
    (hread : BadBelowEmpty (fun outcome ↦ outcome = none) read) :
    BadBelowEmpty (fun q : {outcome : Option Value //
        ∀ value, logged = some value → outcome = some value} ↦ q.1 = none)
      (cachedRead logged read) := by
  cases logged with
  | none =>
    simp only [cachedRead]
    exact hread.map _ fun _ h ↦ h
  | some value =>
    simp only [cachedRead]
    exact .pure _ (Option.some_ne_none value)

variable [AddCommGroup Rate] [AddCommGroup Capacity] (π : Equiv.Perm (Rate × Capacity))

/-- A round ends undetermined only below an empty outcome. -/
theorem badBelowEmpty_stepReads (log : HardwiredCells Rate Capacity) (state : Rate × Capacity)
    (block : Rate) :
    BadBelowEmpty (fun q : StepResult π log state block ↦ q.1.1 = none)
      (stepReads π (B := B) (Memory := Memory) log state block) := by
  rw [stepReads]
  refine (badBelowEmpty_cachedRead _ (badBelowEmpty_readCapacityKeyInCell _)).bind ?_
  rintro ⟨_ | keyIn, hIn⟩ hne
  · exact absurd rfl hne
  refine (badBelowEmpty_cachedRead _ (badBelowEmpty_readCapacityKeyOutCell _)).bind ?_
  rintro ⟨_ | keyOut, hOut⟩ hne
  · exact absurd rfl hne
  refine (badBelowEmpty_cachedRead _ (badBelowEmpty_readRateKeyCell _)).bind ?_
  rintro ⟨_ | keyRate, hRate⟩ hne
  · exact absurd rfl hne
  · exact .pure _ (Option.some_ne_none _)

/-- The blocks of an input end undetermined only below an empty outcome. -/
theorem badBelowEmpty_absorbReads :
    ∀ (log : HardwiredCells Rate Capacity) (state : Rate × Capacity) (blocks : List Rate),
      BadBelowEmpty (fun q : AbsorbResult π log state blocks ↦ q.1.1 = none)
        (absorbReads π (B := B) (Memory := Memory) log state blocks)
  | _, _, [] => .pure _ (Option.some_ne_none _)
  | log, state, block :: rest => by
    rw [absorbReads]
    refine (badBelowEmpty_stepReads π log state block).bind ?_
    rintro ⟨⟨_ | state', log'⟩, h⟩ hne
    · exact absurd rfl hne
    · exact (badBelowEmpty_absorbReads log' state' rest).map _ fun _ h ↦ h

end verifierGeneric

section verifier

variable [Params] (π : Equiv.Perm SpongeState) {Memory : Type} [Fintype Memory]
  [DecidableEq Memory] {B : QReg}

/-- A query is undetermined only below an empty outcome. -/
theorem badBelowEmpty_answerReads (log : ReadLog) (input : HashInput) :
    BadBelowEmpty (fun r : AnswerResult π log input ↦ r.1.2.2 = false)
      (answerReads π (B := B) (Memory := Memory) log input) :=
  (badBelowEmpty_absorbReads π log 0 _).map _ fun q hq ↦ by
    rcases hq' : q.1.1 with _ | state
    · rfl
    · simp [hq'] at hq

/-- A classical computation stops reading only below an empty outcome. -/
theorem badBelowEmpty_readEval {α : Type} :
    ∀ (log : ReadLog) (oa : OracleComp HashSpec α),
      BadBelowEmpty (fun p : EvalResult π log true oa ↦ p.1.2.2 = false)
        (readEval π (B := B) (Memory := Memory) true log oa)
  | _, .pure _ => .pure _ fun h ↦ Bool.noConfusion h
  | log, .liftBind input continuation => by
    rw [readEval]
    refine (badBelowEmpty_answerReads π log input).bind ?_
    rintro ⟨⟨value, log', ok⟩, hr⟩ hne
    cases ok
    · exact absurd rfl hne
    · exact (badBelowEmpty_readEval log' (continuation value)).map _ fun _ h ↦ h

variable [ShakeTable]

/-- **The verifier stops reading only below an empty outcome.** -/
theorem badBelowEmpty_verifyReads (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    BadBelowEmpty (fun leaf ↦ leaf.1.2.2 = false)
      (verifyReads π (B := B) (Memory := Memory) publicKey message signature) :=
  badBelowEmpty_readEval π _ _

/-- **The verifier's leaves that stopped reading weigh nothing** from a state without
decompressed empty cells: at every leaf of positive weight, the leaf's log determines every
input of the verifier's trace (`verifyReads_leaf`). -/
theorem potential_one_verifyReads_eq_zero (hardwired₀ : HardwiredCells RateBits CapacityBits)
    (memory₀ : Memory) (I : LocalSig.instruments.Interp) (publicKey : PublicKey)
    (message : Message) (signature : Signature)
    {ρ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).D) ℂ}
    (hρ : ρ.PosSemidef) (hρb : NoEmptyCell RateBits CapacityBits Memory ρ)
    (p : Σ u, QuantumComp₂.Leaf B (EvalResult π (emptyHardwiredCells RateBits CapacityBits) true
        (Concrete.verify publicKey message signature : OracleComp HashSpec Bool)) u)
    (hp : p.2.2.1.2.2 = false) :
    potential (1 : Matrix (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).D
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).D ℂ)
      (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).run I
        (verifyReads π publicKey message signature)).branch p ρ) = 0 :=
  potential_one_run_eq_zero_of_badBelowEmpty_hardwired I hardwired₀ memory₀
    (badBelowEmpty_verifyReads π (B := B) publicKey message signature) hρ hρb p hp

end verifier

end leanSphincs.Quantum

end
