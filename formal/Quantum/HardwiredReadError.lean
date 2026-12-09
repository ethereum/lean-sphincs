module

public import Quantum.CellOperators
public import Quantum.VerifierReads

@[expose] public section

/-!
# The read error of the hardwired runtime

Slice S4 of `quantum-security/qrpm-design.md` (§3.3, §3.5), part 7: the *read error*. A program
that reads cells of the hardwired runtime (`Quantum/HardwiredRuntime.lean`) through its read
ports keeps a log of the outcomes it has seen. A read of a cell that is not hardwired is a
projective measurement of that cell in the decompressed basis (`cellRead`), after which the
compressed cell holds the measured value except for the weight `2 / |Value| - 1 / |Value|²`
(`readCell_mul_offProj_mul_readCell` in `Quantum/CellOperators.lean`); a read of a hardwired
cell returns its value and leaves the databases alone. This file bounds the weight of the final
states whose databases do not hold the log.

* `HoldsLog log databases hardwired` says that the union view `hardwiredView hardwired
  databases` of the register's databases and hardwired cells extends the log `log` (every logged
  cell holds its logged value); `failProjector log` is the diagonal projector of the hardwired
  register on the states that do *not* hold `log`, so its potential (`Quantum.potential`) is the
  weight of the failure.
* **One read** (`tsum_potential_readPortKraus_le`): over the outcomes `r` of a read of the cell
  `cell` from the log `log`, the failure weights of the logs `record log cell r` after the read
  add up to at most the failure weight of `log` before it plus `2 / |cell.Value|` times the
  trace. The proof is one-cell algebra: the Kraus operators of a read are classical on the
  hardwired cells and the memory (`classicalKraus`), so everything is block diagonal
  (`conjTranspose_classicalKraus_mul_blockDiagonal_mul`), and on each block the sandwiched
  failure projectors are compared in the Loewner order (`sum_readBlock_le`).
* `LogsReads lg log₀ x` is the syntactic shape of a program that only reads: every leaf `a` of
  `x` has a leaf log `lg a` held by the recorded log, every call is a read port whose outcome
  is recorded, and no sponge or program port is called. It is closed under sequencing
  (`LogsReads.bind`, `LogsReads.map`, `LogsReads.mono`).
* **The read error** (`tsum_potential_failProjector_run_le`): a program `x` with
  `LogsReads lg log₀ x` making at most `n` read calls, run from a positive semidefinite state,
  ends with failure weight at most that of `log₀` plus `n · ε · tr ρ`, where `ε` bounds
  `2 / |Value|` over the cells. The induction mirrors the mixed event bound of
  `Quantum/MixedEventBound.lean`: local operations and the tracing of a call do not increase a
  potential.
* **The verifier** (`logsReads_verifyReads`, `tsum_potential_failProjector_verifyReads_le`): the
  verifier's program `verifyReads` of `Quantum/VerifierReads.lean` has the shape `LogsReads`
  with the leaf's own log, so from the empty log its final databases hold the leaf's log except
  for weight at most `3 · verifyRoundBound · 2 / 2^512` times the trace of the state it starts
  from, at most `3 · 2^14 · 2^-511` (`tsum_potential_failProjector_verifyReads_le_numeric`).

What this file does not do: show that the read outcome `none` (the empty cell in the decompressed
basis) has weight zero on the states the runtime reaches, which needs an invariant of the whole
run; and charge the read error in the game (§3.5). Those are later steps.

**Status.** Toolkit results about the hardwired runtime and the verifier's program: no security
bound about leanSphincs is stated. No theorem concludes `QuantumStronglyUnforgeableRpm` at this
stage.
-/

open IPFunctor Matrix
open scoped Kronecker ENNReal ComplexOrder MatrixOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Classical Kraus operators and block diagonal operators -/

section classical

variable {QuantumPart ClassicalPart : Type} [Fintype QuantumPart] [DecidableEq QuantumPart]
  [Fintype ClassicalPart] [DecidableEq ClassicalPart]

/-- A block diagonal operator before a classical Kraus operator acts after its move. -/
theorem blockDiagonal_mul_classicalKraus (accepts : ClassicalPart → Prop) [DecidablePred accepts]
    (move : ClassicalPart → ClassicalPart) (act : ClassicalPart → Matrix QuantumPart QuantumPart ℂ)
    (P : ClassicalPart → Matrix QuantumPart QuantumPart ℂ) :
    blockDiagonal P * classicalKraus accepts move act =
      classicalKraus accepts move fun b ↦ P (move b) * act b := by
  ext ⟨t', b'⟩ ⟨t, b⟩
  simp only [Matrix.mul_apply, blockDiagonal_apply, classicalKraus_apply, Fintype.sum_prod_type]
  by_cases h : accepts b ∧ b' = move b
  · obtain ⟨ha, rfl⟩ := h
    simp only [ha, true_and, ↓reduceIte]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    rw [Finset.sum_eq_single (move b) (fun b₂ _ hb₂ ↦ by simp [Ne.symm hb₂])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun t₂ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
    by_cases hb : accepts b ∧ b₂ = move b
    · have : ¬ b' = b₂ := fun e ↦ h ⟨hb.1, e.trans hb.2⟩
      simp [this]
    · simp [hb]

/-- A block diagonal projector conjugated by a classical Kraus operator with an injective move:
block by block, the projector after the move conjugated by the action. -/
theorem conjTranspose_classicalKraus_mul_blockDiagonal_mul (accepts : ClassicalPart → Prop)
    [DecidablePred accepts] (move : ClassicalPart → ClassicalPart)
    (act : ClassicalPart → Matrix QuantumPart QuantumPart ℂ)
    (hmove : ∀ b b', accepts b → accepts b' → move b = move b' → b = b')
    (P : ClassicalPart → Matrix QuantumPart QuantumPart ℂ) (hP : ∀ b, (P b)ᴴ * P b = P b) :
    (classicalKraus accepts move act)ᴴ * blockDiagonal P * classicalKraus accepts move act =
      blockDiagonal fun b ↦ if accepts b then (act b)ᴴ * P (move b) * act b else 0 := by
  have h1 : (classicalKraus accepts move act)ᴴ * blockDiagonal P * classicalKraus accepts move act =
      (blockDiagonal P * classicalKraus accepts move act)ᴴ *
        (blockDiagonal P * classicalKraus accepts move act) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (blockDiagonal P)ᴴ, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hP]
  rw [h1, blockDiagonal_mul_classicalKraus, conjTranspose_classicalKraus_mul_self _ _ _ hmove]
  congr 1
  funext b
  split_ifs
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P (move b))ᴴ, hP,
      ← Matrix.mul_assoc]
  · rfl

end classical

section block

variable {Block Index : Type} [Fintype Block] [DecidableEq Block] [Fintype Index]
  [DecidableEq Index]

/-- A sum of block diagonal operators is block diagonal. -/
theorem sum_blockDiagonal {ι : Type*} (s : Finset ι) (F : ι → Block → Matrix Index Index ℂ) :
    ∑ r ∈ s, blockDiagonal (F r) = blockDiagonal fun b ↦ ∑ r ∈ s, F r b := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp only [Matrix.sum_apply, blockDiagonal_apply]
  split_ifs <;> simp

/-- A block diagonal operator as a sum of Kronecker products with the basis projectors. -/
theorem blockDiagonal_eq_sum_kronecker (F : Block → Matrix Index Index ℂ) :
    blockDiagonal F = ∑ b, F b ⊗ₖ Matrix.single b b (1 : ℂ) := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp only [blockDiagonal_apply, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b (fun k _ hk ↦ by
      have : ¬ (k = b ∧ k = b') := fun h ↦ hk h.1
      simp [this])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : b = b' <;> simp [h]

/-- A block diagonal operator with positive semidefinite blocks is positive semidefinite. -/
theorem posSemidef_blockDiagonal {F : Block → Matrix Index Index ℂ}
    (hF : ∀ b, (F b).PosSemidef) : (blockDiagonal F).PosSemidef := by
  rw [blockDiagonal_eq_sum_kronecker]
  refine posSemidef_sum _ fun b _ ↦ (hF b).kronecker ?_
  have h : (Matrix.single b b (1 : ℂ)) = (Matrix.single b b (1 : ℂ))ᴴ * Matrix.single b b 1 := by
    simp
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- The Loewner order of block diagonal operators, block by block. -/
theorem blockDiagonal_le_blockDiagonal {F G : Block → Matrix Index Index ℂ}
    (h : ∀ b, F b ≤ G b) : blockDiagonal F ≤ blockDiagonal G := by
  rw [Matrix.le_iff, ← blockDiagonal_sub]
  exact posSemidef_blockDiagonal fun b ↦ Matrix.le_iff.1 (h b)

end block

/-! ## Potentials of projectors -/

section potential

variable {D : Type} [Fintype D] [DecidableEq D] {A : Type} [Fintype A] [DecidableEq A]

/-- The trace against `1 ⊗ F` is monotone in `F` for the Loewner order. -/
theorem trace_re_one_kronecker_mul_mono {F G : Matrix D D ℂ} (h : F ≤ G)
    {σ : Matrix (A × D) (A × D) ℂ} (hσ : σ.PosSemidef) :
    (((1 : Matrix A A ℂ) ⊗ₖ F) * σ).trace.re ≤ (((1 : Matrix A A ℂ) ⊗ₖ G) * σ).trace.re := by
  have h1 : (((1 : Matrix A A ℂ) ⊗ₖ (G - F)) * σ).trace.re =
      (((1 : Matrix A A ℂ) ⊗ₖ G) * σ).trace.re - (((1 : Matrix A A ℂ) ⊗ₖ F) * σ).trace.re := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ F, kronecker_add, kronecker_smul, add_mul, trace_add,
      Complex.add_re, smul_mul_assoc, trace_smul, smul_eq_mul, neg_one_mul, Complex.neg_re]
    ring
  have h2 := (PosSemidef.one.kronecker (Matrix.le_iff.1 h)).trace_mul_re_nonneg hσ
  linarith

/-- The potential of a projector `Q` is the trace against `1 ⊗ Q`. -/
theorem potential_projector_eq {Q : Matrix D D ℂ} (hQ : Qᴴ * Q = Q)
    (ρ : Matrix (A × D) (A × D) ℂ) :
    potential Q ρ = ENNReal.ofReal ((((1 : Matrix A A ℂ) ⊗ₖ Q) * ρ).trace.re) := by
  rw [potential_eq, hQ]

/-- The potential of a projector after a Kraus operator `1 ⊗ K`: the trace against
`1 ⊗ Kᴴ Q K`. -/
theorem potential_conj_one_kronecker {Q : Matrix D D ℂ} (hQ : Qᴴ * Q = Q) (K : Matrix D D ℂ)
    (σ : Matrix (A × D) (A × D) ℂ) :
    potential Q (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K) σ) =
      ENNReal.ofReal ((((1 : Matrix A A ℂ) ⊗ₖ (Kᴴ * Q * K)) * σ).trace.re) := by
  rw [potential_projector_eq hQ, MatrixMap.conj_apply, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, trace_mul_cycle,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- The potential of a projector is monotone for the Loewner order. -/
theorem potential_le_potential_of_le {Q Q' : Matrix D D ℂ} (hQ : Qᴴ * Q = Q) (hQ' : Q'ᴴ * Q' = Q')
    (h : Q' ≤ Q) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    potential Q' ρ ≤ potential Q ρ := by
  rw [potential_projector_eq hQ', potential_projector_eq hQ]
  exact ENNReal.ofReal_le_ofReal (trace_re_one_kronecker_mul_mono h hρ)

/-- **A Kraus family does not raise a potential beyond its Loewner budget.** If the projectors
`Q' r` conjugated by the Kraus operators `K r` add up to at most `Q + ε`, the potentials of the
`Q' r` after the branches `1 ⊗ K r` add up to at most the potential of `Q` plus `ε` times the
trace. -/
theorem tsum_potential_conj_le {ι : Type} [Fintype ι] (K : ι → Matrix D D ℂ)
    {Q' : ι → Matrix D D ℂ} (hQ' : ∀ r, (Q' r)ᴴ * Q' r = Q' r) {Q : Matrix D D ℂ}
    (hQ : Qᴴ * Q = Q) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ∑ r, (K r)ᴴ * Q' r * K r ≤ Q + (ε : ℂ) • 1) {σ : Matrix (A × D) (A × D) ℂ}
    (hσ : σ.PosSemidef) :
    ∑' r, potential (Q' r) (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K r) σ) ≤
      potential Q σ + ENNReal.ofReal ε * ENNReal.ofReal σ.trace.re := by
  have hQ'pos : ∀ r, (Q' r).PosSemidef := fun r ↦ hQ' r ▸ posSemidef_conjTranspose_mul_self _
  have hQpos : Q.PosSemidef := hQ ▸ posSemidef_conjTranspose_mul_self _
  have hterm : ∀ r, 0 ≤ (((1 : Matrix A A ℂ) ⊗ₖ ((K r)ᴴ * Q' r * K r)) * σ).trace.re := fun r ↦
    (PosSemidef.one.kronecker ((hQ'pos r).conjTranspose_mul_mul_same _)).trace_mul_re_nonneg hσ
  simp only [potential_conj_one_kronecker (hQ' _)]
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ hterm r), potential_projector_eq hQ,
    ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_add
      ((PosSemidef.one.kronecker hQpos).trace_mul_re_nonneg hσ)
      (mul_nonneg hε hσ.trace_re_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∑ r, (((1 : Matrix A A ℂ) ⊗ₖ ((K r)ᴴ * Q' r * K r)) * σ).trace.re =
      (((1 : Matrix A A ℂ) ⊗ₖ ∑ r, (K r)ᴴ * Q' r * K r) * σ).trace.re := by
    rw [← sum_kronecker_right, Finset.sum_mul, trace_sum, Complex.re_sum]
  have h2 : (((1 : Matrix A A ℂ) ⊗ₖ (Q + (ε : ℂ) • 1)) * σ).trace.re =
      (((1 : Matrix A A ℂ) ⊗ₖ Q) * σ).trace.re + ε * σ.trace.re := by
    rw [kronecker_add, kronecker_smul, one_kronecker_one, add_mul, trace_add, Complex.add_re,
      smul_mul_assoc, Matrix.one_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [h1, ← h2]
  exact trace_re_one_kronecker_mul_mono hle hσ

end potential

/-! ## Logs and the failure projector -/

section logs

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- The cells of the sponge register as a sum type. -/
def SpongeCell.equivSum : SpongeCell Rate Capacity ≃ (Rate ⊕ Rate ⊕ Capacity) where
  toFun
    | .capacityKeyIn block => .inl block
    | .capacityKeyOut rateMid => .inr (.inl rateMid)
    | .rateKey capacity => .inr (.inr capacity)
  invFun
    | .inl block => .capacityKeyIn block
    | .inr (.inl rateMid) => .capacityKeyOut rateMid
    | .inr (.inr capacity) => .rateKey capacity
  left_inv cell := by cases cell <;> rfl
  right_inv s := by rcases s with _ | _ | _ <;> rfl

instance : Fintype (SpongeCell Rate Capacity) :=
  Fintype.ofEquiv _ SpongeCell.equivSum.symm

/-- The cell of the union view: the hardwired value when there is one, else the database's. -/
theorem hardwiredView_cell (hardwired : HardwiredCells Rate Capacity)
    (databases : SpongeDatabaseRegister Rate Capacity) (cell : SpongeCell Rate Capacity) :
    (hardwiredView hardwired databases).cell cell =
      (hardwired.cell cell).or (databases.cell cell) := by
  cases cell <;> rfl

/-- Setting a cell to its own content changes nothing. -/
theorem SpongeDatabaseRegister.setCell_cell_self (register : SpongeDatabaseRegister Rate Capacity)
    (cell : SpongeCell Rate Capacity) : register.setCell cell (register.cell cell) = register := by
  refine SpongeDatabaseRegister.ext_cell fun cell' ↦ ?_
  by_cases h : cell' = cell
  · subst h
    exact SpongeDatabaseRegister.cell_setCell_self _ _ _
  · exact SpongeDatabaseRegister.cell_setCell_of_ne _ h _

/-- Setting a cell twice keeps the last value. -/
theorem SpongeDatabaseRegister.setCell_setCell (register : SpongeDatabaseRegister Rate Capacity)
    (cell : SpongeCell Rate Capacity) (value value' : Option cell.Value) :
    (register.setCell cell value).setCell cell value' = register.setCell cell value' := by
  refine SpongeDatabaseRegister.ext_cell fun cell' ↦ ?_
  by_cases h : cell' = cell
  · subst h
    rw [SpongeDatabaseRegister.cell_setCell_self, SpongeDatabaseRegister.cell_setCell_self]
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ h,
      SpongeDatabaseRegister.cell_setCell_of_ne _ h, SpongeDatabaseRegister.cell_setCell_of_ne _ h]

/-- A register extends another, cell by cell. -/
theorem extendsAll_toSpongeDatabases_iff {log log' : HardwiredCells Rate Capacity} :
    ExtendsAll log.toSpongeDatabases log'.toSpongeDatabases ↔
      ∀ (cell : SpongeCell Rate Capacity) (value : cell.Value),
        log'.cell cell = some value → log.cell cell = some value := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩ cell value
    cases cell with
    | capacityKeyIn block => exact h₁ block value
    | capacityKeyOut rateMid => exact h₂ rateMid value
    | rateKey capacity => exact h₃ capacity value
  · intro h
    exact ⟨⟨fun block value ↦ h (.capacityKeyIn block) value,
      fun rateMid value ↦ h (.capacityKeyOut rateMid) value⟩,
      fun capacity value ↦ h (.rateKey capacity) value⟩

/-- Setting the same cell in two registers keeps one extending the other. -/
theorem extendsAll_setCell {log log' : HardwiredCells Rate Capacity}
    (h : ExtendsAll log.toSpongeDatabases log'.toSpongeDatabases) (cell : SpongeCell Rate Capacity)
    (value : Option cell.Value) :
    ExtendsAll (log.setCell cell value).toSpongeDatabases
      (log'.setCell cell value).toSpongeDatabases := by
  rw [extendsAll_toSpongeDatabases_iff] at h ⊢
  intro cell' value' hv
  by_cases hc : cell' = cell
  · subst hc
    rw [SpongeDatabaseRegister.cell_setCell_self] at hv ⊢
    exact hv
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ hc] at hv ⊢
    exact h cell' value' hv

/-- A register extends itself with a cell set to its own content. -/
theorem extendsAll_setCell_self {log : HardwiredCells Rate Capacity}
    {cell : SpongeCell Rate Capacity} {value : Option cell.Value} (h : log.cell cell = value) :
    ExtendsAll log.toSpongeDatabases (log.setCell cell value).toSpongeDatabases := by
  rw [← h, SpongeDatabaseRegister.setCell_cell_self]
  exact extendsAll_refl _

/-- A register with a cell cleared extends itself when that cell is empty. -/
theorem extendsAll_setCell_none {log : HardwiredCells Rate Capacity}
    {cell : SpongeCell Rate Capacity} (h : log.cell cell = none) :
    ExtendsAll (log.setCell cell none).toSpongeDatabases log.toSpongeDatabases := by
  rw [← h, SpongeDatabaseRegister.setCell_cell_self]
  exact extendsAll_refl _

/-- **Holding a log.** The union view of the databases and the hardwired cells holds every
logged value. -/
def HoldsLog (log : HardwiredCells Rate Capacity) (databases : SpongeDatabaseRegister Rate Capacity)
    (hardwired : HardwiredCells Rate Capacity) : Prop :=
  ∀ (cell : SpongeCell Rate Capacity) (value : cell.Value), log.cell cell = some value →
    (hardwiredView hardwired databases).cell cell = some value

instance (log : HardwiredCells Rate Capacity) (databases : SpongeDatabaseRegister Rate Capacity)
    (hardwired : HardwiredCells Rate Capacity) : Decidable (HoldsLog log databases hardwired) := by
  unfold HoldsLog
  infer_instance

/-- Holding a log is holding its union view extension. -/
theorem holdsLog_iff_extendsAll (log : HardwiredCells Rate Capacity)
    (databases : SpongeDatabaseRegister Rate Capacity) (hardwired : HardwiredCells Rate Capacity) :
    HoldsLog log databases hardwired ↔
      ExtendsAll (hardwiredUnion hardwired databases) log.toSpongeDatabases :=
  (extendsAll_toSpongeDatabases_iff (log := hardwiredView hardwired databases)).symm

/-- The empty log is held. -/
theorem holdsLog_empty (databases : SpongeDatabaseRegister Rate Capacity)
    (hardwired : HardwiredCells Rate Capacity) :
    HoldsLog (emptyHardwiredCells Rate Capacity) databases hardwired := by
  intro cell value h
  cases cell <;> exact (Option.some_ne_none value h.symm).elim

/-- Holding a log holds every log it extends. -/
theorem HoldsLog.of_extendsAll {log log' : HardwiredCells Rate Capacity}
    {databases : SpongeDatabaseRegister Rate Capacity} {hardwired : HardwiredCells Rate Capacity}
    (h : HoldsLog log databases hardwired)
    (hle : ExtendsAll log.toSpongeDatabases log'.toSpongeDatabases) :
    HoldsLog log' databases hardwired := fun cell value hv ↦
  h cell value (extendsAll_toSpongeDatabases_iff.1 hle cell value hv)

/-- Holding a log holds it with a cell set to a value the view holds. -/
theorem HoldsLog.setCell {log : HardwiredCells Rate Capacity}
    {databases : SpongeDatabaseRegister Rate Capacity} {hardwired : HardwiredCells Rate Capacity}
    (h : HoldsLog log databases hardwired) (cell : SpongeCell Rate Capacity)
    {outcome : Option cell.Value}
    (hview : ∀ value, outcome = some value →
      (hardwiredView hardwired databases).cell cell = some value) :
    HoldsLog (log.setCell cell outcome) databases hardwired := by
  intro cell' value hv
  by_cases hc : cell' = cell
  · subst hc
    rw [SpongeDatabaseRegister.cell_setCell_self] at hv
    exact hview value hv
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ hc] at hv
    exact h cell' value hv

/-- Holding a log holds it with a cell cleared. -/
theorem HoldsLog.setCell_none {log : HardwiredCells Rate Capacity}
    {databases : SpongeDatabaseRegister Rate Capacity} {hardwired : HardwiredCells Rate Capacity}
    (h : HoldsLog log databases hardwired) (cell : SpongeCell Rate Capacity) :
    HoldsLog (log.setCell cell none) databases hardwired :=
  h.setCell cell fun value hv ↦ (Option.some_ne_none value hv.symm).elim

/-- Holding a log with a cell cleared only looks at the other cells of the databases. -/
theorem holdsLog_setCell_none_congr {log : HardwiredCells Rate Capacity}
    {databases databases' : SpongeDatabaseRegister Rate Capacity}
    {hardwired : HardwiredCells Rate Capacity} {cell : SpongeCell Rate Capacity}
    (hD : ∀ cell' ≠ cell, databases.cell cell' = databases'.cell cell') :
    HoldsLog (log.setCell cell none) databases hardwired ↔
      HoldsLog (log.setCell cell none) databases' hardwired := by
  have key : ∀ (databases databases' : SpongeDatabaseRegister Rate Capacity),
      (∀ cell' ≠ cell, databases.cell cell' = databases'.cell cell') →
      HoldsLog (log.setCell cell none) databases hardwired →
        HoldsLog (log.setCell cell none) databases' hardwired := by
    intro databases databases' hD h cell' value hv
    by_cases hc : cell' = cell
    · subst hc
      rw [SpongeDatabaseRegister.cell_setCell_self] at hv
      exact (Option.some_ne_none value hv.symm).elim
    · rw [hardwiredView_cell, ← hD cell' hc, ← hardwiredView_cell]
      exact h cell' value hv
  exact ⟨key _ _ hD, key _ _ fun cell' hc ↦ (hD cell' hc).symm⟩

variable (Rate Capacity) in
/-- The failure of a log on the databases, at the hardwired cells `hardwired`: the diagonal
projector on the databases that do not hold `log`. -/
noncomputable def failBlock (log hardwired : HardwiredCells Rate Capacity) :
    Matrix (SpongeDatabaseRegister Rate Capacity) (SpongeDatabaseRegister Rate Capacity) ℂ :=
  diagonal fun databases ↦ ((if HoldsLog log databases hardwired then 0 else 1 : ℝ) : ℂ)

/-- A diagonal of real entries is below another when its entries are. -/
theorem diagonal_le_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] {d d' : ι → ℝ}
    (h : ∀ i, d i ≤ d' i) :
    (diagonal fun i ↦ (d i : ℂ)) ≤ diagonal fun i ↦ (d' i : ℂ) := by
  rw [Matrix.le_iff, diagonal_sub]
  exact PosSemidef.diagonal fun i ↦ by
    rw [← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (sub_nonneg.2 (h i))

/-- A failure projector is a projector. -/
theorem conjTranspose_failBlock_mul_self (log hardwired : HardwiredCells Rate Capacity) :
    (failBlock Rate Capacity log hardwired)ᴴ * failBlock Rate Capacity log hardwired =
      failBlock Rate Capacity log hardwired := by
  rw [failBlock, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext databases
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  split_ifs <;> simp

/-- The failure of a log is below the failure of a log it extends. -/
theorem failBlock_le_failBlock {log log' : HardwiredCells Rate Capacity}
    (hardwired : HardwiredCells Rate Capacity)
    (h : ∀ databases, HoldsLog log databases hardwired → HoldsLog log' databases hardwired) :
    failBlock Rate Capacity log' hardwired ≤ failBlock Rate Capacity log hardwired :=
  diagonal_le_diagonal fun databases ↦ by
    by_cases hl : HoldsLog log databases hardwired
    · simp [hl, h databases hl]
    · simp only [hl, ↓reduceIte]
      split_ifs <;> norm_num

variable {Memory : Type} [Fintype Memory] [DecidableEq Memory]

variable (Rate Capacity Memory) in
/-- **The failure projector** of a log on the hardwired register: the diagonal projector on the
states whose union view does not hold `log`. -/
noncomputable def failProjector (log : HardwiredCells Rate Capacity) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  blockDiagonal fun b : HardwiredCells Rate Capacity × Memory ↦ failBlock Rate Capacity log b.1

/-- The failure projector is a projector. -/
theorem conjTranspose_failProjector_mul_self (log : HardwiredCells Rate Capacity) :
    (failProjector Rate Capacity Memory log)ᴴ * failProjector Rate Capacity Memory log =
      failProjector Rate Capacity Memory log := by
  rw [failProjector, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [conjTranspose_failBlock_mul_self]

/-- The failure projector of a log is below that of a log it extends. -/
theorem failProjector_le_failProjector {log log' : HardwiredCells Rate Capacity}
    (h : ExtendsAll log.toSpongeDatabases log'.toSpongeDatabases) :
    failProjector Rate Capacity Memory log' ≤ failProjector Rate Capacity Memory log :=
  blockDiagonal_le_blockDiagonal fun b ↦
    failBlock_le_failBlock b.1 fun _ hl ↦ hl.of_extendsAll h

/-- The failure projector of the empty log is zero. -/
theorem failProjector_empty :
    failProjector Rate Capacity Memory (emptyHardwiredCells Rate Capacity) = 0 := by
  rw [failProjector]
  ext ⟨databases, b⟩ ⟨databases', b'⟩
  simp [failBlock, blockDiagonal_apply, holdsLog_empty]

end logs

/-! ## One read -/

section read

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The cell a read port reads. -/
def ReadPort.cell : ReadPort Rate Capacity Memory → SpongeCell Rate Capacity
  | .readCapacityKeyIn block _ => .capacityKeyIn block
  | .readCapacityKeyOut rateMid _ => .capacityKeyOut rateMid
  | .readRateKey capacity _ => .rateKey capacity

/-- The outcome of a read, from its classical result. -/
def ReadPort.outcome : (port : ReadPort Rate Capacity Memory) → port.Result → Option port.cell.Value
  | .readCapacityKeyIn _ _, r => r.1
  | .readCapacityKeyOut _ _, r => r.1
  | .readRateKey _ _, r => r.1

/-- The memory update of a read port. -/
def ReadPort.update : (port : ReadPort Rate Capacity Memory) → Memory → Option port.cell.Value →
    Memory
  | .readCapacityKeyIn _ update => update
  | .readCapacityKeyOut _ update => update
  | .readRateKey _ update => update

/-- **Recording an outcome** in a log: the log with the cell set to the outcome. -/
def record (log : HardwiredCells Rate Capacity) (cell : SpongeCell Rate Capacity)
    (outcome : Option cell.Value) : HardwiredCells Rate Capacity :=
  log.setCell cell outcome

/-- The Kraus operator of a read of `cell` with outcome `r = (outcome, memory)`, as a classical
Kraus operator acting by the one-cell read `readCell` on the sponge register. -/
noncomputable def readKraus (cell : SpongeCell Rate Capacity)
    (update : Memory → Option cell.Value → Memory) (r : Option cell.Value × Memory) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
    (fun b ↦ (b.1, update r.2 r.1))
    fun b ↦ spongeCellOp cell (readCell cell.Value (b.1.cell cell) r.1)

theorem readKrausCapacityKeyIn_eq_readKraus (block : Rate)
    (update : Memory → Option Capacity → Memory) (r : Option Capacity × Memory) :
    readKrausCapacityKeyIn block update r = readKraus (.capacityKeyIn block) update r := by
  unfold readKrausCapacityKeyIn readKraus
  congr 1
  funext b
  rw [cellRead_eq_oneCell]
  rfl

theorem readKrausCapacityKeyOut_eq_readKraus (rateMid : Rate)
    (update : Memory → Option Capacity → Memory) (r : Option Capacity × Memory) :
    readKrausCapacityKeyOut rateMid update r = readKraus (.capacityKeyOut rateMid) update r := by
  unfold readKrausCapacityKeyOut readKraus
  congr 1
  funext b
  rw [cellRead_eq_oneCell]
  rfl

theorem readKrausRateKey_eq_readKraus (capacity : Capacity)
    (update : Memory → Option Rate → Memory) (r : Option Rate × Memory) :
    readKrausRateKey capacity update r = readKraus (.rateKey capacity) update r := by
  unfold readKrausRateKey readKraus
  congr 1
  funext b
  rw [cellRead_eq_oneCell]
  rfl

variable [Nonempty Rate] [Nonempty Capacity]

/-- The one-cell projector on the states whose cell `cell` is not `some value`, as a real
diagonal. -/
theorem spongeCellOp_one_sub_cellProj_eq_diagonal (cell : SpongeCell Rate Capacity)
    (value : cell.Value) :
    spongeCellOp cell (1 - cellProj cell.Value (some value)) =
      diagonal fun databases ↦
        ((if databases.cell cell = some value then 0 else 1 : ℝ) : ℂ) := by
  rw [spongeCellOp_sub, spongeCellOp_one, ← diagonal_cell_eq_spongeCellOp, ← diagonal_one,
    diagonal_sub]
  congr 1
  funext databases
  split_ifs <;> simp

/-- **The read of one block.** At the hardwired cells `hardwired`, the failure projectors of the
logs after a read of `cell`, sandwiched by the read's one-cell operators, add up to at most the
failure projector of the log before plus `ε ≥ 2 / |cell.Value|`. -/
theorem sum_readBlock_le (cell : SpongeCell Rate Capacity)
    (log hardwired : HardwiredCells Rate Capacity) {ε : ℝ}
    (hε : 2 / (Fintype.card cell.Value : ℝ) ≤ ε) :
    ∑ outcome : Option cell.Value,
      (spongeCellOp cell (readCell cell.Value (hardwired.cell cell) outcome))ᴴ *
        failBlock Rate Capacity (record log cell outcome) hardwired *
        spongeCellOp cell (readCell cell.Value (hardwired.cell cell) outcome) ≤
      failBlock Rate Capacity log hardwired + (ε : ℂ) • 1 := by
  have hcard : (0 : ℝ) < Fintype.card cell.Value := Nat.cast_pos.2 Fintype.card_pos
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hsmul_nonneg : (0 : Matrix (SpongeDatabaseRegister Rate Capacity)
      (SpongeDatabaseRegister Rate Capacity) ℂ) ≤ (ε : ℂ) • 1 := by
    rw [Matrix.nonneg_iff_posSemidef, smul_one_eq_diagonal]
    exact PosSemidef.diagonal fun _ ↦ Complex.zero_le_real.2 hε0
  rcases h : hardwired.cell cell with _ | w
  · -- The cell is not hardwired: a measurement in the decompressed basis.
    set S : Option cell.Value → Matrix (SpongeDatabaseRegister Rate Capacity)
        (SpongeDatabaseRegister Rate Capacity) ℂ :=
      fun outcome ↦ spongeCellOp cell (readCell cell.Value none outcome) with hS
    have hSh : ∀ outcome, (S outcome)ᴴ = S outcome := fun outcome ↦ by
      simp only [hS]
      rw [conjTranspose_spongeCellOp, conjTranspose_readCell]
    have hSS : ∀ outcome, S outcome * S outcome = S outcome := fun outcome ↦ by
      simp only [hS]
      rw [spongeCellOp_mul, readCell_mul_self]
    have hsum : ∑ outcome, S outcome = 1 := by
      simp only [hS]
      rw [← spongeCellOp_sum, sum_readCell, spongeCellOp_one]
    set F₀ := failBlock Rate Capacity (record log cell none) hardwired with hF₀
    -- The failure after an outcome is the failure of the cleared log or a wrong cell.
    have hF : ∀ outcome : Option cell.Value,
        failBlock Rate Capacity (record log cell outcome) hardwired ≤
          F₀ + spongeCellOp cell (match outcome with
            | none => 0
            | some value => 1 - cellProj cell.Value (some value)) := by
      rintro (_ | value)
      · simp only [spongeCellOp_zero, add_zero, hF₀, le_refl]
      · rw [spongeCellOp_one_sub_cellProj_eq_diagonal, hF₀, failBlock, failBlock, record, record,
          diagonal_add]
        simp only [← Complex.ofReal_add]
        refine diagonal_le_diagonal fun databases ↦ ?_
        by_cases h₁ : HoldsLog (log.setCell cell (some value)) databases hardwired
        · simp only [h₁, ↓reduceIte]
          split_ifs <;> norm_num
        by_cases h₂ : HoldsLog (log.setCell cell none) databases hardwired
        · have h₃ : ¬ (hardwiredView hardwired databases).cell cell = some value := fun hv ↦
            h₁ (by
              have := h₂.setCell cell (outcome := some value) fun _ hv' ↦ hv' ▸ hv
              rwa [SpongeDatabaseRegister.setCell_setCell] at this)
          rw [hardwiredView_cell, h, Option.none_or] at h₃
          simp [h₁, h₂, h₃]
        · simp only [h₁, h₂, ↓reduceIte]
          split_ifs <;> norm_num
    calc ∑ outcome, (S outcome)ᴴ *
          failBlock Rate Capacity (record log cell outcome) hardwired * S outcome
        ≤ ∑ outcome, (S outcome)ᴴ * (F₀ + spongeCellOp cell (match outcome with
            | none => 0
            | some value => 1 - cellProj cell.Value (some value))) * S outcome := by
          refine Finset.sum_le_sum fun outcome _ ↦ ?_
          rw [Matrix.le_iff]
          have := (Matrix.le_iff.1 (hF outcome)).conjTranspose_mul_mul_same (S outcome)
          rwa [Matrix.mul_sub, Matrix.sub_mul] at this
      _ = ∑ outcome, (S outcome)ᴴ * F₀ * S outcome + ∑ outcome, (S outcome)ᴴ *
            spongeCellOp cell (match outcome with
              | none => 0
              | some value => 1 - cellProj cell.Value (some value)) * S outcome := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun outcome _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      _ = F₀ + (2 * (Fintype.card cell.Value : ℂ)⁻¹ -
            (Fintype.card cell.Value : ℂ)⁻¹ * (Fintype.card cell.Value : ℂ)⁻¹) •
            (1 - S none) := by
          -- The cleared log's failure commutes with the read.
          have hcomm : ∀ outcome, F₀ * S outcome = S outcome * F₀ := fun outcome ↦ by
            simp only [hF₀, failBlock, hS]
            refine diagonal_mul_spongeCellOp cell _ _ fun databases databases' hD ↦ ?_
            simp only [record]
            by_cases hh : HoldsLog (log.setCell cell none) databases hardwired
            · simp [hh, (holdsLog_setCell_none_congr hD).1 hh]
            · have hh' : ¬ HoldsLog (log.setCell cell none) databases' hardwired :=
                fun h' ↦ hh ((holdsLog_setCell_none_congr hD).2 h')
              simp [hh, hh']
          have h1 : ∑ outcome, (S outcome)ᴴ * F₀ * S outcome = F₀ := by
            calc ∑ outcome, (S outcome)ᴴ * F₀ * S outcome
                = ∑ outcome, F₀ * S outcome := Finset.sum_congr rfl fun outcome _ ↦ by
                  rw [hSh, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hSS]
              _ = F₀ := by rw [← Finset.mul_sum, hsum, Matrix.mul_one]
          have hterm : ∀ value : cell.Value, (S (some value))ᴴ *
              spongeCellOp cell (1 - cellProj cell.Value (some value)) * S (some value) =
              (2 * (Fintype.card cell.Value : ℂ)⁻¹ -
                (Fintype.card cell.Value : ℂ)⁻¹ * (Fintype.card cell.Value : ℂ)⁻¹) •
                S (some value) := fun value ↦ by
            rw [hSh]
            simp only [hS]
            rw [spongeCellOp_mul, spongeCellOp_mul, readCell_mul_offProj_mul_readCell,
              spongeCellOp_smul]
          have hsome : ∑ value, S (some value) = 1 - S none := by
            rw [← hsum, Fintype.sum_option, add_sub_cancel_left]
          have h2 : ∑ outcome, (S outcome)ᴴ * spongeCellOp cell (match outcome with
              | none => 0
              | some value => 1 - cellProj cell.Value (some value)) * S outcome =
              (2 * (Fintype.card cell.Value : ℂ)⁻¹ -
                (Fintype.card cell.Value : ℂ)⁻¹ * (Fintype.card cell.Value : ℂ)⁻¹) •
                (1 - S none) := by
            rw [Fintype.sum_option]
            simp only [spongeCellOp_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, hterm,
              ← Finset.smul_sum, hsome]
          rw [h1, h2]
      _ ≤ failBlock Rate Capacity log hardwired + (ε : ℂ) • 1 := by
          -- The cleared log fails less, the scalar is at most `ε`, and `1 - S none ≤ 1`.
          have h₁ : F₀ ≤ failBlock Rate Capacity log hardwired :=
            failBlock_le_failBlock hardwired fun _ hl ↦ hl.setCell_none cell
          have hs : (0 : ℝ) ≤ 2 * (Fintype.card cell.Value : ℝ)⁻¹ -
              (Fintype.card cell.Value : ℝ)⁻¹ * (Fintype.card cell.Value : ℝ)⁻¹ := by
            have h1 : (Fintype.card cell.Value : ℝ)⁻¹ ≤ 1 := by
              rw [inv_le_one_iff₀]
              exact Or.inr (Nat.one_le_cast.2 Fintype.card_pos)
            have h0 : 0 ≤ (Fintype.card cell.Value : ℝ)⁻¹ := by positivity
            nlinarith
          have hsε : 2 * (Fintype.card cell.Value : ℝ)⁻¹ -
              (Fintype.card cell.Value : ℝ)⁻¹ * (Fintype.card cell.Value : ℝ)⁻¹ ≤ ε := by
            have h0 : 0 ≤ (Fintype.card cell.Value : ℝ)⁻¹ := by positivity
            rw [div_eq_mul_inv] at hε
            nlinarith
          have hbot : (S none).PosSemidef := by
            simp only [hS]
            exact posSemidef_spongeCellOp cell (posSemidef_readCell none none)
          have hcast : (2 * (Fintype.card cell.Value : ℂ)⁻¹ -
              (Fintype.card cell.Value : ℂ)⁻¹ * (Fintype.card cell.Value : ℂ)⁻¹) =
              ((2 * (Fintype.card cell.Value : ℝ)⁻¹ -
                (Fintype.card cell.Value : ℝ)⁻¹ * (Fintype.card cell.Value : ℝ)⁻¹ : ℝ) : ℂ) := by
            push_cast
            ring
          rw [hcast]
          refine add_le_add h₁ ?_
          rw [Matrix.le_iff]
          have hdiff : (ε : ℂ) • (1 : Matrix (SpongeDatabaseRegister Rate Capacity)
              (SpongeDatabaseRegister Rate Capacity) ℂ) -
              ((2 * (Fintype.card cell.Value : ℝ)⁻¹ -
                (Fintype.card cell.Value : ℝ)⁻¹ * (Fintype.card cell.Value : ℝ)⁻¹ : ℝ) : ℂ) •
                (1 - S none) =
              ((ε - (2 * (Fintype.card cell.Value : ℝ)⁻¹ -
                (Fintype.card cell.Value : ℝ)⁻¹ * (Fintype.card cell.Value : ℝ)⁻¹) : ℝ) : ℂ) • 1 +
              ((2 * (Fintype.card cell.Value : ℝ)⁻¹ -
                (Fintype.card cell.Value : ℝ)⁻¹ * (Fintype.card cell.Value : ℝ)⁻¹ : ℝ) : ℂ) •
                S none := by
            simp only [smul_sub, sub_smul, Complex.ofReal_sub]
            abel
          rw [hdiff]
          refine PosSemidef.add ?_ (hbot.smul (Complex.zero_le_real.2 hs))
          rw [smul_one_eq_diagonal]
          exact PosSemidef.diagonal fun _ ↦ Complex.zero_le_real.2 (sub_nonneg.2 hsε)
  · -- The cell is hardwired to `w`: the read returns `some w` and does nothing.
    have hread : ∀ outcome : Option cell.Value,
        spongeCellOp cell (readCell cell.Value (some w) outcome) =
          if outcome = some w then 1 else 0 := fun outcome ↦ by
      simp only [readCell]
      split_ifs <;> simp
    simp only [hread]
    rw [Finset.sum_eq_single (some w) (fun outcome _ ho ↦ by simp [ho])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    refine le_trans ?_ (le_add_of_nonneg_right hsmul_nonneg)
    refine failBlock_le_failBlock hardwired fun databases hl ↦ hl.setCell cell fun value hv ↦ ?_
    rw [hardwiredView_cell, h, Option.some_or]
    exact hv

/-- **The read of one cell**, on the hardwired register: the failure projectors after a read of
`cell` conjugated by its Kraus operators add up to at most the failure projector before plus
`ε ≥ 2 / |cell.Value|`. -/
theorem sum_conjTranspose_readKraus_mul_failProjector_le (cell : SpongeCell Rate Capacity)
    (update : Memory → Option cell.Value → Memory) (log : HardwiredCells Rate Capacity) {ε : ℝ}
    (hε : 2 / (Fintype.card cell.Value : ℝ) ≤ ε) :
    ∑ r : Option cell.Value × Memory, (readKraus cell update r)ᴴ *
        failProjector Rate Capacity Memory (record log cell r.1) * readKraus cell update r ≤
      failProjector Rate Capacity Memory log + (ε : ℂ) • 1 := by
  calc ∑ r : Option cell.Value × Memory, (readKraus cell update r)ᴴ *
        failProjector Rate Capacity Memory (record log cell r.1) * readKraus cell update r
      = ∑ r : Option cell.Value × Memory, blockDiagonal
          fun b : HardwiredCells Rate Capacity × Memory ↦ if b.2 = r.2 then
            (spongeCellOp cell (readCell cell.Value (b.1.cell cell) r.1))ᴴ *
              failBlock Rate Capacity (record log cell r.1) b.1 *
              spongeCellOp cell (readCell cell.Value (b.1.cell cell) r.1) else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [readKraus, failProjector, conjTranspose_classicalKraus_mul_blockDiagonal_mul _ _ _
            (fun b b' hb hb' h ↦ Prod.ext (Prod.mk.inj h).1 (hb.trans hb'.symm)) _
            (fun b ↦ conjTranspose_failBlock_mul_self _ _)]
    _ = blockDiagonal fun b : HardwiredCells Rate Capacity × Memory ↦
          ∑ outcome : Option cell.Value,
            (spongeCellOp cell (readCell cell.Value (b.1.cell cell) outcome))ᴴ *
              failBlock Rate Capacity (record log cell outcome) b.1 *
              spongeCellOp cell (readCell cell.Value (b.1.cell cell) outcome) := by
        rw [sum_blockDiagonal]
        congr 1
        funext b
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun outcome _ ↦ by
          rw [Finset.sum_ite_eq]
          simp
    _ ≤ blockDiagonal fun b : HardwiredCells Rate Capacity × Memory ↦
          failBlock Rate Capacity log b.1 + (ε : ℂ) • 1 :=
        blockDiagonal_le_blockDiagonal fun b ↦ sum_readBlock_le cell log b.1 hε
    _ = failProjector Rate Capacity Memory log + (ε : ℂ) • 1 := by
        rw [failProjector, show (fun b : HardwiredCells Rate Capacity × Memory ↦
            failBlock Rate Capacity log b.1 + (ε : ℂ) • (1 : Matrix _ _ ℂ)) =
            (fun b : HardwiredCells Rate Capacity × Memory ↦ failBlock Rate Capacity log b.1) +
              (ε : ℂ) • (1 : HardwiredCells Rate Capacity × Memory → Matrix _ _ ℂ) from rfl,
          blockDiagonal_add, blockDiagonal_smul, blockDiagonal_one]

/-- **One read, as potentials.** The failure weights of the recorded logs after a read of `cell`
add up to at most the failure weight before plus `ε` times the trace. -/
theorem tsum_potential_readKraus_le (cell : SpongeCell Rate Capacity)
    (update : Memory → Option cell.Value → Memory) (log : HardwiredCells Rate Capacity) {ε : ℝ}
    (hε : 2 / (Fintype.card cell.Value : ℝ) ≤ ε)
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    ∑' r : Option cell.Value × Memory,
      potential (failProjector Rate Capacity Memory (record log cell r.1))
        (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus cell update r) σ) ≤
      potential (failProjector Rate Capacity Memory log) σ +
        ENNReal.ofReal ε * ENNReal.ofReal σ.trace.re :=
  tsum_potential_conj_le (readKraus cell update) (fun _ ↦ conjTranspose_failProjector_mul_self _)
    (conjTranspose_failProjector_mul_self _) (le_trans (by positivity) hε)
    (sum_conjTranspose_readKraus_mul_failProjector_le cell update log hε) hσ

/-- **One read port.** Over the results of a read port, the failure weights of the logs with the
outcome recorded add up to at most the failure weight before plus `ε` times the trace, when `ε`
bounds `2 / |Value|` over the cells. -/
theorem tsum_potential_readPortKraus_le (port : ReadPort Rate Capacity Memory)
    (log : HardwiredCells Rate Capacity) {ε : ℝ}
    (hε : ∀ cell : SpongeCell Rate Capacity, 2 / (Fintype.card cell.Value : ℝ) ≤ ε)
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    ∑' r, potential (failProjector Rate Capacity Memory (record log port.cell (port.outcome r)))
        (MatrixMap.conj (readPortKraus port r) σ) ≤
      potential (failProjector Rate Capacity Memory log) σ +
        ENNReal.ofReal ε * ENNReal.ofReal σ.trace.re := by
  cases port with
  | readCapacityKeyIn block update =>
    simp only [readPortKraus, readKrausCapacityKeyIn_eq_readKraus, ReadPort.cell, ReadPort.outcome]
    exact tsum_potential_readKraus_le (.capacityKeyIn block) update log (hε _) hσ
  | readCapacityKeyOut rateMid update =>
    simp only [readPortKraus, readKrausCapacityKeyOut_eq_readKraus, ReadPort.cell,
      ReadPort.outcome]
    exact tsum_potential_readKraus_le (.capacityKeyOut rateMid) update log (hε _) hσ
  | readRateKey capacity update =>
    simp only [readPortKraus, readKrausRateKey_eq_readKraus, ReadPort.cell, ReadPort.outcome]
    exact tsum_potential_readKraus_le (.rateKey capacity) update log (hε _) hσ

end read

/-! ## Programs that only read -/

section logsReads

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  {L : LocalSig.{u, v}} {B : QReg} {α β : Type w}

/-- **A program that only reads.** `LogsReads lg log₀ x`: from the recorded log `log₀`, the
program `x` calls only read ports, recording each outcome, and every leaf `a` carries a leaf log
`lg a` that the recorded log extends. -/
inductive LogsReads (lg : α → HardwiredCells Rate Capacity) :
    HardwiredCells Rate Capacity → {A : QReg} →
      QuantumComp L (hardwiredSpec Rate Capacity Memory) (QuantumComp₂.Leaf B α) A → Prop
  /-- A leaf: its leaf log is held by the recorded log. -/
  | pure {log₀ : HardwiredCells Rate Capacity} (a : α)
      (h : ExtendsAll log₀.toSpongeDatabases (lg a).toSpongeDatabases) :
      LogsReads lg log₀ (QuantumComp.pure (⟨rfl, a⟩ : QuantumComp₂.Leaf B α B))
  /-- A local operation. -/
  | primBind {log₀ : HardwiredCells Rate Capacity} {A : QReg} (o : L.Op A)
      (k : (b : L.Outcome o) → QuantumComp L (hardwiredSpec Rate Capacity Memory)
        (QuantumComp₂.Leaf B α) (L.next o b))
      (ih : ∀ b, LogsReads lg log₀ (k b)) : LogsReads lg log₀ (QuantumComp.primBind o k)
  /-- A read, recording its outcome. -/
  | read {log₀ : HardwiredCells Rate Capacity} {A : QReg} (port : ReadPort Rate Capacity Memory)
      (E : QReg) (ℓ : A ≃ (hardwiredSpec Rate Capacity Memory).In (.inl (.inr port)) × E)
      (k : (hardwiredSpec Rate Capacity Memory).Result (.inl (.inr port)) →
        QuantumComp L (hardwiredSpec Rate Capacity Memory) (QuantumComp₂.Leaf B α)
          (QReg.of ((hardwiredSpec Rate Capacity Memory).Out (.inl (.inr port)) × E)))
      (ih : ∀ r, LogsReads lg (record log₀ port.cell (port.outcome r)) (k r)) :
      LogsReads lg log₀ (QuantumComp.queryBind (.inl (.inr port)) E ℓ k)

/-- A program that only reads from a log does so from any log extending it. -/
theorem LogsReads.mono {lg : α → HardwiredCells Rate Capacity} {log₁ : HardwiredCells Rate Capacity}
    {A : QReg} {x : QuantumComp L (hardwiredSpec Rate Capacity Memory) (QuantumComp₂.Leaf B α) A}
    (h : LogsReads lg log₁ x) {log₀ : HardwiredCells Rate Capacity}
    (hle : ExtendsAll log₀.toSpongeDatabases log₁.toSpongeDatabases) : LogsReads lg log₀ x := by
  induction h generalizing log₀ with
  | pure a ha => exact .pure a (hle.trans ha)
  | primBind o k _ ih => exact .primBind o k fun b ↦ ih b hle
  | read port E ℓ k _ ih => exact .read port E ℓ k fun r ↦ ih r (extendsAll_setCell hle _ _)

/-- Sequencing programs that only read. -/
theorem LogsReads.bind {lg₁ : α → HardwiredCells Rate Capacity}
    {lg : β → HardwiredCells Rate Capacity} {log₀ : HardwiredCells Rate Capacity} {A C : QReg}
    {x : QuantumComp₂ L (hardwiredSpec Rate Capacity Memory) A B α}
    {k : α → QuantumComp₂ L (hardwiredSpec Rate Capacity Memory) B C β}
    (h : LogsReads lg₁ log₀ x) (hk : ∀ a, LogsReads lg (lg₁ a) (k a)) :
    LogsReads lg log₀ (x.bind k) := by
  induction h with
  | pure a ha => exact (hk a).mono ha
  | primBind o k' _ ih => exact .primBind o (fun b ↦ QuantumComp₂.bind (k' b) k) ih
  | read port E ℓ k' _ ih => exact .read port E ℓ (fun r ↦ QuantumComp₂.bind (k' r) k) ih

/-- Relabelling the value of a program that only reads. -/
theorem LogsReads.map {lg₁ : α → HardwiredCells Rate Capacity}
    {lg : β → HardwiredCells Rate Capacity} {log₀ : HardwiredCells Rate Capacity} {A : QReg}
    {x : QuantumComp₂ L (hardwiredSpec Rate Capacity Memory) A B α} (f : α → β)
    (h : LogsReads lg₁ log₀ x)
    (hf : ∀ a, ExtendsAll (lg₁ a).toSpongeDatabases (lg (f a)).toSpongeDatabases) :
    LogsReads lg log₀ (x.map f) := by
  rw [QuantumComp₂.map_eq_bind_pure]
  exact h.bind fun a ↦ .pure _ (hf a)

variable (R : QuantumRuntime (hardwiredSpec Rate Capacity Memory)) (I : L.Interp)

/-- **The read error, for any runtime** whose read ports satisfy a per-read bound. Let `Q log`
be projectors on the runtime's register, monotone in the log (`Q log' ≤ Q log` when `log`
extends `log'`), and let each read of `port` from the log `log` raise the potentials of the
recorded logs by at most `ε` times the trace. A program that only reads from `log₀`, making at
most `n` read calls, run from a positive semidefinite `ρ`, ends with the potentials of its leaf
logs adding up to at most the potential of `log₀` plus `n · ε` times the trace of `ρ`. -/
theorem tsum_potential_run_le_of_logsReads (Q : HardwiredCells Rate Capacity → Matrix R.D R.D ℂ)
    (hQ : ∀ log, (Q log)ᴴ * Q log = Q log)
    (hQle : ∀ {log log' : HardwiredCells Rate Capacity},
      ExtendsAll log.toSpongeDatabases log'.toSpongeDatabases → Q log' ≤ Q log)
    (ε : ℝ≥0∞)
    (hread : ∀ (port : ReadPort Rate Capacity Memory) (log : HardwiredCells Rate Capacity)
      (σ : Matrix ((hardwiredSpec Rate Capacity Memory).In (.inl (.inr port)) × R.D)
        ((hardwiredSpec Rate Capacity Memory).In (.inl (.inr port)) × R.D) ℂ), σ.PosSemidef →
      ∑' r, potential (Q (record log port.cell (port.outcome r)))
        ((R.step (.inl (.inr port))).branch r σ) ≤
        potential (Q log) σ + ε * ENNReal.ofReal σ.trace.re)
    (lg : α → HardwiredCells Rate Capacity) {A : QReg} {log₀ : HardwiredCells Rate Capacity}
    {x : QuantumComp L (hardwiredSpec Rate Capacity Memory) (QuantumComp₂.Leaf B α) A}
    (hx : LogsReads lg log₀ x) :
    ∀ {n : ℕ}, IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsClassical port then 1 else 0) n →
    ∀ {ρ : Matrix (A × R.D) (A × R.D) ℂ}, ρ.PosSemidef →
    ∑' p : Σ u, QuantumComp₂.Leaf B α u,
      potential (Q (lg p.2.2)) ((R.run I x).branch p ρ) ≤
      potential (Q log₀) ρ + n * (ε * ENNReal.ofReal ρ.trace.re) := by
  induction hx with
  | @pure log₀ a ha =>
    intro n hn ρ hρ
    rw [run_pure, tsum_eq_single (⟨B, rfl, a⟩ : Σ u, QuantumComp₂.Leaf B α u) fun p hp ↦ by
        rw [DSubInstrument.branch_ret_of_ne _ hp, LinearMap.zero_apply]
        simp [potential],
      DSubInstrument.branch_ret_self, LinearMap.id_apply]
    exact le_add_right (potential_le_potential_of_le (hQ _) (hQ _) (hQle ha) hρ)
  | @primBind log₀ A o k _ ih =>
    intro n hn ρ hρ
    have hρb := fun b ↦ ((I o).frame R.D).posSemidef_branch_apply b hρ
    have hL : ∀ p : Σ u, QuantumComp₂.Leaf B α u,
        potential (Q (lg p.2.2)) ((R.run I (QuantumComp.primBind o k)).branch p ρ) =
        ∑' b, potential (Q (lg p.2.2)) ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)) :=
      fun p ↦ by
        rw [run_primBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum _ ((((I o).frame R.D).isCPTNIFamily.comp_eval
          (fun b ↦ (R.run I (k b)).isCPTNIFamily) p).summable_apply ρ)
          fun b ↦ (R.run I (k b)).posSemidef_branch_apply p (hρb b)
    simp only [hL]
    rw [tsum_comm]
    rw [isChargeBound_portCharge_primBind_iff] at hn
    calc ∑' b, ∑' p : Σ u, QuantumComp₂.Leaf B α u,
          potential (Q (lg p.2.2)) ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ))
        ≤ ∑' b, (potential (Q log₀) (((I o).frame R.D).branch b ρ) +
            n * (ε * ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re)) :=
          tsum_le_tsum fun b ↦ ih b (hn b) (hρb b)
      _ = ∑' b, potential (Q log₀) (((I o).frame R.D).branch b ρ) +
            n * (ε * ∑' b, ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := by
          refine add_le_add (tsum_potential_frame_le _ (I o) hρ) ?_
          gcongr
          exact ((I o).frame R.D).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
  | @read log₀ A port E ℓ k _ ih =>
    intro n hn ρ hρ
    have hρr := fun r ↦ (R.queryStep (.inl (.inr port)) E ℓ).posSemidef_branch_apply r hρ
    have hL : ∀ p : Σ u, QuantumComp₂.Leaf B α u,
        potential (Q (lg p.2.2))
          ((R.run I (QuantumComp.queryBind (.inl (.inr port)) E ℓ k)).branch p ρ) =
        ∑' r, potential (Q (lg p.2.2))
          ((R.run I (k r)).branch p ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ)) :=
      fun p ↦ by
        rw [run_queryBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum _ (((R.queryStep (.inl (.inr port)) E ℓ).isCPTNIFamily.comp_eval
          (fun r ↦ (R.run I (k r)).isCPTNIFamily) p).summable_apply ρ)
          fun r ↦ (R.run I (k r)).posSemidef_branch_apply p (hρr r)
    simp only [hL]
    rw [tsum_comm]
    rw [isChargeBound_portCharge_queryBind_iff] at hn
    obtain ⟨hn1, hnk⟩ := hn
    simp only [hardwiredIsClassical, ↓reduceIte] at hn1 hnk
    have hσ := posSemidef_callInput ℓ hρ
    have hpot : ∑' r, potential (Q (record log₀ port.cell (port.outcome r)))
        ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ) ≤
        potential (Q log₀) ρ + ε * ENNReal.ofReal ρ.trace.re := by
      have h := hread port log₀ (callInput ℓ R.D ρ) hσ
      rw [potential_callInput, trace_callInput] at h
      exact le_trans (le_of_eq (tsum_congr fun r ↦ potential_queryStep R _ _ E ℓ r ρ)) h
    have htr : ∑' r, ENNReal.ofReal ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ).trace.re ≤
        ENNReal.ofReal ρ.trace.re :=
      (R.queryStep (.inl (.inr port)) E ℓ).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hnk
    calc ∑' r, ∑' p : Σ u, QuantumComp₂.Leaf B α u,
          potential (Q (lg p.2.2))
            ((R.run I (k r)).branch p ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ))
        ≤ ∑' r, (potential (Q (record log₀ port.cell (port.outcome r)))
            ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ) +
            m * (ε * ENNReal.ofReal ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ).trace.re)) :=
          tsum_le_tsum fun r ↦ ih r (hnk r) (hρr r)
      _ = ∑' r, potential (Q (record log₀ port.cell (port.outcome r)))
            ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ) +
            m * (ε *
              ∑' r, ENNReal.ofReal ((R.queryStep (.inl (.inr port)) E ℓ).branch r ρ).trace.re) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          rfl
      _ ≤ (potential (Q log₀) ρ + ε * ENNReal.ofReal ρ.trace.re) +
            m * (ε * ENNReal.ofReal ρ.trace.re) := by
          refine add_le_add hpot ?_
          gcongr
      _ = _ := by
          push_cast
          ring

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]
  (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)

/-- **The read error of the hardwired runtime.** A program that only reads from the log `log₀`,
making at most `n` read calls, run on the hardwired runtime from a positive semidefinite state
`ρ`: the failure weights of its leaf logs at its leaves add up to at most the failure weight of
`log₀` plus `n · ε` times the trace of `ρ`, when `ε` bounds `2 / |Value|` over the cells. -/
theorem tsum_potential_failProjector_run_le (lg : α → HardwiredCells Rate Capacity) {ε : ℝ}
    (hε : ∀ cell : SpongeCell Rate Capacity, 2 / (Fintype.card cell.Value : ℝ) ≤ ε)
    {A : QReg} {log₀ : HardwiredCells Rate Capacity}
    {x : QuantumComp L (hardwiredSpec Rate Capacity Memory) (QuantumComp₂.Leaf B α) A}
    (hx : LogsReads lg log₀ x) {n : ℕ} (hn : IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsClassical port then 1 else 0) n)
    {ρ : Matrix (A × (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D)
      (A × (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D) ℂ} (hρ : ρ.PosSemidef) :
    ∑' p : Σ u, QuantumComp₂.Leaf B α u,
      potential (failProjector Rate Capacity Memory (lg p.2.2))
        (((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).run I x).branch p ρ) ≤
      potential (failProjector Rate Capacity Memory log₀) ρ +
        n * (ENNReal.ofReal ε * ENNReal.ofReal ρ.trace.re) :=
  tsum_potential_run_le_of_logsReads (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀) I
    (fun log ↦ failProjector Rate Capacity Memory log)
    (fun log ↦ conjTranspose_failProjector_mul_self log)
    (fun h ↦ failProjector_le_failProjector h) (ENNReal.ofReal ε)
    (fun port log σ hσ ↦ by
      have hs : ∑' r, potential (failProjector Rate Capacity Memory
          (record log port.cell (port.outcome r)))
          (((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step
            (.inl (.inr port))).branch r σ) =
          ∑' r, potential (failProjector Rate Capacity Memory
            (record log port.cell (port.outcome r)))
            (MatrixMap.conj (readPortKraus port r) σ) :=
        tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_read]; rfl
      exact hs.trans_le (tsum_potential_readPortKraus_le port log hε hσ))
    lg hx hn hρ

end logsReads

/-! ## The verifier -/

section verifierGeneric

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory] {B : QReg}

/-- A read call only reads, recording its outcome. -/
theorem logsReads_readCall (port : ReadPort Rate Capacity Memory)
    (log₀ : HardwiredCells Rate Capacity) :
    LogsReads (fun r : port.Result ↦ record log₀ port.cell (port.outcome r)) log₀
      (readCall (B := B) port) := by
  rw [readCall, QuantumComp₂.query_bind]
  refine .read port B (readSplit port) _ fun r ↦ ?_
  rw [QComp.act_bind]
  exact .primBind _ _ fun _ ↦ .pure r (extendsAll_refl _)

theorem logsReads_readCapacityKeyInCell (block : Rate) (log₀ : HardwiredCells Rate Capacity) :
    LogsReads (fun outcome ↦ record log₀ (.capacityKeyIn block) outcome) log₀
      (readCapacityKeyInCell (B := B) (Memory := Memory) block) := by
  unfold readCapacityKeyInCell
  exact (logsReads_readCall (.readCapacityKeyIn block keepMemory) log₀).map Prod.fst
    fun _ ↦ extendsAll_refl _

theorem logsReads_readCapacityKeyOutCell (rateMid : Rate) (log₀ : HardwiredCells Rate Capacity) :
    LogsReads (fun outcome ↦ record log₀ (.capacityKeyOut rateMid) outcome) log₀
      (readCapacityKeyOutCell (B := B) (Memory := Memory) rateMid) := by
  unfold readCapacityKeyOutCell
  exact (logsReads_readCall (.readCapacityKeyOut rateMid keepMemory) log₀).map Prod.fst
    fun _ ↦ extendsAll_refl _

theorem logsReads_readRateKeyCell (capacity : Capacity) (log₀ : HardwiredCells Rate Capacity) :
    LogsReads (fun outcome ↦ record log₀ (.rateKey capacity) outcome) log₀
      (readRateKeyCell (B := B) (Memory := Memory) capacity) := by
  unfold readRateKeyCell
  exact (logsReads_readCall (.readRateKey capacity keepMemory) log₀).map Prod.fst
    fun _ ↦ extendsAll_refl _

/-- A cached read of a cell only reads, recording its outcome, when the cached value is the
log's. -/
theorem logsReads_cachedRead {log₀ : HardwiredCells Rate Capacity} (cell : SpongeCell Rate Capacity)
    {logged : Option cell.Value} (hlogged : logged = log₀.cell cell)
    {read : QComp (hardwiredSpec Rate Capacity Memory) B B (Option cell.Value)}
    (hread : LogsReads (fun outcome ↦ record log₀ cell outcome) log₀ read) :
    LogsReads (fun q : {outcome : Option cell.Value //
        ∀ value, logged = some value → outcome = some value} ↦ record log₀ cell q.1) log₀
      (cachedRead logged read) := by
  subst hlogged
  rcases h : log₀.cell cell with _ | value
  · simp only [cachedRead]
    exact hread.map _ fun _ ↦ extendsAll_refl _
  · simp only [cachedRead]
    exact .pure _ (extendsAll_setCell_self h)

variable [AddCommGroup Rate] [AddCommGroup Capacity] (π : Equiv.Perm (Rate × Capacity))

/-- A round through the read ports only reads, with the leaf's log. -/
theorem logsReads_stepReads (log : HardwiredCells Rate Capacity) (state : Rate × Capacity)
    (block : Rate) :
    LogsReads (fun q : StepResult π log state block ↦ q.1.2) log
      (stepReads π (B := B) (Memory := Memory) log state block) := by
  rw [stepReads]
  refine (logsReads_cachedRead (.capacityKeyIn (state.1 + block)) rfl
    (logsReads_readCapacityKeyInCell _ _)).bind ?_
  rintro ⟨_ | keyIn, hIn⟩
  · exact .pure _ (extendsAll_setCell_none (eq_none_of_forall_none_eq hIn))
  refine (logsReads_cachedRead (.capacityKeyOut (π (state.1 + block, state.2 + keyIn)).1) rfl
    (logsReads_readCapacityKeyOutCell _ _)).bind ?_
  rintro ⟨_ | keyOut, hOut⟩
  · exact .pure _ (extendsAll_setCell_none (eq_none_of_forall_none_eq hOut))
  refine (logsReads_cachedRead (.rateKey ((π (state.1 + block, state.2 + keyIn)).2 + keyOut)) rfl
    (logsReads_readRateKeyCell _ _)).bind ?_
  rintro ⟨_ | keyRate, hRate⟩
  · exact .pure _ (extendsAll_setCell_none (eq_none_of_forall_none_eq hRate))
  · exact .pure _ (extendsAll_refl _)

/-- The blocks of an input through the read ports only read, with the leaf's log. -/
theorem logsReads_absorbReads :
    ∀ (log : HardwiredCells Rate Capacity) (state : Rate × Capacity) (blocks : List Rate),
      LogsReads (fun q : AbsorbResult π log state blocks ↦ q.1.2) log
        (absorbReads π (B := B) (Memory := Memory) log state blocks)
  | _, _, [] => .pure _ (extendsAll_refl _)
  | log, state, block :: rest => by
    rw [absorbReads]
    refine (logsReads_stepReads π log state block).bind ?_
    rintro ⟨⟨_ | state', log'⟩, h⟩
    · exact .pure _ (extendsAll_refl _)
    · exact (logsReads_absorbReads log' state' rest).map _ fun _ ↦ extendsAll_refl _

end verifierGeneric

section verifier

variable [Params] (π : Equiv.Perm SpongeState) {Memory : Type} [Fintype Memory]
  [DecidableEq Memory] {B : QReg}

/-- A query through the read ports only reads, with the leaf's log. -/
theorem logsReads_answerReads (log : ReadLog) (input : HashInput) :
    LogsReads (fun r : AnswerResult π log input ↦ r.1.2.1) log
      (answerReads π (B := B) (Memory := Memory) log input) :=
  (logsReads_absorbReads π log 0 _).map _ fun _ ↦ extendsAll_refl _

/-- A classical computation through the read ports only reads, with the leaf's log. -/
theorem logsReads_readEval {α : Type} :
    ∀ (ok : Bool) (log : ReadLog) (oa : OracleComp HashSpec α),
      LogsReads (fun p : EvalResult π log ok oa ↦ p.1.2.1) log
        (readEval π (B := B) (Memory := Memory) ok log oa)
  | _, _, .pure _ => .pure _ (extendsAll_refl _)
  | true, log, .liftBind input continuation => by
    rw [readEval]
    refine (logsReads_answerReads π log input).bind fun r ↦ ?_
    exact (logsReads_readEval _ _ _).map _ fun _ ↦ extendsAll_refl _
  | false, log, .liftBind input continuation => by
    rw [readEval]
    exact (logsReads_readEval _ _ _).map _ fun _ ↦ extendsAll_refl _

variable [ShakeTable]

/-- **The verifier only reads**, with the leaf's log, from the empty log. -/
theorem logsReads_verifyReads (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    LogsReads (fun leaf ↦ leaf.1.2.1) (emptyHardwiredCells RateBits CapacityBits)
      (verifyReads π (B := B) (Memory := Memory) publicKey message signature) :=
  logsReads_readEval π true _ _

/-- Every cell of the sponge register has at least `2^512` values. -/
theorem two_div_card_value_le (cell : SpongeCell RateBits CapacityBits) :
    2 / (Fintype.card cell.Value : ℝ) ≤ 2 / 2 ^ 512 := by
  have hcap : (Fintype.card CapacityBits : ℝ) = 2 ^ 512 := by
    rw [card_capacityBits]
    push_cast
    rfl
  have hrate : (2 : ℝ) ^ 512 ≤ Fintype.card RateBits := by
    rw [card_rateBits]
    exact_mod_cast pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by norm_num : 512 ≤ rateBits)
  cases cell with
  | capacityKeyIn block =>
    exact le_of_eq (by rw [show (Fintype.card (SpongeCell.capacityKeyIn block :
      SpongeCell RateBits CapacityBits).Value : ℝ) = Fintype.card CapacityBits from rfl, hcap])
  | capacityKeyOut rateMid =>
    exact le_of_eq (by rw [show (Fintype.card (SpongeCell.capacityKeyOut rateMid :
      SpongeCell RateBits CapacityBits).Value : ℝ) = Fintype.card CapacityBits from rfl, hcap])
  | rateKey capacity =>
    rw [show (Fintype.card (SpongeCell.rateKey capacity :
      SpongeCell RateBits CapacityBits).Value : ℝ) = Fintype.card RateBits from rfl]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hrate

/-- **The read error of the verifier.** Run on the hardwired runtime from a positive semidefinite
state `ρ`, the verifier's final states whose union view does not hold the leaf's log weigh at
most `3 · verifyRoundBound · 2 / 2^512` times the trace of `ρ`. -/
theorem tsum_potential_failProjector_verifyReads_le
    (hardwired₀ : HardwiredCells RateBits CapacityBits) (memory₀ : Memory)
    (I : LocalSig.instruments.Interp) (publicKey : PublicKey) (message : Message)
    (signature : Signature)
    {ρ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).D) ℂ}
    (hρ : ρ.PosSemidef) :
    ∑' p : Σ u, QuantumComp₂.Leaf B (EvalResult π (emptyHardwiredCells RateBits CapacityBits) true
        (Concrete.verify publicKey message signature : OracleComp HashSpec Bool)) u,
      potential (failProjector RateBits CapacityBits Memory p.2.2.1.2.1)
        (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).run I
          (verifyReads π publicKey message signature)).branch p ρ) ≤
      (3 * verifyRoundBound : ℕ) * (ENNReal.ofReal (2 / 2 ^ 512) * ENNReal.ofReal ρ.trace.re) := by
  have h := tsum_potential_failProjector_run_le I hardwired₀ memory₀ (fun leaf ↦ leaf.1.2.1)
    two_div_card_value_le (logsReads_verifyReads π (B := B) publicKey message signature)
    (isChargeBound_verifyReads_classicalCalls π publicKey message signature) hρ
  have h0 : ∀ σ : Matrix (B × HardwiredRegister RateBits CapacityBits Memory)
      (B × HardwiredRegister RateBits CapacityBits Memory) ℂ,
      potential (failProjector RateBits CapacityBits Memory
        (emptyHardwiredCells RateBits CapacityBits)) σ = 0 := fun σ ↦ by
    rw [failProjector_empty, potential_eq, conjTranspose_zero, Matrix.zero_mul, kronecker_zero,
      Matrix.zero_mul, trace_zero, Complex.zero_re, ENNReal.ofReal_zero]
  rwa [h0 ρ, zero_add] at h

/-- The read error of the verifier in the parameters: at most `3 · 2^14 · 2^-511` times the
trace. -/
theorem tsum_potential_failProjector_verifyReads_le_numeric
    (hardwired₀ : HardwiredCells RateBits CapacityBits) (memory₀ : Memory)
    (I : LocalSig.instruments.Interp) (publicKey : PublicKey) (message : Message)
    (signature : Signature)
    {ρ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).D) ℂ}
    (hρ : ρ.PosSemidef) :
    ∑' p : Σ u, QuantumComp₂.Leaf B (EvalResult π (emptyHardwiredCells RateBits CapacityBits) true
        (Concrete.verify publicKey message signature : OracleComp HashSpec Bool)) u,
      potential (failProjector RateBits CapacityBits Memory p.2.2.1.2.1)
        (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ memory₀).run I
          (verifyReads π publicKey message signature)).branch p ρ) ≤
      3 * 2 ^ 14 * ENNReal.ofReal (2 / 2 ^ 512) * ENNReal.ofReal ρ.trace.re := by
  refine (tsum_potential_failProjector_verifyReads_le π hardwired₀ memory₀ I publicKey message
    signature hρ).trans ?_
  rw [← mul_assoc]
  gcongr
  exact_mod_cast three_mul_verifyRoundBound_le

end verifier

end leanSphincs.Quantum

end
