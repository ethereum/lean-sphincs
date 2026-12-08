module

public import leanSphincs.Quantum.SpongeOracle
public import leanSphincs.Quantum.SpongeDatabase
public import VCVio.Quantum.VC.Compressed

@[expose] public section

/-!
# Three compressed oracles for the key tables, and their exactness

Slice T3 of `quantum-security/qrpm-design.md` (§3.3, G3), first step. The private register
`SpongeDatabaseRegister Rate Capacity` holds the three databases of `capacityKeyIn`,
`capacityKeyOut` and `rateKey`, all started empty; each port of `spongeKeySpec` applies VCVio's
compressed oracle (`Quantum.compressedOracle`) to its query register and its own database, and
the identity to the other two (`spongeCompressed`, `spongeCompressedRuntime`). This is the
oracle whose database register "records which cells the adversary has queried" (design note
§3.3); the hardwired runtime of the later T3 files fixes some cells of it.

**Exactness** (`evalDistMap_spongeCompressedRuntime`): every program over `spongeKeySpec`,
observed through any function of its leaf, has the same law against `spongeCompressedRuntime`
as against uniformly random keys (`spongeKeysEvalDistMap` of `Quantum/SpongeOracle.lean`). The
proof follows VCVio's one-function proof (`Quantum.outcomeLawWith_compressedRuntime`), after
Zhandry's compressed-oracle argument. Tabulating the three key functions as three total
databases and compressing every cell, `tabulateKeys = compressSpongeDatabases * basisMatrix
ofKeys`, is an isometry from the register of key triples, started in the uniform superposition
(`spongePurified`), to the database register; it intertwines the ports, since every port is the
table oracle of its database conjugated by the compression of all three databases
(`onFactor_compressedOracle_eq_conj`). Reading the key register at a triple intertwines the
purified oracle with the oracles of that triple (`spongeKeysRuntime_step_intertwine`), and these
rows resolve the identity (`evalDistMap_eq_sum_of_rows`).

Nothing in this file depends on the scheme.
-/

open MeasureTheory Matrix
open scoped Kronecker ENNReal NNReal

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## The database register -/

/-- The register of the three databases: `capacityKeyIn`, `capacityKeyOut`, `rateKey`, in the
order of `SpongeKeys` and `SpongeDatabases`. -/
abbrev SpongeDatabaseRegister (Rate Capacity : Type) :=
  Database Rate Capacity × Database Rate Capacity × Database Capacity Rate

/-- The databases held by a basis state of the register. -/
def SpongeDatabaseRegister.toSpongeDatabases {Rate Capacity : Type}
    (register : SpongeDatabaseRegister Rate Capacity) : SpongeDatabases Rate Capacity :=
  ⟨register.1, register.2.1, register.2.2⟩

/-- The register split for the port `capacityKeyIn`: its query register with the database of
`capacityKeyIn`, then the two other databases. -/
def splitCapacityKeyIn (Query : Type) {Rate Capacity : Type} :
    Query × SpongeDatabaseRegister Rate Capacity ≃
      (Query × Database Rate Capacity) × (Database Rate Capacity × Database Capacity Rate) :=
  (Equiv.prodAssoc Query _ _).symm

/-- The register split for the port `capacityKeyOut`: its query register with the database of
`capacityKeyOut`, then the two other databases. -/
def splitCapacityKeyOut (Query : Type) {Rate Capacity : Type} :
    Query × SpongeDatabaseRegister Rate Capacity ≃
      (Query × Database Rate Capacity) × (Database Rate Capacity × Database Capacity Rate) where
  toFun p := ((p.1, p.2.2.1), (p.2.1, p.2.2.2))
  invFun p := (p.1.1, (p.2.1, p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The register split for the port `rateKey`: its query register with the database of
`rateKey`, then the two other databases. -/
def splitRateKey (Query : Type) {Rate Capacity : Type} :
    Query × SpongeDatabaseRegister Rate Capacity ≃
      (Query × Database Capacity Rate) × (Database Rate Capacity × Database Rate Capacity) where
  toFun p := ((p.1, p.2.2.2), (p.2.1, p.2.2.1))
  invFun p := (p.1.1, (p.2.1, p.2.2, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Table oracles conjugated by compression -/

section conjForm

variable {Cell Value Register Register' : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value]
  [DecidableEq Value] [AddCommGroup Value] [Fintype Register] [DecidableEq Register]
  [Fintype Register'] [DecidableEq Register']

/-- **A compressed oracle on one factor is a conjugated table oracle.** If the compression of the
factor's database is `compressFactor` on the register, the standard oracle on the factor is the
table oracle of `read`, and `involution` is an involution commuting with that table oracle with
`compress = compressFactor * involution = involution * compressFactor`, then the compressed
oracle on the factor is the table oracle conjugated by `compress`. -/
theorem onFactor_compressedOracle_eq_conj {Block : Type} [Fintype Block] [DecidableEq Block]
    (e : (Cell × Value) × Register ≃ ((Cell × Value) × Database Cell Value) × Block)
    (read : Register → Cell → Value)
    (compressFactor involution compress : Matrix Register Register ℂ)
    (hcompress :
      onFactor e ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressAll Cell Value) =
        (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressFactor)
    (hstandard : onFactor e (standardOracle Cell Value) = tableOracle read)
    (hinvolution : involution * involution = 1)
    (hcomm : tableOracle read * ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ involution) =
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ involution) * tableOracle read)
    (h₁ : compress = compressFactor * involution) (h₂ : compress = involution * compressFactor) :
    onFactor e (compressedOracle Cell Value) =
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compress) * tableOracle read *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compress) := by
  have hk (M N : Matrix Register Register ℂ) :
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ M) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ N) =
      (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ (M * N) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [compressedOracle, onFactor_mul, onFactor_mul, hcompress, hstandard]
  calc ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressFactor) * tableOracle read *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressFactor)
      = ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressFactor) * tableOracle read *
          (((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ involution) *
            ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ involution)) *
          ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressFactor) := by
        rw [hk, hinvolution, one_kronecker_one, Matrix.mul_one]
    _ = ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressFactor) *
          ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ involution) * tableOracle read *
          (((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ involution) *
            ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressFactor)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (tableOracle read), hcomm, Matrix.mul_assoc]
    _ = _ := by rw [hk, hk, ← h₁, ← h₂]

/-- A conjugated table oracle, intertwined with tabulating along `tabulate` and compressing with
`compress`. -/
theorem conj_tableOracle_mul_one_kronecker (read : Register → Cell → Value)
    (read' : Register' → Cell → Value) (compress : Matrix Register Register ℂ)
    (hcompress : compress * compress = 1) (tabulate : Register' → Register)
    (hread : ∀ table, read (tabulate table) = read' table) :
    ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compress) * tableOracle read *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compress) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ (compress * basisMatrix tabulate)) =
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ (compress * basisMatrix tabulate)) *
        tableOracle read' := by
  have hk (M : Matrix Register Register ℂ) (N : Matrix Register Register' ℂ) :
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ M) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ N) =
      (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ (M * N) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc _ ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compress), hk,
    ← Matrix.mul_assoc compress, hcompress, Matrix.one_mul, Matrix.mul_assoc,
    tableOracle_mul_one_kronecker_basisMatrix hread, ← Matrix.mul_assoc, hk]

end conjForm

/-! ## Rows of a register -/

section rows

variable {Register : Type} [Fintype Register] [DecidableEq Register]

/-- Reading a register at `table`: the row `⟨table|`. -/
def rowAt (table : Register) : Matrix Unit Register ℂ :=
  Matrix.of fun _ table' ↦ if table' = table then 1 else 0

/-- The rows `⟨table|` resolve the identity. -/
theorem sum_conjTranspose_rowAt_mul_self :
    ∑ table : Register, (rowAt table)ᴴ * rowAt table = 1 := by
  ext table' table''
  simp [Matrix.sum_apply, Matrix.mul_apply, rowAt, Matrix.one_apply, eq_comm]

/-- Reading an operator at `table` leaves its diagonal entry at `table`. -/
theorem conj_rowAt (table : Register) (ρ : Matrix Register Register ℂ) :
    MatrixMap.conj (rowAt table) ρ = Matrix.of fun _ _ ↦ ρ table table := by
  ext ⟨⟩ ⟨⟩
  simp [MatrixMap.conj_apply, Matrix.mul_apply, rowAt, conjTranspose_apply]

variable {Cell Value : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value] [DecidableEq Value]
  [AddCommGroup Value]

/-- Reading the table register at `table` intertwines the table oracle of `read` with the oracle
unitary of `read table`. -/
theorem oracleUnitary_kronecker_one_mul_one_kronecker_rowAt (read : Register → Cell → Value)
    (table : Register) :
    (oracleUnitary (read table) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ rowAt table) =
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ rowAt table) * tableOracle read := by
  ext ⟨m, u⟩ ⟨m', table'⟩
  by_cases htable : table' = table
  · subst htable
    simp only [rowAt, Matrix.mul_apply, kroneckerMap_apply, oracleUnitary_apply,
      one_apply_eq, mul_one, Matrix.one_apply, of_apply, ↓reduceIte, mul_ite, mul_zero,
      Fintype.sum_prod_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, tableOracle_apply,
      tableOracleEquiv_apply, oracleEquiv_apply, ite_mul, one_mul, zero_mul, Prod.mk.injEq,
      and_true, Finset.sum_ite_eq]
    split_ifs <;> simp_all
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, rowAt, oracleUnitary_apply,
      tableOracle_apply, Matrix.one_apply, htable, Ne.symm htable]

end rows

/-- `(A ⊗ B) (ρ ⊗ σ) (A ⊗ B)ᴴ = (A ρ Aᴴ) ⊗ (B σ Bᴴ)`. -/
theorem conj_kronecker_kronecker {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] (K : Matrix m n ℂ) (K' : Matrix p q ℂ) (ρ : Matrix n n ℂ) (σ : Matrix q q ℂ) :
    MatrixMap.conj (K ⊗ₖ K') (ρ ⊗ₖ σ) = MatrixMap.conj K ρ ⊗ₖ MatrixMap.conj K' σ := by
  simp only [MatrixMap.conj_apply, conjTranspose_kronecker, ← mul_kronecker_mul]

/-- **The trace-weighted mixture form of a family of row intertwiners.** If rows `M ω` resolve
the identity, intertwine the steps of `E` with those of `F ω`, and send the initial substate of
`E` to `c ω` times that of `F ω`, then every observed law against `E` is the `c`-mixture of the
laws against the `F ω`. -/
theorem evalDistMap_eq_sum_of_rows {spec : QuantumOracleSpec.{0, 0}}
    {Ω : Type*} [Fintype Ω] (E : QuantumRuntime spec)
    (F : Ω → QuantumRuntime spec) (M : ∀ ω, Matrix (F ω).D E.D ℂ) (c : Ω → ℝ≥0)
    (hM : ∑ ω, (M ω)ᴴ * M ω = 1)
    (hstep : ∀ ω i r, ((F ω).step i).branch r ∘ₗ
        (MatrixMap.conj (M ω)).amplifyLeft (spec.In i) =
      (MatrixMap.conj (M ω)).amplifyLeft (spec.Out i) ∘ₗ (E.step i).branch r)
    (hinit : ∀ ω, MatrixMap.conj (M ω) E.init.matrix =
      ((c ω : ℝ) : ℂ) • (F ω).init.matrix)
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L spec W A) (ρ : SubState A) {γ : Type*} [MeasurableSpace γ]
    (f : (Σ u, W u) → γ) :
    E.evalDistMap I x ρ f = ∑ ω, (c ω : ℝ≥0∞) • (F ω).evalDistMap I x ρ f := by
  have htr (p : Σ u, W u) : (E.jointPost I x ρ p).matrix.trace =
      ∑ ω, ((c ω : ℝ) : ℂ) * ((F ω).jointPost I x ρ p).matrix.trace := by
    rw [← MatrixMap.sum_trace_amplifyLeft_conj M hM]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hsim := QuantumRuntime.simulation (R₁ := E) (R₂ := (F ω))
      (V := MatrixMap.conj (M ω)) I (hstep ω) x p
    have h' := LinearMap.congr_fun hsim (ρ.matrix ⊗ₖ E.init.matrix)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_kronecker, hinit,
      kronecker_smul, map_smul] at h'
    rw [QuantumRuntime.matrix_jointPost, QuantumRuntime.matrix_jointPost, ← h', Matrix.trace_smul,
      smul_eq_mul]
  refine Measure.ext fun s hs ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply, QuantumRuntime.evalDistMap_apply _ _ _ _ _ hs]
  simp only [smul_apply, smul_eq_mul, QuantumRuntime.evalDistMap_apply _ _ _ _ _ hs,
    htr, Complex.re_sum, Complex.re_ofReal_mul, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine tsum_congr fun p ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [ENNReal.ofReal_mul (c ω).coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_assoc]
  · exact fun ω _ ↦ mul_nonneg (c ω).coe_nonneg (SubState.trace_re_nonneg _)

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- Decidable equality of the database register, named so that instance search on registers
built from it stays small. -/
instance (priority := high) SpongeDatabaseRegister.instDecidableEq :
    DecidableEq (SpongeDatabaseRegister Rate Capacity) :=
  inferInstanceAs
    (DecidableEq (Database Rate Capacity × Database Rate Capacity × Database Capacity Rate))

/-- The database register is finite. -/
instance (priority := high) SpongeDatabaseRegister.instFintype :
    Fintype (SpongeDatabaseRegister Rate Capacity) :=
  inferInstanceAs
    (Fintype (Database Rate Capacity × Database Rate Capacity × Database Capacity Rate))

/-! ## Compression and tabulation of three databases -/

/-- The key triples, as the plain product type the purified oracle holds. -/
abbrev KeyTriple (Rate Capacity : Type) :=
  (Rate → Capacity) × (Rate → Capacity) × (Capacity → Rate)

variable (Rate Capacity) in
/-- Compressing every cell of the three databases. -/
noncomputable def compressSpongeDatabases :
    Matrix (SpongeDatabaseRegister Rate Capacity) (SpongeDatabaseRegister Rate Capacity) ℂ :=
  compressAll Rate Capacity ⊗ₖ (compressAll Rate Capacity ⊗ₖ compressAll Capacity Rate)

/-- Tabulating three key functions as three total databases. -/
def ofKeyTriple (triple : KeyTriple Rate Capacity) : SpongeDatabaseRegister Rate Capacity :=
  (Database.ofFun triple.1, Database.ofFun triple.2.1, Database.ofFun triple.2.2)

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem ofKeyTriple_injective :
    Function.Injective (ofKeyTriple (Rate := Rate) (Capacity := Capacity)) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [ofKeyTriple, Prod.mk.injEq] at h
  rw [Database.ofFun_injective h.1, Database.ofFun_injective h.2.1,
    Database.ofFun_injective h.2.2]

theorem conjTranspose_compressSpongeDatabases :
    (compressSpongeDatabases Rate Capacity)ᴴ = compressSpongeDatabases Rate Capacity := by
  simp only [compressSpongeDatabases, conjTranspose_kronecker, conjTranspose_compressAll]

theorem basisMatrix_ofKeyTriple :
    basisMatrix (ofKeyTriple (Rate := Rate) (Capacity := Capacity)) =
      basisMatrix Database.ofFun ⊗ₖ (basisMatrix Database.ofFun ⊗ₖ basisMatrix Database.ofFun) := by
  ext ⟨a, b, c⟩ ⟨f, g, g'⟩
  simp only [basisMatrix_apply, kroneckerMap_apply, ofKeyTriple, Prod.mk.injEq,
    ite_zero_mul_ite_zero, mul_one]

variable [AddCommGroup Rate] [AddCommGroup Capacity]

theorem compressSpongeDatabases_mul_self :
    compressSpongeDatabases Rate Capacity * compressSpongeDatabases Rate Capacity = 1 := by
  simp only [compressSpongeDatabases, ← mul_kronecker_mul, compressAll_mul_self,
    one_kronecker_one]

/-! ## The runtimes -/

variable (Rate Capacity) in
/-- **Three compressed oracles.** The private register holds the databases of `capacityKeyIn`,
`capacityKeyOut` and `rateKey`, started empty; each port applies the compressed oracle to its
query register and its own database, with the identity on the other two databases. -/
@[reducible]
noncomputable def spongeCompressed : EmulatedOracle SpongeKeyPort (spongeKeyRegister Rate Capacity)
    where
  S := QReg.of (SpongeDatabaseRegister Rate Capacity)
  init := SubState.basis (Database.empty, Database.empty, Database.empty)
  U
    | .capacityKeyIn =>
      onFactor (splitCapacityKeyIn (Rate × Capacity)) (compressedOracle Rate Capacity)
    | .capacityKeyOut =>
      onFactor (splitCapacityKeyOut (Rate × Capacity)) (compressedOracle Rate Capacity)
    | .rateKey => onFactor (splitRateKey (Capacity × Rate)) (compressedOracle Capacity Rate)
  unitary
    | .capacityKeyIn => onFactor_mem_unitaryGroup _ compressedOracle_mem_unitaryGroup
    | .capacityKeyOut => onFactor_mem_unitaryGroup _ compressedOracle_mem_unitaryGroup
    | .rateKey => onFactor_mem_unitaryGroup _ compressedOracle_mem_unitaryGroup

variable (Rate Capacity) in
/-- The runtime of the three compressed oracles, for programs over `spongeKeySpec`. -/
@[reducible]
noncomputable def spongeCompressedRuntime : QuantumRuntime (spongeKeySpec Rate Capacity) :=
  (spongeCompressed Rate Capacity).toRuntime

variable (Rate Capacity) in
/-- The purified oracle of three key functions: the private register holds the triple, started
in the uniform superposition, and each port applies the table oracle of its function. -/
@[reducible]
noncomputable def spongePurified : EmulatedOracle SpongeKeyPort (spongeKeyRegister Rate Capacity)
    where
  S := QReg.of (KeyTriple Rate Capacity)
  init := (uniformFunctionState Rate Capacity).prod
    ((uniformFunctionState Rate Capacity).prod (uniformFunctionState Capacity Rate))
  U
    | .capacityKeyIn => tableOracle fun triple : KeyTriple Rate Capacity ↦ triple.1
    | .capacityKeyOut => tableOracle fun triple : KeyTriple Rate Capacity ↦ triple.2.1
    | .rateKey => tableOracle fun triple : KeyTriple Rate Capacity ↦ triple.2.2
  unitary
    | .capacityKeyIn => mem_unitaryGroup_iff'.mpr (conjTranspose_tableOracle_mul_self _)
    | .capacityKeyOut => mem_unitaryGroup_iff'.mpr (conjTranspose_tableOracle_mul_self _)
    | .rateKey => mem_unitaryGroup_iff'.mpr (conjTranspose_tableOracle_mul_self _)

/-! ## The ports as conjugated table oracles -/

theorem spongeCompressed_U_capacityKeyIn :
    (spongeCompressed Rate Capacity).U .capacityKeyIn =
      ((1 : Matrix (Rate × Capacity) (Rate × Capacity) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) *
        tableOracle (fun register : SpongeDatabaseRegister Rate Capacity ↦ register.1.lookup) *
        ((1 : Matrix (Rate × Capacity) (Rate × Capacity) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) := by
  refine onFactor_compressedOracle_eq_conj (splitCapacityKeyIn (Rate × Capacity)) _
    (compressAll Rate Capacity ⊗ₖ
      (1 : Matrix (Database Rate Capacity × Database Capacity Rate) _ ℂ))
    ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      (compressAll Rate Capacity ⊗ₖ compressAll Capacity Rate))
    (compressSpongeDatabases Rate Capacity) ?_ ?_ ?_ ?_ ?_ ?_
  · ext ⟨m, dIn, rest⟩ ⟨m', dIn', rest'⟩
    by_cases hrest : rest = rest' <;>
      simp [onFactor_apply, splitCapacityKeyIn, kroneckerMap_apply, Matrix.one_apply, hrest]
  · rw [standardOracle, tableOracle, tableOracle, onFactor_basisMatrix]
    congr 1
  · simp only [← mul_kronecker_mul, Matrix.one_mul, compressAll_mul_self, one_kronecker_one]
  · refine tableOracle_mul_one_kronecker_comm _ ?_
    rintro ⟨dIn, rest⟩ ⟨dIn', rest'⟩ h
    by_cases hd : dIn = dIn'
    · subst hd
      rfl
    · exact absurd (by simp [kroneckerMap_apply, hd]) h
  · simp only [compressSpongeDatabases, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  · simp only [compressSpongeDatabases, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem spongeCompressed_U_capacityKeyOut :
    (spongeCompressed Rate Capacity).U .capacityKeyOut =
      ((1 : Matrix (Rate × Capacity) (Rate × Capacity) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) *
        tableOracle (fun register : SpongeDatabaseRegister Rate Capacity ↦ register.2.1.lookup) *
        ((1 : Matrix (Rate × Capacity) (Rate × Capacity) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) := by
  refine onFactor_compressedOracle_eq_conj (splitCapacityKeyOut (Rate × Capacity)) _
    ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      (compressAll Rate Capacity ⊗ₖ
        (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ)))
    (compressAll Rate Capacity ⊗ₖ
      ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
        compressAll Capacity Rate))
    (compressSpongeDatabases Rate Capacity) ?_ ?_ ?_ ?_ ?_ ?_
  · ext ⟨m, dIn, dOut, dRate⟩ ⟨m', dIn', dOut', dRate'⟩
    by_cases h₁ : dIn = dIn' <;> by_cases h₂ : dRate = dRate' <;>
      simp [onFactor_apply, splitCapacityKeyOut, kroneckerMap_apply, Matrix.one_apply, h₁, h₂]
  · rw [standardOracle, tableOracle, tableOracle, onFactor_basisMatrix]
    congr 1
  · simp only [← mul_kronecker_mul, Matrix.one_mul, compressAll_mul_self, one_kronecker_one]
  · refine tableOracle_mul_one_kronecker_comm _ ?_
    rintro ⟨dIn, dOut, dRate⟩ ⟨dIn', dOut', dRate'⟩ h
    by_cases hd : dOut = dOut'
    · subst hd
      rfl
    · exact absurd (by simp [kroneckerMap_apply, hd]) h
  · simp only [compressSpongeDatabases, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  · simp only [compressSpongeDatabases, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem spongeCompressed_U_rateKey :
    (spongeCompressed Rate Capacity).U .rateKey =
      ((1 : Matrix (Capacity × Rate) (Capacity × Rate) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) *
        tableOracle (fun register : SpongeDatabaseRegister Rate Capacity ↦ register.2.2.lookup) *
        ((1 : Matrix (Capacity × Rate) (Capacity × Rate) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) := by
  refine onFactor_compressedOracle_eq_conj (splitRateKey (Capacity × Rate)) _
    ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
        compressAll Capacity Rate))
    (compressAll Rate Capacity ⊗ₖ
      (compressAll Rate Capacity ⊗ₖ
        (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ)))
    (compressSpongeDatabases Rate Capacity) ?_ ?_ ?_ ?_ ?_ ?_
  · ext ⟨m, dIn, dOut, dRate⟩ ⟨m', dIn', dOut', dRate'⟩
    by_cases h₁ : dIn = dIn' <;> by_cases h₂ : dOut = dOut' <;>
      simp [onFactor_apply, splitRateKey, kroneckerMap_apply, Matrix.one_apply, h₁, h₂]
  · rw [standardOracle, tableOracle, tableOracle, onFactor_basisMatrix]
    congr 1
  · simp only [← mul_kronecker_mul, Matrix.one_mul, compressAll_mul_self, one_kronecker_one]
  · refine tableOracle_mul_one_kronecker_comm _ ?_
    rintro ⟨dIn, dOut, dRate⟩ ⟨dIn', dOut', dRate'⟩ h
    by_cases hd : dRate = dRate'
    · subst hd
      rfl
    · exact absurd (by simp [kroneckerMap_apply, hd]) h
  · simp only [compressSpongeDatabases, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  · simp only [compressSpongeDatabases, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-! ## The compressed oracles simulate the purified oracle -/

variable (Rate Capacity) in
/-- Tabulating the three key functions and compressing every cell, from the register of the
purified oracle to that of the compressed oracles. -/
noncomputable def tabulateKeys :
    Matrix (spongeCompressed Rate Capacity).S (spongePurified Rate Capacity).S ℂ :=
  compressSpongeDatabases Rate Capacity * basisMatrix ofKeyTriple

/-- Tabulating and compressing intertwines every port. -/
theorem spongeCompressed_U_mul_one_kronecker (port : SpongeKeyPort) :
    (spongeCompressed Rate Capacity).U port * (1 ⊗ₖ tabulateKeys Rate Capacity) =
      (1 ⊗ₖ tabulateKeys Rate Capacity) * (spongePurified Rate Capacity).U port := by
  cases port
  · rw [spongeCompressed_U_capacityKeyIn]
    exact conj_tableOracle_mul_one_kronecker _ _ _ compressSpongeDatabases_mul_self _
      fun triple ↦ Database.lookup_ofFun triple.1
  · rw [spongeCompressed_U_capacityKeyOut]
    exact conj_tableOracle_mul_one_kronecker _ _ _ compressSpongeDatabases_mul_self _
      fun triple ↦ Database.lookup_ofFun triple.2.1
  · rw [spongeCompressed_U_rateKey]
    exact conj_tableOracle_mul_one_kronecker _ _ _ compressSpongeDatabases_mul_self _
      fun triple ↦ Database.lookup_ofFun triple.2.2

/-- Tabulating and compressing is an isometry. -/
theorem conjTranspose_tabulateKeys_mul_self :
    (tabulateKeys Rate Capacity)ᴴ * tabulateKeys Rate Capacity = 1 := by
  change (compressSpongeDatabases Rate Capacity * basisMatrix ofKeyTriple)ᴴ *
    (compressSpongeDatabases Rate Capacity * basisMatrix ofKeyTriple) =
    (1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ)
  rw [conjTranspose_mul, conjTranspose_compressSpongeDatabases, Matrix.mul_assoc,
    ← Matrix.mul_assoc (compressSpongeDatabases Rate Capacity), compressSpongeDatabases_mul_self,
    Matrix.one_mul, conjTranspose_basisMatrix_mul_self ofKeyTriple_injective]

/-- Tabulating and compressing sends the uniform superposition to the empty databases. -/
theorem conj_tabulateKeys_init :
    MatrixMap.conj (tabulateKeys Rate Capacity) (spongePurified Rate Capacity).init.matrix =
      (spongeCompressed Rate Capacity).init.matrix := by
  change MatrixMap.conj (compressSpongeDatabases Rate Capacity * basisMatrix ofKeyTriple)
      ((uniformFunctionState Rate Capacity).matrix ⊗ₖ
        ((uniformFunctionState Rate Capacity).matrix ⊗ₖ
          (uniformFunctionState Capacity Rate).matrix)) =
    (SubState.basis ((Database.empty : Database Rate Capacity),
      (Database.empty : Database Rate Capacity), (Database.empty : Database Capacity Rate))).matrix
  rw [basisMatrix_ofKeyTriple, compressSpongeDatabases, ← mul_kronecker_mul, ← mul_kronecker_mul,
    conj_kronecker_kronecker, conj_kronecker_kronecker,
    conj_compressAll_mul_basisMatrix_uniformFunctionState,
    conj_compressAll_mul_basisMatrix_uniformFunctionState, ← SubState.matrix_prod,
    ← SubState.matrix_prod, SubState.basis_prod_basis, SubState.basis_prod_basis]

/-! ## The purified oracle is the experiment -/

variable (Rate Capacity) in
/-- The runtime of the purified oracle, for programs over `spongeKeySpec`. -/
@[reducible]
noncomputable def spongePurifiedRuntime : QuantumRuntime (spongeKeySpec Rate Capacity) :=
  (spongePurified Rate Capacity).toRuntime

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- The uniform superposition over functions has diagonal entries `|Value|^(-|Cell|)`. -/
theorem uniformFunctionState_apply_self {Cell Value : Type} [Fintype Cell] [DecidableEq Cell]
    [Fintype Value] [DecidableEq Value] [Nonempty Value] (H : Cell → Value) :
    (uniformFunctionState Cell Value).matrix H H =
      (Fintype.card Value : ℂ)⁻¹ ^ Fintype.card Cell := by
  have h := congrFun (congrFun (conj_evalRow_uniformFunctionState H) ()) ()
  rw [show evalRow H = rowAt H from rfl, conj_rowAt, SubState.matrix_basis] at h
  simpa using h

/-- Reading the uniform superposition over triples at `triple` leaves the weight
`1 / #triples`. -/
theorem conj_rowAt_uniform (triple : KeyTriple Rate Capacity) :
    MatrixMap.conj (rowAt triple) ((uniformFunctionState Rate Capacity).matrix ⊗ₖ
        ((uniformFunctionState Rate Capacity).matrix ⊗ₖ
          (uniformFunctionState Capacity Rate).matrix)) =
      (((Fintype.card (KeyTriple Rate Capacity) : ℝ≥0)⁻¹ : ℝ) : ℂ) •
        (SubState.basis ()).matrix := by
  rw [conj_rowAt, SubState.matrix_basis]
  ext ⟨⟩ ⟨⟩
  rw [Matrix.smul_apply, single_apply_same, smul_eq_mul, mul_one]
  simp only [of_apply, kroneckerMap_apply, uniformFunctionState_apply_self, Fintype.card_prod,
    Fintype.card_fun]
  push_cast
  ring

/-- The rows of the triples intertwine the purified oracle with the key oracles of the
triples. -/
theorem spongeKeysRuntime_step_intertwine (triple : KeyTriple Rate Capacity) (port : SpongeKeyPort)
    (r : Unit) :
    ((spongeKeysRuntime (SpongeKeys.equivProd.symm triple)).step port).branch r ∘ₗ
        (MatrixMap.conj (rowAt triple)).amplifyLeft ((spongeKeySpec Rate Capacity).In port) =
      (MatrixMap.conj (rowAt triple)).amplifyLeft ((spongeKeySpec Rate Capacity).Out port) ∘ₗ
        ((spongePurifiedRuntime Rate Capacity).step port).branch r := by
  cases port
  · change (MatrixMap.conj (oracleUnitary triple.1)).amplify Unit ∘ₗ
        (MatrixMap.conj (rowAt triple)).amplifyLeft (Rate × Capacity) =
      (MatrixMap.conj (rowAt triple)).amplifyLeft (Rate × Capacity) ∘ₗ
        MatrixMap.conj (tableOracle fun triple : KeyTriple Rate Capacity ↦ triple.1)
    rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_rowAt
        (fun triple : KeyTriple Rate Capacity ↦ triple.1)]
  · change (MatrixMap.conj (oracleUnitary triple.2.1)).amplify Unit ∘ₗ
        (MatrixMap.conj (rowAt triple)).amplifyLeft (Rate × Capacity) =
      (MatrixMap.conj (rowAt triple)).amplifyLeft (Rate × Capacity) ∘ₗ
        MatrixMap.conj (tableOracle fun triple : KeyTriple Rate Capacity ↦ triple.2.1)
    rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_rowAt
        (fun triple : KeyTriple Rate Capacity ↦ triple.2.1)]
  · change (MatrixMap.conj (oracleUnitary triple.2.2)).amplify Unit ∘ₗ
        (MatrixMap.conj (rowAt triple)).amplifyLeft (Capacity × Rate) =
      (MatrixMap.conj (rowAt triple)).amplifyLeft (Capacity × Rate) ∘ₗ
        MatrixMap.conj (tableOracle fun triple : KeyTriple Rate Capacity ↦ triple.2.2)
    rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_rowAt
        (fun triple : KeyTriple Rate Capacity ↦ triple.2.2)]

/-! ## The main theorem -/

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- **The three compressed oracles are exactly the experiment.** Every program over
`spongeKeySpec`, observed through any function of its leaf, has the same law against the three
compressed oracles started empty as against uniformly random keys. -/
theorem evalDistMap_spongeCompressedRuntime {γ : Type*} [MeasurableSpace γ] (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (ρ : SubState A) (f : (Σ u, W u) → γ) :
    (spongeCompressedRuntime Rate Capacity).evalDistMap I x ρ f =
      spongeKeysEvalDistMap I x ρ fun _ ↦ f := by
  refine (EmulatedOracle.outcomeLawWith_eq_of_intertwine (spongePurified Rate Capacity)
    (spongeCompressed Rate Capacity) (tabulateKeys Rate Capacity)
    conjTranspose_tabulateKeys_mul_self spongeCompressed_U_mul_one_kronecker
    conj_tabulateKeys_init I x ρ f).trans ?_
  refine (evalDistMap_eq_sum_of_rows (spongePurifiedRuntime Rate Capacity)
    (fun triple ↦ spongeKeysRuntime (SpongeKeys.equivProd.symm triple)) (fun triple ↦ rowAt triple)
    (fun _ ↦ (Fintype.card (KeyTriple Rate Capacity) : ℝ≥0)⁻¹)
    (by exact sum_conjTranspose_rowAt_mul_self)
    (fun triple port r ↦ by exact spongeKeysRuntime_step_intertwine triple port r)
    (fun triple ↦ by exact conj_rowAt_uniform triple) I x ρ f).trans ?_
  rw [spongeKeysEvalDistMap_eq_sum, Finset.smul_sum,
    ← Fintype.sum_equiv SpongeKeys.equivProd.symm _ _ fun _ ↦ rfl,
    Fintype.card_congr (SpongeKeys.equivProd (Rate := Rate) (Capacity := Capacity))]
  refine Finset.sum_congr rfl fun triple _ ↦ ?_
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]

/-- The law of the leaf against the three compressed oracles is the law of the experiment. -/
theorem evalDist_spongeCompressedRuntime [MeasurableSpace (Σ u, W u)] (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (ρ : SubState A) :
    (spongeCompressedRuntime Rate Capacity).evalDist I x ρ = spongeKeysEvalDist I x ρ := by
  rw [← QuantumRuntime.evalDistMap_id, evalDistMap_spongeCompressedRuntime,
    spongeKeysEvalDistMap_id]

end leanSphincs.Quantum

end
