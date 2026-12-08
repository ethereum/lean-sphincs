module

public import leanSphincs.Quantum.HardwiredRuntime
public import VCVio.Quantum.Comp.Hybrid

@[expose] public section

/-!
# The hidden-cell hybrid: the table runtime against the programmed runtime

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, G3 against G4), the generic part. Both
runtimes act on the register `HardwiredRegister Rate Capacity Memory` of the hardwired runtime
(`Quantum/HardwiredRuntime.lean`), started at `(∅, ∅, memory₀)`, and have its signature
`hardwiredSpec Rate Capacity Memory`. A table `table : HardwiredCells Rate Capacity` holds the
cells of the honest table with their values.

* **The programmed runtime** (`programmedRuntime`, the design note's G4) is
  `spongeHardwiredRuntime` with no hardwired cell at the start: the program ports hardwire cells
  as they become public.
* **The table runtime** (`tableRuntime table`, the design note's G3) hardwires every cell of
  `table` from the start: its sponge and read ports use the view `hardwiredView W table` (the
  hardwired cells `W` of the register over `table`) where the programmed runtime uses `W`. Its
  program ports are those of the programmed runtime.

The two runtimes differ only at the *hidden* cells, those of `table` that are not hardwired in
`W`. The Kraus weight of the difference of an adversary call or a read call
(`krausWeight_le_hiddenMass`) is at most `4` times the hidden mass of its input (`hiddenMass`:
the mass of the query inputs at a hidden cell, for a sponge port; the mass of the states in which
the read cell is hidden, for a read port); the program ports are equal, so their difference has
weight `0` (`krausWeight_program_eq_zero`). VCVio's square-root hybrid then gives
`√P_table ≤ √P_programmed + ∑ⱼ √(4 μⱼ)` when the hidden mass of the `j`-th call of the run
against the programmed runtime is at most `μⱼ` (`rpow_inv_two_evalDistMap_tableRuntime_le`).

**Status.** This file bounds the distance between the two runtimes by the hidden masses; the
hidden masses themselves (the design note's view lemma, averaged over the honest table) are
bounded in the later parts of slice S3. No security theorem is proved here.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Diagonal masses and Kraus differences supported on a set -/

section operator

/-- The diagonal mass of a set of basis states. -/
noncomputable def diagonalMass {α : Type} [Fintype α] (S : Set α) (σ : Matrix α α ℂ) : ℝ≥0∞ :=
  ∑ a, S.indicator (fun a ↦ ENNReal.ofReal (σ a a).re) a

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]

/-- The projector on a set of basis states. -/
noncomputable def setProjector (S : Set n) : Matrix n n ℂ :=
  diagonal (S.indicator 1)

omit [Fintype n] in
theorem conjTranspose_setProjector (S : Set n) : (setProjector S)ᴴ = setProjector S := by
  rw [setProjector, diagonal_conjTranspose]
  congr 1
  funext a
  by_cases h : a ∈ S <;> simp [h]

theorem setProjector_mul_self (S : Set n) : setProjector S * setProjector S = setProjector S := by
  rw [setProjector, diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases h : a ∈ S <;> simp [h]

/-- The weight of the projector on `S` is the diagonal mass of `S`. -/
theorem ofReal_trace_setProjector_mul (S : Set n) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    ENNReal.ofReal (setProjector S * σ).trace.re = diagonalMass S σ := by
  have hd : ∀ a, 0 ≤ (σ a a).re := fun a ↦ (Complex.nonneg_iff.1 hσ.diag_nonneg).1
  have ht : (setProjector S * σ).trace.re = ∑ a, (S.indicator 1 a * σ a a).re := by
    simp only [setProjector, Matrix.trace, Matrix.diag, diagonal_mul, Complex.re_sum]
  have hnn : ∀ a ∈ Finset.univ, 0 ≤ (S.indicator (1 : n → ℂ) a * σ a a).re := fun a _ ↦ by
    by_cases h : a ∈ S <;> simp [h, hd a]
  rw [ht, ENNReal.ofReal_sum_of_nonneg hnn, diagonalMass]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : a ∈ S <;> simp [h]

omit [Fintype m] in
/-- A difference of two operators that agree on the columns outside `S` is supported on `S`. -/
theorem sub_eq_sub_mul_setProjector (K K' : Matrix m n ℂ) (S : Set n)
    (h : ∀ i j, j ∉ S → K i j = K' i j) : K - K' = (K - K') * setProjector S := by
  ext i j
  rw [setProjector, mul_diagonal]
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj, h i j hj]

/-- **The Kraus weight of a difference supported on a set.** For two complete Kraus families
whose differences are supported on `S`, the summed weights of the differences on a positive
semidefinite `σ` are at most `4` times the diagonal mass of `S`: with `G = K - K'`,
`∑ Gᴴ G + ∑ (K + K')ᴴ (K + K') = 4`, so `∑ Gᴴ G = P (∑ Gᴴ G) P ≤ 4 P`. -/
theorem tsum_ofReal_trace_conj_sub_le {ι : Type} [Fintype ι] (K K' : ι → Matrix m n ℂ)
    (hK : ∑ r, (K r)ᴴ * K r = 1) (hK' : ∑ r, (K' r)ᴴ * K' r = 1) (S : Set n)
    (hS : ∀ r, K r - K' r = (K r - K' r) * setProjector S) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) :
    ∑' r, ENNReal.ofReal (MatrixMap.conj (K r - K' r) σ).trace.re ≤ 4 * diagonalMass S σ := by
  set P := setProjector S
  have hP : Pᴴ = P := conjTranspose_setProjector S
  have hPP : P * P = P := setProjector_mul_self S
  set H := ∑ r, (K r - K' r)ᴴ * (K r - K' r)
  have hPHP : P * H * P = H := by
    simp only [H, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : (K r - K' r)ᴴ = P * (K r - K' r)ᴴ := by
      conv_lhs => rw [hS r]
      rw [conjTranspose_mul, hP]
    calc P * ((K r - K' r)ᴴ * (K r - K' r)) * P
        = (P * (K r - K' r)ᴴ) * ((K r - K' r) * P) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hr, ← hS r]
  have hsum : (4 : ℂ) • (1 : Matrix n n ℂ) - H = ∑ r, (K r + K' r)ᴴ * (K r + K' r) := by
    have hr : ∀ r, (K r - K' r)ᴴ * (K r - K' r) + (K r + K' r)ᴴ * (K r + K' r) =
        (2 : ℂ) • ((K r)ᴴ * K r) + (2 : ℂ) • ((K' r)ᴴ * K' r) := fun r ↦ by
      simp only [conjTranspose_sub, conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.add_mul, Matrix.mul_add, two_smul]
      abel
    have htot : H + ∑ r, (K r + K' r)ᴴ * (K r + K' r) = (4 : ℂ) • (1 : Matrix n n ℂ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun r _ ↦ hr r, Finset.sum_add_distrib,
        ← Finset.smul_sum, ← Finset.smul_sum, hK, hK', ← add_smul]
      norm_num
    rw [← htot]
    abel
  have hpos : ((4 : ℂ) • P - H).PosSemidef := by
    have h := (posSemidef_sum Finset.univ fun r _ ↦
      posSemidef_conjTranspose_mul_self (K r + K' r)).conjTranspose_mul_mul_same P
    rw [← hsum, hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hPP, hPHP] at h
    exact h
  have hle : (H * σ).trace.re ≤ 4 * (P * σ).trace.re := by
    have h := hpos.trace_mul_re_nonneg hσ
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re] at h
    norm_num at h
    linarith
  have hnn : ∀ r ∈ Finset.univ, 0 ≤ (MatrixMap.conj (K r - K' r) σ).trace.re := fun r _ ↦
    (hσ.mul_mul_conjTranspose_same _).trace_re_nonneg
  have htr : ∑ r, (MatrixMap.conj (K r - K' r) σ).trace.re = (H * σ).trace.re := by
    simp only [MatrixMap.trace_conj_apply, H, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg hnn, htr, ← ofReal_trace_setProjector_mul S hσ,
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hle

end operator

/-! ## The two runtimes -/

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- A read of a cell depends on the hardwired cells only through that cell. -/
theorem cellRead_congr {Cell Value : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value]
    [DecidableEq Value] {hardwired hardwired' : Database Cell Value} {cell : Cell}
    (h : hardwired cell = hardwired' cell) (outcome : Option Value) :
    cellRead hardwired cell outcome = cellRead hardwired' cell outcome := by
  unfold cellRead
  rw [h]

variable (Rate Capacity) in
/-- No hardwired cell. -/
def emptyHardwiredCells : HardwiredCells Rate Capacity :=
  (Database.empty, Database.empty, Database.empty)

/-- The Kraus operator of a read of the cell `block` of `capacityKeyIn` in the table runtime:
the read of the view `hardwiredView W table`. -/
noncomputable def tableReadKrausCapacityKeyIn (table : HardwiredCells Rate Capacity) (block : Rate)
    (update : Memory → Option Capacity → Memory) (r : Option Capacity × Memory) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
    (fun b ↦ (b.1, update r.2 r.1))
    fun b ↦ cellRead (hardwiredView b.1 table).1 block r.1 ⊗ₖ
      (1 : Matrix (Database Rate Capacity × Database Capacity Rate) _ ℂ)

/-- The Kraus operator of a read of the cell `rateMid` of `capacityKeyOut` in the table
runtime. -/
noncomputable def tableReadKrausCapacityKeyOut (table : HardwiredCells Rate Capacity)
    (rateMid : Rate) (update : Memory → Option Capacity → Memory) (r : Option Capacity × Memory) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
    (fun b ↦ (b.1, update r.2 r.1))
    fun b ↦ (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      (cellRead (hardwiredView b.1 table).2.1 rateMid r.1 ⊗ₖ
        (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ))

/-- The Kraus operator of a read of the cell `capacity` of `rateKey` in the table runtime. -/
noncomputable def tableReadKrausRateKey (table : HardwiredCells Rate Capacity) (capacity : Capacity)
    (update : Memory → Option Rate → Memory) (r : Option Rate × Memory) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
    (fun b ↦ (b.1, update r.2 r.1))
    fun b ↦ (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
        cellRead (hardwiredView b.1 table).2.2 capacity r.1)

/-- The Kraus operators of the read ports of the table runtime, with their trivial public
register. -/
noncomputable def tableReadPortKraus (table : HardwiredCells Rate Capacity) :
    (port : ReadPort Rate Capacity Memory) → port.Result →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ
  | .readCapacityKeyIn block update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ tableReadKrausCapacityKeyIn table block update r
  | .readCapacityKeyOut rateMid update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ tableReadKrausCapacityKeyOut table rateMid update r
  | .readRateKey capacity update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ tableReadKrausRateKey table capacity update r

/-- The Kraus operators of a read of `capacityKeyIn` in the table runtime form a complete
family. -/
theorem sum_tableReadKrausCapacityKeyIn [Nonempty Capacity] (table : HardwiredCells Rate Capacity)
    (block : Rate) (update : Memory → Option Capacity → Memory) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ tableReadKrausCapacityKeyIn table block update r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ tableReadKrausCapacityKeyIn table block update r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [sum_kronecker_left, sum_conjTranspose_cellRead_mul_self, one_kronecker_one]

/-- The Kraus operators of a read of `capacityKeyOut` in the table runtime form a complete
family. -/
theorem sum_tableReadKrausCapacityKeyOut [Nonempty Capacity]
    (table : HardwiredCells Rate Capacity) (rateMid : Rate)
    (update : Memory → Option Capacity → Memory) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ tableReadKrausCapacityKeyOut table rateMid update r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ tableReadKrausCapacityKeyOut table rateMid update r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [sum_kronecker_right, sum_kronecker_left, sum_conjTranspose_cellRead_mul_self,
    one_kronecker_one, one_kronecker_one]

/-- The Kraus operators of a read of `rateKey` in the table runtime form a complete family. -/
theorem sum_tableReadKrausRateKey [Nonempty Rate] (table : HardwiredCells Rate Capacity)
    (capacity : Capacity) (update : Memory → Option Rate → Memory) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ tableReadKrausRateKey table capacity update r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ tableReadKrausRateKey table capacity update r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [sum_kronecker_right, sum_kronecker_right, sum_conjTranspose_cellRead_mul_self,
    one_kronecker_one, one_kronecker_one]

/-- The read ports of the table runtime as subinstruments. -/
noncomputable def tableReadPortStep [Nonempty Rate] [Nonempty Capacity]
    (table : HardwiredCells Rate Capacity) :
    (port : ReadPort Rate Capacity Memory) →
      SubInstrument (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) port.Result
  | .readCapacityKeyIn block update =>
    SubInstrument.ofKraus (tableReadPortKraus table (.readCapacityKeyIn block update))
      (sum_tableReadKrausCapacityKeyIn table block update)
  | .readCapacityKeyOut rateMid update =>
    SubInstrument.ofKraus (tableReadPortKraus table (.readCapacityKeyOut rateMid update))
      (sum_tableReadKrausCapacityKeyOut table rateMid update)
  | .readRateKey capacity update =>
    SubInstrument.ofKraus (tableReadPortKraus table (.readRateKey capacity update))
      (sum_tableReadKrausRateKey table capacity update)

/-- The branches of a read port of the table runtime are the Kraus maps of
`tableReadPortKraus`. -/
theorem tableReadPortStep_branch [Nonempty Rate] [Nonempty Capacity]
    (table : HardwiredCells Rate Capacity) (port : ReadPort Rate Capacity Memory)
    (r : port.Result) :
    (tableReadPortStep table port).branch r = MatrixMap.conj (tableReadPortKraus table port r) := by
  cases port <;> rfl

variable [AddCommGroup Rate] [AddCommGroup Capacity]

variable (Rate Capacity) in
/-- The initial state of both runtimes: empty databases, no hardwired cell, memory `memory₀`. -/
noncomputable def hybridStart (memory₀ : Memory) :
    SubState (QReg.of (HardwiredRegister Rate Capacity Memory)) :=
  SubState.basis ((Database.empty, Database.empty, Database.empty),
    emptyHardwiredCells Rate Capacity, memory₀)

variable (Rate Capacity) in
/-- The sponge ports of the table runtime: the oracle of the view `hardwiredView W table` on
hardwired cells, the compressed oracle on the others, on the register started at
`(∅, ∅, memory₀)`. -/
@[reducible]
noncomputable def tableSponge (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    EmulatedOracle SpongeKeyPort (spongeKeyRegister Rate Capacity) where
  S := QReg.of (HardwiredRegister Rate Capacity Memory)
  init := hybridStart Rate Capacity memory₀
  U
    | .capacityKeyIn => hardwiredPort fun s : HardwiredRegister Rate Capacity Memory ↦
        fun block ↦ ((hardwiredView s.2.1 table).1 block).getD (s.1.1.lookup block)
    | .capacityKeyOut => hardwiredPort fun s : HardwiredRegister Rate Capacity Memory ↦
        fun rateMid ↦ ((hardwiredView s.2.1 table).2.1 rateMid).getD (s.1.2.1.lookup rateMid)
    | .rateKey => hardwiredPort fun s : HardwiredRegister Rate Capacity Memory ↦
        fun capacity ↦ ((hardwiredView s.2.1 table).2.2 capacity).getD (s.1.2.2.lookup capacity)
  unitary
    | .capacityKeyIn => hardwiredPort_mem_unitaryGroup _
    | .capacityKeyOut => hardwiredPort_mem_unitaryGroup _
    | .rateKey => hardwiredPort_mem_unitaryGroup _

variable (Rate Capacity) in
/-- **The programmed runtime** (G4). The hardwired runtime with no hardwired cell at the start
(`programmedRuntime_eq_spongeHardwiredRuntime`), with its register and initial state written
out. -/
@[reducible]
noncomputable def programmedRuntime [Nonempty Rate] [Nonempty Capacity] (memory₀ : Memory) :
    QuantumRuntime (hardwiredSpec Rate Capacity Memory) where
  D := QReg.of (HardwiredRegister Rate Capacity Memory)
  init := hybridStart Rate Capacity memory₀
  step := (spongeHardwiredRuntime Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀).step

theorem programmedRuntime_eq_spongeHardwiredRuntime [Nonempty Rate] [Nonempty Capacity]
    (memory₀ : Memory) :
    programmedRuntime Rate Capacity memory₀ =
      spongeHardwiredRuntime Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀ :=
  rfl

variable (Rate Capacity) in
/-- **The table runtime** (G3). Every cell of `table` hardwired from the start: the sponge and
read ports use the view `hardwiredView W table`; the program ports are those of the programmed
runtime. -/
@[reducible]
noncomputable def tableRuntime [Nonempty Rate] [Nonempty Capacity]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    QuantumRuntime (hardwiredSpec Rate Capacity Memory) where
  D := QReg.of (HardwiredRegister Rate Capacity Memory)
  init := hybridStart Rate Capacity memory₀
  step := ((((tableSponge Rate Capacity table memory₀).toRuntime :
    QuantumRuntime (spongeKeySpec Rate Capacity)).extend
      (t := readPortSpec Rate Capacity Memory) (tableReadPortStep table)).extend
      (t := programPortSpec Rate Capacity) programPortStep).step

variable (Rate Capacity) in
/-- The Kraus operators of the programmed runtime. -/
noncomputable def programmedKraus (memory₀ : Memory) :
    ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      (hardwiredSpec Rate Capacity Memory).Result port →
        Matrix ((hardwiredSpec Rate Capacity Memory).Out port ×
            QReg.of (HardwiredRegister Rate Capacity Memory))
          ((hardwiredSpec Rate Capacity Memory).In port ×
            QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ
  | .inl (.inl port), _ =>
    (spongeHardwired Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀).U port
  | .inl (.inr port), r => readPortKraus port r
  | .inr port, r => programPortKraus port r

variable (Rate Capacity) in
/-- The Kraus operators of the table runtime. -/
noncomputable def tableKraus (table : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      (hardwiredSpec Rate Capacity Memory).Result port →
        Matrix ((hardwiredSpec Rate Capacity Memory).Out port ×
            QReg.of (HardwiredRegister Rate Capacity Memory))
          ((hardwiredSpec Rate Capacity Memory).In port ×
            QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ
  | .inl (.inl port), _ => (tableSponge Rate Capacity table memory₀).U port
  | .inl (.inr port), r => tableReadPortKraus table port r
  | .inr port, r => programPortKraus port r

variable (Rate Capacity) in
/-- The difference of the Kraus operators of the two runtimes. -/
noncomputable def krausDifference (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    Matrix ((hardwiredSpec Rate Capacity Memory).Out port ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ :=
  programmedKraus Rate Capacity memory₀ port r - tableKraus Rate Capacity table memory₀ port r

theorem programmedRuntime_branch [Nonempty Rate] [Nonempty Capacity] (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((programmedRuntime Rate Capacity memory₀).step port).branch r =
      MatrixMap.conj (programmedKraus Rate Capacity memory₀ port r) := by
  rcases port with (port | port) | port
  · exact spongeHardwiredRuntime_step_sponge (emptyHardwiredCells Rate Capacity) memory₀ port r
  · exact spongeHardwiredRuntime_step_read (emptyHardwiredCells Rate Capacity) memory₀ port r
  · exact spongeHardwiredRuntime_step_program (emptyHardwiredCells Rate Capacity) memory₀ port r

theorem tableRuntime_branch [Nonempty Rate] [Nonempty Capacity]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((tableRuntime Rate Capacity table memory₀).step port).branch r =
      MatrixMap.conj (tableKraus Rate Capacity table memory₀ port r) := by
  rcases port with (port | port) | port
  · exact (tableSponge Rate Capacity table memory₀).toRuntime_step_branch port r
  · exact tableReadPortStep_branch table port r
  · exact programPortStep_branch port r

/-! ## Hidden masses -/

variable (Rate Capacity) in
/-- Sets of cells of the three key tables: the cells the table runtime may hide. -/
structure HiddenCells where
  /-- The hidden cells of `capacityKeyIn`. -/
  capacityKeyIn : Set Rate
  /-- The hidden cells of `capacityKeyOut`. -/
  capacityKeyOut : Set Rate
  /-- The hidden cells of `rateKey`. -/
  rateKey : Set Capacity

/-- The cells of `table` lie in the hidden sets. -/
def HardwiredCells.CoveredBy (table : HardwiredCells Rate Capacity)
    (hidden : HiddenCells Rate Capacity) : Prop :=
  (∀ block, table.1 block ≠ none → block ∈ hidden.capacityKeyIn) ∧
    (∀ rateMid, table.2.1 rateMid ≠ none → rateMid ∈ hidden.capacityKeyOut) ∧
    (∀ capacity, table.2.2 capacity ≠ none → capacity ∈ hidden.rateKey)

/-- **The hidden mass** of the input of a call. For a sponge port, the mass of the query inputs
at a cell of the hidden set that is not hardwired; for a read port, the mass of the states in
which the read cell is in the hidden set and not hardwired; for a program port, `0` (the two
runtimes program alike). -/
noncomputable def hiddenMass (hidden : HiddenCells Rate Capacity) :
    ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
          QReg.of (HardwiredRegister Rate Capacity Memory))
        ((hardwiredSpec Rate Capacity Memory).In port ×
          QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ → ℝ≥0∞
  | .inl (.inl .capacityKeyIn) =>
    diagonalMass {p : (Rate × Capacity) × HardwiredRegister Rate Capacity Memory |
      p.1.1 ∈ hidden.capacityKeyIn ∧ p.2.2.1.1 p.1.1 = none}
  | .inl (.inl .capacityKeyOut) =>
    diagonalMass {p : (Rate × Capacity) × HardwiredRegister Rate Capacity Memory |
      p.1.1 ∈ hidden.capacityKeyOut ∧ p.2.2.1.2.1 p.1.1 = none}
  | .inl (.inl .rateKey) =>
    diagonalMass {p : (Capacity × Rate) × HardwiredRegister Rate Capacity Memory |
      p.1.1 ∈ hidden.rateKey ∧ p.2.2.1.2.2 p.1.1 = none}
  | .inl (.inr (.readCapacityKeyIn block _)) =>
    diagonalMass {p : Unit × HardwiredRegister Rate Capacity Memory |
      block ∈ hidden.capacityKeyIn ∧ p.2.2.1.1 block = none}
  | .inl (.inr (.readCapacityKeyOut rateMid _)) =>
    diagonalMass {p : Unit × HardwiredRegister Rate Capacity Memory |
      rateMid ∈ hidden.capacityKeyOut ∧ p.2.2.1.2.1 rateMid = none}
  | .inl (.inr (.readRateKey capacity _)) =>
    diagonalMass {p : Unit × HardwiredRegister Rate Capacity Memory |
      capacity ∈ hidden.rateKey ∧ p.2.2.1.2.2 capacity = none}
  | .inr _ => fun _ ↦ 0

/-! ## The Kraus weights of the differences -/

/-- The view over `table` agrees with the hardwired cells outside the hidden cells. -/
theorem or_eq_of_not_hidden {Cell Value : Type} {hardwired table : Cell → Option Value}
    {hidden : Set Cell} (htable : ∀ cell, table cell ≠ none → cell ∈ hidden) {cell : Cell}
    (hcell : ¬ (cell ∈ hidden ∧ hardwired cell = none)) :
    (hardwired cell).or (table cell) = hardwired cell := by
  rcases hw : hardwired cell with _ | v
  · have hnone : table cell = none := by
      by_contra hne
      exact hcell ⟨htable cell hne, hw⟩
    simp [hnone]
  · rfl

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- The difference of two ports of the hardwired runtime is supported on a set of query inputs
and classical data outside which the two reads agree. -/
theorem hardwiredPort_sub_eq {Cell Value : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value]
    [DecidableEq Value] [AddCommGroup Value]
    (read read' : HardwiredRegister Rate Capacity Memory → Cell → Value)
    (S : Set ((Cell × Value) × HardwiredRegister Rate Capacity Memory))
    (hS : ∀ q q' : (Cell × Value) × HardwiredRegister Rate Capacity Memory,
      q.1 = q'.1 → q.2.2 = q'.2.2 → (q ∈ S ↔ q' ∈ S))
    (hread : ∀ q ∉ S, read q.2 q.1.1 = read' q.2 q.1.1) :
    hardwiredPort read - hardwiredPort read' =
      (hardwiredPort read - hardwiredPort read') * setProjector S := by
  set C := (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
    compressHardwiredRegister Rate Capacity Memory
  have hT : tableOracle read - tableOracle read' =
      (tableOracle read - tableOracle read') * setProjector S := by
    refine sub_eq_sub_mul_setProjector _ _ S fun p q hq ↦ ?_
    obtain ⟨m', t⟩ := q
    simp only [tableOracle_apply, tableOracleEquiv_apply, oracleEquiv_apply, hread (m', t) hq]
    split_ifs <;> simp_all
  have hC : setProjector S * C = C * setProjector S := by
    ext p q
    rw [setProjector, diagonal_mul, mul_diagonal]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2.2 = q.2.2
      · have hpq := hS p q h1 h2
        by_cases hp : p ∈ S
        · simp [hp, hpq.1 hp]
        · simp [hp, mt hpq.2 hp]
      · have h0 : C p q = 0 := by
          simp only [C, compressHardwiredRegister, kroneckerMap_apply]
          rw [Matrix.one_apply_ne h2]
          simp
        simp [h0]
    · have h0 : C p q = 0 := by
        simp only [C, kroneckerMap_apply]
        rw [Matrix.one_apply_ne h1]
        simp
      simp [h0]
  calc hardwiredPort read - hardwiredPort read'
      = C * (tableOracle read - tableOracle read') * C := by
        simp only [hardwiredPort, C, Matrix.mul_sub, Matrix.sub_mul]
    _ = C * (tableOracle read - tableOracle read') * (setProjector S * C) := by
        conv_lhs => rw [hT]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hC]
        simp only [hardwiredPort, C, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- **A program call.** The two runtimes program alike, so the difference has weight `0`. -/
theorem krausWeight_program_eq_zero (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : ProgramPort Rate Capacity)
    (σ : Matrix ((hardwiredSpec Rate Capacity Memory).In (.inr port) ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In (.inr port) ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ) :
    QuantumRuntime.krausWeight (krausDifference Rate Capacity table memory₀) (.inr port) σ = 0 := by
  rw [QuantumRuntime.krausWeight]
  refine tsum_eq_zero_iff.2 fun r ↦ ?_
  rw [MatrixMap.conj_apply,
    show krausDifference Rate Capacity table memory₀ (.inr port) r = 0 from sub_self _]
  have h0 : ∀ {a b : Type} [Fintype a] [Fintype b] (τ : Matrix a a ℂ),
      ((0 : Matrix b a ℂ) * τ * (0 : Matrix b a ℂ)ᴴ).trace.re ≤ 0 := fun _ ↦ by simp
  exact ENNReal.ofReal_eq_zero.2 (h0 (b := (hardwiredSpec Rate Capacity Memory).Out (.inr port) ×
    QReg.of (HardwiredRegister Rate Capacity Memory)) σ)

/-- A unitary port is a complete Kraus family with one member. -/
theorem sum_unit_conjTranspose_hardwiredPort_mul_self {Cell Value : Type} [Fintype Cell]
    [DecidableEq Cell] [Fintype Value] [DecidableEq Value] [AddCommGroup Value]
    (read : HardwiredRegister Rate Capacity Memory → Cell → Value) :
    ∑ _ : Unit, (hardwiredPort read)ᴴ * hardwiredPort read = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (hardwiredPort_mem_unitaryGroup read)
  rw [star_eq_conjTranspose] at h
  simpa using h

/-- The Kraus weight of the difference of two sponge ports that agree off `S` is at most `4`
times the diagonal mass of `S`. -/
theorem tsum_ofReal_trace_conj_hardwiredPort_sub_le {Cell Value : Type} [Fintype Cell]
    [DecidableEq Cell] [Fintype Value] [DecidableEq Value] [AddCommGroup Value]
    (read read' : HardwiredRegister Rate Capacity Memory → Cell → Value)
    (S : Set ((Cell × Value) × HardwiredRegister Rate Capacity Memory))
    (hS : ∀ q q' : (Cell × Value) × HardwiredRegister Rate Capacity Memory,
      q.1 = q'.1 → q.2.2 = q'.2.2 → (q ∈ S ↔ q' ∈ S))
    (hread : ∀ q ∉ S, read q.2 q.1.1 = read' q.2 q.1.1)
    {σ : Matrix ((Cell × Value) × HardwiredRegister Rate Capacity Memory)
      ((Cell × Value) × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    ∑' _ : Unit, ENNReal.ofReal
        (MatrixMap.conj (hardwiredPort read - hardwiredPort read') σ).trace.re ≤
      4 * diagonalMass S σ :=
  tsum_ofReal_trace_conj_sub_le (fun _ ↦ hardwiredPort read) (fun _ ↦ hardwiredPort read')
    (sum_unit_conjTranspose_hardwiredPort_mul_self read)
    (sum_unit_conjTranspose_hardwiredPort_mul_self read') S
    (fun _ ↦ hardwiredPort_sub_eq read read' S hS hread) hσ

/-- **An adversary or read call.** The Kraus weight of the difference of the two runtimes at
any call is at most `4` times the hidden mass of its input. -/
theorem krausWeight_le_hiddenMass [Nonempty Rate] [Nonempty Capacity]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) {hidden : HiddenCells Rate Capacity}
    (htable : table.CoveredBy hidden) (port : (hardwiredSpec Rate Capacity Memory).Port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ} (hσ : σ.PosSemidef) :
    QuantumRuntime.krausWeight (krausDifference Rate Capacity table memory₀) port σ ≤
      4 * hiddenMass hidden port σ := by
  obtain ⟨hIn, hOut, hRate⟩ := htable
  rcases port with (port | port) | port
  · cases port with
    | capacityKeyIn =>
      exact tsum_ofReal_trace_conj_hardwiredPort_sub_le _ _ _
        (fun q q' h1 h2 ↦ by simp [h1, h2])
        (fun q hq ↦ by
          simp only [hardwiredView,
            or_eq_of_not_hidden (hardwired := q.2.2.1.1) (cell := q.1.1) hIn hq])
        hσ
    | capacityKeyOut =>
      exact tsum_ofReal_trace_conj_hardwiredPort_sub_le _ _ _
        (fun q q' h1 h2 ↦ by simp [h1, h2])
        (fun q hq ↦ by
          simp only [hardwiredView,
            or_eq_of_not_hidden (hardwired := q.2.2.1.2.1) (cell := q.1.1) hOut hq])
        hσ
    | rateKey =>
      exact tsum_ofReal_trace_conj_hardwiredPort_sub_le _ _ _
        (fun q q' h1 h2 ↦ by simp [h1, h2])
        (fun q hq ↦ by
          simp only [hardwiredView,
            or_eq_of_not_hidden (hardwired := q.2.2.1.2.2) (cell := q.1.1) hRate hq])
        hσ
  · cases port with
    | readCapacityKeyIn block update =>
      refine tsum_ofReal_trace_conj_sub_le (readPortKraus (.readCapacityKeyIn block update))
        (tableReadPortKraus table (.readCapacityKeyIn block update))
        (sum_readKrausCapacityKeyIn block update)
        (sum_tableReadKrausCapacityKeyIn table block update)
        {p : Unit × HardwiredRegister Rate Capacity Memory |
          block ∈ hidden.capacityKeyIn ∧ p.2.2.1.1 block = none}
        (fun r ↦ sub_eq_sub_mul_setProjector _ _ _ fun p q hq ↦ ?_) hσ
      simp only [readPortKraus, tableReadPortKraus, readKrausCapacityKeyIn,
        tableReadKrausCapacityKeyIn, kroneckerMap_apply, classicalKraus_apply]
      rw [cellRead_congr (hardwired := q.2.2.1.1) (hardwired' := (hardwiredView q.2.2.1 table).1)
        (by simp only [hardwiredView,
          or_eq_of_not_hidden (hardwired := q.2.2.1.1) (cell := block) hIn hq])]
    | readCapacityKeyOut rateMid update =>
      refine tsum_ofReal_trace_conj_sub_le (readPortKraus (.readCapacityKeyOut rateMid update))
        (tableReadPortKraus table (.readCapacityKeyOut rateMid update))
        (sum_readKrausCapacityKeyOut rateMid update)
        (sum_tableReadKrausCapacityKeyOut table rateMid update)
        {p : Unit × HardwiredRegister Rate Capacity Memory |
          rateMid ∈ hidden.capacityKeyOut ∧ p.2.2.1.2.1 rateMid = none}
        (fun r ↦ sub_eq_sub_mul_setProjector _ _ _ fun p q hq ↦ ?_) hσ
      simp only [readPortKraus, tableReadPortKraus, readKrausCapacityKeyOut,
        tableReadKrausCapacityKeyOut, kroneckerMap_apply, classicalKraus_apply]
      rw [cellRead_congr (hardwired := q.2.2.1.2.1)
        (hardwired' := (hardwiredView q.2.2.1 table).2.1)
        (by simp only [hardwiredView,
          or_eq_of_not_hidden (hardwired := q.2.2.1.2.1) (cell := rateMid) hOut hq])]
    | readRateKey capacity update =>
      refine tsum_ofReal_trace_conj_sub_le (readPortKraus (.readRateKey capacity update))
        (tableReadPortKraus table (.readRateKey capacity update))
        (sum_readKrausRateKey capacity update) (sum_tableReadKrausRateKey table capacity update)
        {p : Unit × HardwiredRegister Rate Capacity Memory |
          capacity ∈ hidden.rateKey ∧ p.2.2.1.2.2 capacity = none}
        (fun r ↦ sub_eq_sub_mul_setProjector _ _ _ fun p q hq ↦ ?_) hσ
      simp only [readPortKraus, tableReadPortKraus, readKrausRateKey, tableReadKrausRateKey,
        kroneckerMap_apply, classicalKraus_apply]
      rw [cellRead_congr (hardwired := q.2.2.1.2.2)
        (hardwired' := (hardwiredView q.2.2.1 table).2.2)
        (by simp only [hardwiredView,
          or_eq_of_not_hidden (hardwired := q.2.2.1.2.2) (cell := capacity) hRate hq])]
  · rw [krausWeight_program_eq_zero]
    exact zero_le

/-! ## The hybrid -/

section hybrid

variable [Nonempty Rate] [Nonempty Capacity] {L : LocalSig.{u, v}} (I : L.Interp)
  {W : QReg → Type w} {A : QReg} {γ : Type*} [MeasurableSpace γ]

/-- **The square-root hybrid**, with the Kraus weights of the differences on the inputs of the
calls of the run against the programmed runtime. -/
theorem rpow_inv_two_evalDistMap_tableRuntime_le_krausWeight
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) {s : Set γ} (hs : MeasurableSet s) :
    (tableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) ≤
      (programmedRuntime Rate Capacity memory₀).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) +
        ∑' j, (programmedRuntime Rate Capacity memory₀).queryWeight I
          (QuantumRuntime.krausWeight (krausDifference Rate Capacity table memory₀)) x
          (ρ.matrix ⊗ₖ (programmedRuntime Rate Capacity memory₀).init.matrix) j ^ (2⁻¹ : ℝ) :=
  QuantumRuntime.rpow_inv_two_outcomeLawWith_le' I (hybridStart Rate Capacity memory₀)
    (programmedRuntime_branch memory₀) (tableRuntime_branch table memory₀) x ρ f hs

/-- **The table runtime against the programmed runtime.** If the hidden mass of the `j`-th call
of the run against the programmed runtime is at most `μ j`, then
`√P_table ≤ √P_programmed + ∑ⱼ √(4 μ j)`. -/
theorem rpow_inv_two_evalDistMap_tableRuntime_le (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {hidden : HiddenCells Rate Capacity} (htable : table.CoveredBy hidden)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) {s : Set γ} (hs : MeasurableSet s) {μ : ℕ → ℝ≥0∞}
    (hhidden : ∀ j, (programmedRuntime Rate Capacity memory₀).queryWeight I (hiddenMass hidden) x
      (ρ.matrix ⊗ₖ (programmedRuntime Rate Capacity memory₀).init.matrix) j ≤ μ j) :
    (tableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) ≤
      (programmedRuntime Rate Capacity memory₀).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) +
        ∑' j, (4 * μ j) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_evalDistMap_tableRuntime_le_krausWeight I table memory₀ x ρ f hs).trans
    (add_le_add le_rfl ?_)
  refine tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc (programmedRuntime Rate Capacity memory₀).queryWeight I
        (QuantumRuntime.krausWeight (krausDifference Rate Capacity table memory₀)) x
        (ρ.matrix ⊗ₖ (programmedRuntime Rate Capacity memory₀).init.matrix) j
      ≤ (programmedRuntime Rate Capacity memory₀).queryWeight I
          (fun port σ ↦ 4 * hiddenMass hidden port σ) x
          (ρ.matrix ⊗ₖ (programmedRuntime Rate Capacity memory₀).init.matrix) j :=
        (programmedRuntime Rate Capacity memory₀).queryWeight_mono I
          (fun port _ hσ ↦ krausWeight_le_hiddenMass table memory₀ htable port hσ) x
          (ρ.prod (programmedRuntime Rate Capacity memory₀).init).posSemidef j
    _ = 4 * (programmedRuntime Rate Capacity memory₀).queryWeight I (hiddenMass hidden) x
          (ρ.matrix ⊗ₖ (programmedRuntime Rate Capacity memory₀).init.matrix) j :=
        (programmedRuntime Rate Capacity memory₀).queryWeight_const_mul I 4 x _ j
    _ ≤ 4 * μ j := by gcongr; exact hhidden j

end hybrid

end leanSphincs.Quantum

end
