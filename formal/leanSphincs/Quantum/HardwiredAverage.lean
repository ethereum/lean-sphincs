module

public import leanSphincs.Quantum.HardwiredEvent

@[expose] public section

/-!
# The hardwired runtime is the average over consistent keys

Slice T3 of `quantum-security/qrpm-design.md` (§3.3, G3): what the hardwired runtime computes.
For hardwired cells `hardwired` and a key triple `triple = (capacityKeyIn, capacityKeyOut,
rateKey)`, `overwriteKeys hardwired triple` replaces the values of `triple` on the hardwired
cells by those of `hardwired`. A program over `spongeKeySpec`, run against the hardwired runtime
started at `(∅, hardwired, memory)`, has the law of the experiment with the keys
`overwriteKeys hardwired triple` for uniform `triple`
(`evalDistMap_spongeHardwiredReadRuntime_eq_average`), that is, with uniform keys consistent
with `hardwired` (`evalDistMap_spongeHardwiredReadRuntime_eq_average_consistent`). For
`hardwired` empty this is `evalDistMap_spongeCompressedRuntime`.

The proof: the sponge ports act block by block on the classical data `(hardwired, memory)`,
which they never change, so the run stays in the block of the start (`hardwiredBlock`); on that
block every port is the table oracle of `(hardwired cell).getD (database.lookup cell)`
conjugated by the compression of every cell, and the tabulation of the keys intertwines it with
the purified oracle of `overwriteKeys hardwired triple`, whose rows are the runs against
`overwriteKeys hardwired triple`, as in `evalDistMap_spongeCompressedRuntime`.

Status: a toolkit result. No security statement about leanSphincs is proved in this file.
-/

open MeasureTheory Matrix
open scoped Kronecker ENNReal NNReal

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-! ## Overwriting keys with hardwired values -/

/-- The keys `triple` with their values on the hardwired cells of `hardwired` replaced by
`hardwired`'s. -/
def overwriteKeys (hardwired : HardwiredCells Rate Capacity) (triple : KeyTriple Rate Capacity) :
    KeyTriple Rate Capacity :=
  (fun block ↦ (hardwired.1 block).getD (triple.1 block),
    fun rateMid ↦ (hardwired.2.1 rateMid).getD (triple.2.1 rateMid),
    fun capacity ↦ (hardwired.2.2 capacity).getD (triple.2.2 capacity))

/-- The keys `triple` agree with the hardwired cells of `hardwired`. -/
def ConsistentWith (hardwired : HardwiredCells Rate Capacity) (triple : KeyTriple Rate Capacity) :
    Prop :=
  overwriteKeys hardwired triple = triple

instance (hardwired : HardwiredCells Rate Capacity) : DecidablePred (ConsistentWith hardwired) :=
  fun triple ↦ inferInstanceAs (Decidable (overwriteKeys hardwired triple = triple))

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem overwriteKeys_overwriteKeys (hardwired : HardwiredCells Rate Capacity)
    (triple : KeyTriple Rate Capacity) :
    overwriteKeys hardwired (overwriteKeys hardwired triple) = overwriteKeys hardwired triple := by
  simp only [overwriteKeys, Prod.mk.injEq]
  refine ⟨funext fun block ↦ ?_, funext fun rateMid ↦ ?_, funext fun capacity ↦ ?_⟩
  · cases hardwired.1 block <;> rfl
  · cases hardwired.2.1 rateMid <;> rfl
  · cases hardwired.2.2 capacity <;> rfl

/-! ## Unitarity of conjugated table oracles -/

/-- A table oracle conjugated by a Hermitian involution is unitary. -/
theorem conj_tableOracle_mem_unitaryGroup {Cell Value Register : Type} [Fintype Cell]
    [DecidableEq Cell] [Fintype Value] [DecidableEq Value] [AddCommGroup Value]
    [Fintype Register] [DecidableEq Register] (C : Matrix Register Register ℂ)
    (hCh : Cᴴ = C) (hCC : C * C = 1) (read : Register → Cell → Value) :
    ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) * tableOracle read *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) ∈
      unitaryGroup ((Cell × Value) × Register) ℂ := by
  have hCh' : ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C)ᴴ =
      (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C := by
    rw [conjTranspose_kronecker, conjTranspose_one, hCh]
  have hCC' : ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) *
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hCC, one_kronecker_one]
  have hC : ∀ N : Matrix ((Cell × Value) × Register) ((Cell × Value) × Register) ℂ,
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) *
        (((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) * N) = N :=
    fun N ↦ by rw [← Matrix.mul_assoc, hCC', Matrix.one_mul]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  simp only [conjTranspose_mul, hCh', Matrix.mul_assoc, hC]
  rw [← Matrix.mul_assoc (tableOracle read)ᴴ, conjTranspose_tableOracle_mul_self, Matrix.one_mul,
    hCC']

variable [AddCommGroup Rate] [AddCommGroup Capacity]

/-! ## The block of one classical datum -/

variable (Rate Capacity) in
/-- The hardwired oracle on one block: the database register only, with fixed hardwired cells
`hardwired`, started empty. -/
@[reducible]
noncomputable def hardwiredBlock (hardwired : HardwiredCells Rate Capacity) :
    EmulatedOracle SpongeKeyPort (spongeKeyRegister Rate Capacity) where
  S := QReg.of (SpongeDatabaseRegister Rate Capacity)
  init := SubState.basis (Database.empty, Database.empty, Database.empty)
  U
    | .capacityKeyIn =>
      ((1 : Matrix (Rate × Capacity) (Rate × Capacity) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) *
        tableOracle (fun D : SpongeDatabaseRegister Rate Capacity ↦
          fun block ↦ (hardwired.1 block).getD (D.1.lookup block)) *
        ((1 : Matrix (Rate × Capacity) (Rate × Capacity) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity)
    | .capacityKeyOut =>
      ((1 : Matrix (Rate × Capacity) (Rate × Capacity) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) *
        tableOracle (fun D : SpongeDatabaseRegister Rate Capacity ↦
          fun rateMid ↦ (hardwired.2.1 rateMid).getD (D.2.1.lookup rateMid)) *
        ((1 : Matrix (Rate × Capacity) (Rate × Capacity) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity)
    | .rateKey =>
      ((1 : Matrix (Capacity × Rate) (Capacity × Rate) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) *
        tableOracle (fun D : SpongeDatabaseRegister Rate Capacity ↦
          fun capacity ↦ (hardwired.2.2 capacity).getD (D.2.2.lookup capacity)) *
        ((1 : Matrix (Capacity × Rate) (Capacity × Rate) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity)
  unitary
    | .capacityKeyIn => conj_tableOracle_mem_unitaryGroup _ conjTranspose_compressSpongeDatabases
        compressSpongeDatabases_mul_self _
    | .capacityKeyOut => conj_tableOracle_mem_unitaryGroup _ conjTranspose_compressSpongeDatabases
        compressSpongeDatabases_mul_self _
    | .rateKey => conj_tableOracle_mem_unitaryGroup _ conjTranspose_compressSpongeDatabases
        compressSpongeDatabases_mul_self _

/-- The sponge ports of the hardwired oracle are block diagonal, with the ports of
`hardwiredBlock` on the blocks. -/
theorem spongeHardwired_U_eq_liftBlocks (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort) :
    (spongeHardwired Rate Capacity hardwired₀ memory₀).U port =
      liftBlocks (hardwiredSplit Rate Capacity Memory (spongeKeyRegister Rate Capacity port))
        fun b ↦ (hardwiredBlock Rate Capacity b.1).U port := by
  cases port <;> exact hardwiredPort_eq_liftBlocks _

/-- Reading the classical data at `b`: the row `⟨b|` on the classical factor. -/
def classicalRow (b : HardwiredCells Rate Capacity × Memory) :
    Matrix (SpongeDatabaseRegister Rate Capacity) (HardwiredRegister Rate Capacity Memory) ℂ :=
  Matrix.of fun D' s ↦ if s.1 = D' ∧ s.2 = b then 1 else 0

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- The rows of the classical data resolve the identity. -/
theorem sum_conjTranspose_classicalRow_mul_self :
    ∑ b : HardwiredCells Rate Capacity × Memory,
      (classicalRow (Rate := Rate) (Capacity := Capacity) b)ᴴ * classicalRow b = 1 := by
  ext ⟨D, b⟩ ⟨D', b'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, classicalRow, of_apply]
  by_cases h : D = D' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [Ne.symm hc]) (by simp)]
    simp
  · rw [Matrix.one_apply_ne (by simpa [Prod.ext_iff] using h)]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun D₁ _ ↦ ?_
    by_cases h₁ : D = D₁ ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h₁
      have : ¬ (D' = D ∧ b' = b) := fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩
      simp [this]
    · simp [h₁]

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- Reading the classical data at `b` intertwines a block diagonal operator with its block. -/
theorem one_kronecker_classicalRow_mul_liftBlocks {Query : Type} [Fintype Query]
    [DecidableEq Query]
    (U : HardwiredCells Rate Capacity × Memory →
      Matrix (Query × SpongeDatabaseRegister Rate Capacity)
        (Query × SpongeDatabaseRegister Rate Capacity) ℂ)
    (b : HardwiredCells Rate Capacity × Memory) :
    ((1 : Matrix Query Query ℂ) ⊗ₖ classicalRow b) *
        liftBlocks (hardwiredSplit Rate Capacity Memory Query) U =
      U b * ((1 : Matrix Query Query ℂ) ⊗ₖ classicalRow b) := by
  ext ⟨p', D'⟩ ⟨p, D, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (p', (D', b)) ?_ (by simp),
    Finset.sum_eq_single (p, D) ?_ (by simp)]
  · by_cases hc : c = b
    · subst hc
      simp [kroneckerMap_apply, classicalRow, liftBlocks, hardwiredSplit, blockDiagonal_apply]
    · simp [kroneckerMap_apply, classicalRow, liftBlocks, hardwiredSplit, blockDiagonal_apply, hc,
        Ne.symm hc]
  · rintro ⟨p₁, D₁⟩ - hne
    rw [kroneckerMap_apply]
    by_cases hp : p₁ = p
    · subst hp
      have : ¬ (D = D₁ ∧ c = b) := fun h ↦ hne (by rw [h.1])
      simp [classicalRow, this]
    · simp [Matrix.one_apply_ne hp]
  · rintro ⟨p₁, s₁⟩ - hne
    rw [kroneckerMap_apply]
    by_cases hp : p' = p₁
    · subst hp
      have : ¬ (s₁.1 = D' ∧ s₁.2 = b) := fun h ↦ hne (Prod.ext rfl (Prod.ext h.1 h.2))
      simp [classicalRow, this]
    · simp [Matrix.one_apply_ne hp]

/-! ## The main theorem -/

variable (Rate Capacity) in
/-- The purified oracle of the keys `overwriteKeys hardwired triple`. -/
@[reducible]
noncomputable def spongePurifiedOverwritten (hardwired : HardwiredCells Rate Capacity) :
    EmulatedOracle SpongeKeyPort (spongeKeyRegister Rate Capacity) where
  S := QReg.of (KeyTriple Rate Capacity)
  init := (spongePurified Rate Capacity).init
  U
    | .capacityKeyIn => tableOracle fun triple : KeyTriple Rate Capacity ↦
        (overwriteKeys hardwired triple).1
    | .capacityKeyOut => tableOracle fun triple : KeyTriple Rate Capacity ↦
        (overwriteKeys hardwired triple).2.1
    | .rateKey => tableOracle fun triple : KeyTriple Rate Capacity ↦
        (overwriteKeys hardwired triple).2.2
  unitary
    | .capacityKeyIn => mem_unitaryGroup_iff'.mpr (conjTranspose_tableOracle_mul_self _)
    | .capacityKeyOut => mem_unitaryGroup_iff'.mpr (conjTranspose_tableOracle_mul_self _)
    | .rateKey => mem_unitaryGroup_iff'.mpr (conjTranspose_tableOracle_mul_self _)

/-- Tabulating and compressing intertwines the block oracle with the purified oracle of the
overwritten keys. -/
theorem hardwiredBlock_U_mul_one_kronecker (hardwired : HardwiredCells Rate Capacity)
    (port : SpongeKeyPort) :
    (hardwiredBlock Rate Capacity hardwired).U port * (1 ⊗ₖ tabulateKeys Rate Capacity) =
      (1 ⊗ₖ tabulateKeys Rate Capacity) *
        (spongePurifiedOverwritten Rate Capacity hardwired).U port := by
  cases port
  · exact conj_tableOracle_mul_one_kronecker _ _ _ compressSpongeDatabases_mul_self _
      fun triple ↦ funext fun block ↦ by simp [ofKeyTriple, overwriteKeys]
  · exact conj_tableOracle_mul_one_kronecker _ _ _ compressSpongeDatabases_mul_self _
      fun triple ↦ funext fun rateMid ↦ by simp [ofKeyTriple, overwriteKeys]
  · exact conj_tableOracle_mul_one_kronecker _ _ _ compressSpongeDatabases_mul_self _
      fun triple ↦ funext fun capacity ↦ by simp [ofKeyTriple, overwriteKeys]

/-- The rows of the triples intertwine the purified oracle of the overwritten keys with the key
oracles of the overwritten keys. -/
theorem spongeKeysRuntime_overwriteKeys_step_intertwine (hardwired : HardwiredCells Rate Capacity)
    (triple : KeyTriple Rate Capacity) (port : SpongeKeyPort) (r : Unit) :
    ((spongeKeysRuntime (SpongeKeys.equivProd.symm (overwriteKeys hardwired triple))).step
          port).branch r ∘ₗ
        (MatrixMap.conj (rowAt triple)).amplifyLeft ((spongeKeySpec Rate Capacity).In port) =
      (MatrixMap.conj (rowAt triple)).amplifyLeft ((spongeKeySpec Rate Capacity).Out port) ∘ₗ
        ((spongePurifiedOverwritten Rate Capacity hardwired).toRuntime.step port).branch r := by
  cases port
  · change (MatrixMap.conj (oracleUnitary (overwriteKeys hardwired triple).1)).amplify Unit ∘ₗ
        (MatrixMap.conj (rowAt triple)).amplifyLeft (Rate × Capacity) =
      (MatrixMap.conj (rowAt triple)).amplifyLeft (Rate × Capacity) ∘ₗ
        MatrixMap.conj (tableOracle fun triple : KeyTriple Rate Capacity ↦
          (overwriteKeys hardwired triple).1)
    rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_rowAt
        (fun triple : KeyTriple Rate Capacity ↦ (overwriteKeys hardwired triple).1)]
  · change (MatrixMap.conj (oracleUnitary (overwriteKeys hardwired triple).2.1)).amplify Unit ∘ₗ
        (MatrixMap.conj (rowAt triple)).amplifyLeft (Rate × Capacity) =
      (MatrixMap.conj (rowAt triple)).amplifyLeft (Rate × Capacity) ∘ₗ
        MatrixMap.conj (tableOracle fun triple : KeyTriple Rate Capacity ↦
          (overwriteKeys hardwired triple).2.1)
    rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_rowAt
        (fun triple : KeyTriple Rate Capacity ↦ (overwriteKeys hardwired triple).2.1)]
  · change (MatrixMap.conj (oracleUnitary (overwriteKeys hardwired triple).2.2)).amplify Unit ∘ₗ
        (MatrixMap.conj (rowAt triple)).amplifyLeft (Capacity × Rate) =
      (MatrixMap.conj (rowAt triple)).amplifyLeft (Capacity × Rate) ∘ₗ
        MatrixMap.conj (tableOracle fun triple : KeyTriple Rate Capacity ↦
          (overwriteKeys hardwired triple).2.2)
    rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_rowAt
        (fun triple : KeyTriple Rate Capacity ↦ (overwriteKeys hardwired triple).2.2)]

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- The block oracle is the experiment with the overwritten keys. -/
theorem evalDistMap_hardwiredBlock {γ : Type*} [MeasurableSpace γ]
    (hardwired : HardwiredCells Rate Capacity) (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (hardwiredBlock Rate Capacity hardwired).toRuntime.evalDistMap I x ρ f =
      ∑ triple : KeyTriple Rate Capacity, (Fintype.card (KeyTriple Rate Capacity) : ℝ≥0∞)⁻¹ •
        (spongeKeysRuntime
          (SpongeKeys.equivProd.symm (overwriteKeys hardwired triple))).evalDistMap I x ρ f := by
  refine (EmulatedOracle.outcomeLawWith_eq_of_intertwine
    (spongePurifiedOverwritten Rate Capacity hardwired) (hardwiredBlock Rate Capacity hardwired)
    (tabulateKeys Rate Capacity) conjTranspose_tabulateKeys_mul_self
    (hardwiredBlock_U_mul_one_kronecker hardwired) conj_tabulateKeys_init I x ρ f).trans ?_
  refine (evalDistMap_eq_sum_of_rows (spongePurifiedOverwritten Rate Capacity hardwired).toRuntime
    (fun triple ↦ spongeKeysRuntime
      (SpongeKeys.equivProd.symm (overwriteKeys hardwired triple)))
    (fun triple ↦ rowAt triple) (fun _ ↦ (Fintype.card (KeyTriple Rate Capacity) : ℝ≥0)⁻¹)
    (by exact sum_conjTranspose_rowAt_mul_self)
    (fun triple port r ↦ by
      exact spongeKeysRuntime_overwriteKeys_step_intertwine hardwired triple port r)
    (fun triple ↦ by exact conj_rowAt_uniform triple) I x ρ f).trans ?_
  refine Finset.sum_congr rfl fun triple _ ↦ ?_
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]

variable [Nonempty Rate] [Nonempty Capacity]

/-- A program over the sponge ports, run against runtime 1, is run against its sponge
oracles. -/
theorem evalDistMap_spongeHardwiredReadRuntime_liftOrdinary {γ : Type*} [MeasurableSpace γ]
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (spongeHardwiredReadRuntime Rate Capacity hardwired₀ memory₀).evalDistMap I x.liftOrdinary
        ρ f =
      (spongeHardwired Rate Capacity hardwired₀ memory₀).toRuntime.evalDistMap I x ρ f := by
  simp only [QuantumRuntime.evalDistMap, QuantumRuntime.matrix_jointPost,
    spongeHardwiredReadRuntime, QuantumRuntime.run_liftOrdinary]
  rfl

/-- A program over the sponge and read ports, run against the hardwired runtime, is run against
runtime 1. -/
theorem evalDistMap_spongeHardwiredRuntime_liftOrdinary {γ : Type*} [MeasurableSpace γ]
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) (I : L.Interp)
    (x : QuantumComp L (hardwiredReadSpec Rate Capacity Memory) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).evalDistMap I x.liftOrdinary ρ f =
      (spongeHardwiredReadRuntime Rate Capacity hardwired₀ memory₀).evalDistMap I x ρ f := by
  have h := QuantumRuntime.run_liftOrdinary
    (spongeHardwiredReadRuntime Rate Capacity hardwired₀ memory₀) I
    (t := programPortSpec Rate Capacity) programPortStep x
  simp only [QuantumRuntime.evalDistMap, QuantumRuntime.matrix_jointPost, spongeHardwiredRuntime]
  rw [h]
  rfl

/-- **The hardwired runtime is the average over overwritten keys.** A program over the sponge
ports, run against runtime 1 started at `(∅, hardwired₀, memory₀)`, has the law of the
experiment with the keys `overwriteKeys hardwired₀ triple` for uniform `triple`. -/
theorem evalDistMap_spongeHardwiredReadRuntime_eq_average {γ : Type*} [MeasurableSpace γ]
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (spongeHardwiredReadRuntime Rate Capacity hardwired₀ memory₀).evalDistMap I x.liftOrdinary
        ρ f =
      ∑ triple : KeyTriple Rate Capacity, (Fintype.card (KeyTriple Rate Capacity) : ℝ≥0∞)⁻¹ •
        (spongeKeysRuntime
          (SpongeKeys.equivProd.symm (overwriteKeys hardwired₀ triple))).evalDistMap I x ρ f := by
  rw [evalDistMap_spongeHardwiredReadRuntime_liftOrdinary,
    ← evalDistMap_hardwiredBlock hardwired₀ I x ρ f]
  refine (evalDistMap_eq_sum_of_rows (spongeHardwired Rate Capacity hardwired₀ memory₀).toRuntime
    (fun b : HardwiredCells Rate Capacity × Memory ↦ (hardwiredBlock Rate Capacity b.1).toRuntime)
    (fun b ↦ classicalRow b) (fun b ↦ if b = (hardwired₀, memory₀) then 1 else 0)
    (by exact sum_conjTranspose_classicalRow_mul_self) (fun b port r ↦ ?_) (fun b ↦ ?_)
    I x ρ f).trans ?_
  · change MatrixMap.conj ((hardwiredBlock Rate Capacity b.1).U port) ∘ₗ
        (MatrixMap.conj (classicalRow b)).amplifyLeft (spongeKeyRegister Rate Capacity port) =
      (MatrixMap.conj (classicalRow b)).amplifyLeft (spongeKeyRegister Rate Capacity port) ∘ₗ
        MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port)
    rw [MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, ← MatrixMap.conj_mul,
      spongeHardwired_U_eq_liftBlocks, one_kronecker_classicalRow_mul_liftBlocks]
  · change MatrixMap.conj (classicalRow b)
        (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix =
      (((if b = (hardwired₀, memory₀) then 1 else 0 : ℝ≥0) : ℝ) : ℂ) •
        (SubState.basis ((Database.empty, Database.empty, Database.empty) :
          SpongeDatabaseRegister Rate Capacity)).matrix
    rw [SubState.matrix_basis, SubState.matrix_basis]
    ext D D'
    simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, classicalRow,
      of_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (hardwiredStart hardwired₀ memory₀)
      (fun s _ hs ↦ by simp [hardwiredStart, Ne.symm hs]) (by simp)]
    rw [Finset.sum_eq_single (hardwiredStart hardwired₀ memory₀)
      (fun s _ hs ↦ by simp [hardwiredStart, Ne.symm hs]) (by simp)]
    by_cases hb : (hardwired₀, memory₀) = b
    · subst hb
      by_cases h₁ : (Database.empty, Database.empty, Database.empty) = D <;>
        by_cases h₂ : (Database.empty, Database.empty, Database.empty) = D' <;>
        simp [hardwiredStart, h₁, h₂]
    · simp [hardwiredStart, hb, Ne.symm hb]
  · rw [Finset.sum_eq_single (hardwired₀, memory₀) (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp

/-! ## Averaging over consistent keys -/

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] [Nonempty Rate]
  [Nonempty Capacity] in
/-- Translating the keys `triple` by a difference of consistent keys moves the fibers of
`overwriteKeys hardwired`. -/
theorem overwriteKeys_translate (hardwired : HardwiredCells Rate Capacity)
    (triple triple'' : KeyTriple Rate Capacity) (h'' : ConsistentWith hardwired triple'') :
    overwriteKeys hardwired (triple - overwriteKeys hardwired triple + triple'') = triple'' := by
  refine Eq.trans ?_ h''
  simp only [overwriteKeys, Prod.mk.injEq]
  refine ⟨funext fun block ↦ ?_, funext fun rateMid ↦ ?_, funext fun capacity ↦ ?_⟩
  · cases hblock : hardwired.1 block <;> simp [hblock]
  · cases hrateMid : hardwired.2.1 rateMid <;> simp [hrateMid]
  · cases hcapacity : hardwired.2.2 capacity <;> simp [hcapacity]

omit [Nonempty Rate] [Nonempty Capacity] in
/-- All fibers of `overwriteKeys hardwired` over consistent keys have the same size. -/
theorem card_fiber_overwriteKeys (hardwired : HardwiredCells Rate Capacity)
    {triple' triple'' : KeyTriple Rate Capacity} (h' : ConsistentWith hardwired triple')
    (h'' : ConsistentWith hardwired triple'') :
    (Finset.univ.filter fun triple ↦ overwriteKeys hardwired triple = triple').card =
      (Finset.univ.filter fun triple ↦ overwriteKeys hardwired triple = triple'').card := by
  refine Finset.card_nbij' (fun triple ↦ triple - triple' + triple'')
    (fun triple ↦ triple - triple'' + triple') (fun triple htriple ↦ ?_)
    (fun triple htriple ↦ ?_)
    (fun triple _ ↦ by simp only [add_sub_cancel_right, sub_add_cancel])
    (fun triple _ ↦ by simp only [add_sub_cancel_right, sub_add_cancel])
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at htriple ⊢
    have h := overwriteKeys_translate hardwired triple triple'' h''
    rwa [htriple] at h
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at htriple ⊢
    have h := overwriteKeys_translate hardwired triple triple' h'
    rwa [htriple] at h

omit [Nonempty Rate] [Nonempty Capacity] in
/-- **Averaging over overwritten keys is averaging over consistent keys.** -/
theorem sum_overwriteKeys_eq_sum_consistent (hardwired : HardwiredCells Rate Capacity)
    {β : Type*} [AddCommMonoid β] [Module ℝ≥0∞ β] (F : KeyTriple Rate Capacity → β) :
    ∑ triple, (Fintype.card (KeyTriple Rate Capacity) : ℝ≥0∞)⁻¹ •
        F (overwriteKeys hardwired triple) =
      ∑ triple ∈ Finset.univ.filter (ConsistentWith hardwired),
        ((Finset.univ.filter (ConsistentWith hardwired)).card : ℝ≥0∞)⁻¹ • F triple := by
  set C := Finset.univ.filter (ConsistentWith hardwired)
  set triple₀ := overwriteKeys hardwired 0
  have h₀ : ConsistentWith hardwired triple₀ := overwriteKeys_overwriteKeys hardwired 0
  set k := (Finset.univ.filter fun triple ↦ overwriteKeys hardwired triple = triple₀).card
  have hmaps : ∀ triple ∈ (Finset.univ : Finset (KeyTriple Rate Capacity)),
      overwriteKeys hardwired triple ∈ C := fun triple _ ↦ by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact overwriteKeys_overwriteKeys hardwired triple
  have hk : ∀ triple' ∈ C,
      (Finset.univ.filter fun triple ↦ overwriteKeys hardwired triple = triple').card = k :=
    fun triple' htriple' ↦
      card_fiber_overwriteKeys hardwired (Finset.mem_filter.mp htriple').2 h₀
  have hk0 : k ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨triple₀, by simp [triple₀, overwriteKeys_overwriteKeys]⟩
  have hcard : Fintype.card (KeyTriple Rate Capacity) = C.card * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hk,
      Finset.sum_const, smul_eq_mul]
  rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hin : ∀ triple' ∈ C,
      ∑ triple ∈ Finset.univ.filter (fun triple ↦ overwriteKeys hardwired triple = triple'),
        F (overwriteKeys hardwired triple) = (k : ℝ≥0∞) • F triple' := fun triple' htriple' ↦ by
    rw [Finset.sum_congr rfl fun triple htriple ↦ by rw [(Finset.mem_filter.mp htriple).2],
      Finset.sum_const, hk triple' htriple', Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_congr rfl hin, ← Finset.smul_sum, smul_smul, hcard, Nat.cast_mul]
  congr 1
  have hk' : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top k)) (Or.inr hk'), mul_assoc,
    ENNReal.inv_mul_cancel hk' (ENNReal.natCast_ne_top k), mul_one]

/-- **The hardwired runtime is the experiment with uniform keys consistent with
`hardwired₀`.** -/
theorem evalDistMap_spongeHardwiredReadRuntime_eq_average_consistent {γ : Type*}
    [MeasurableSpace γ] (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (I : L.Interp) (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (spongeHardwiredReadRuntime Rate Capacity hardwired₀ memory₀).evalDistMap I x.liftOrdinary
        ρ f =
      ∑ triple ∈ Finset.univ.filter (ConsistentWith hardwired₀),
        ((Finset.univ.filter (ConsistentWith hardwired₀)).card : ℝ≥0∞)⁻¹ •
          (spongeKeysRuntime (SpongeKeys.equivProd.symm triple)).evalDistMap I x ρ f := by
  rw [evalDistMap_spongeHardwiredReadRuntime_eq_average]
  exact sum_overwriteKeys_eq_sum_consistent hardwired₀
    (fun triple ↦ (spongeKeysRuntime (SpongeKeys.equivProd.symm triple)).evalDistMap I x ρ f)

end leanSphincs.Quantum

end
