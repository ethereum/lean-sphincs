module

public import Quantum.HardwiredEvent
public import Quantum.HardwiredReadError

@[expose] public section

/-!
# A read in the event bound, like a query

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the reads of the event bound. The graded
event bound charges a classical port additively (`Quantum/HardwiredFlipCost.lean`), but a read of
a cell that is not hardwired is a measurement in the decompressed basis: its flips of an
upward-closed event are cross terms of size `Θ(√ε)` (`quantum-security/OPEN-DECISIONS.md` §2).
This file charges such a read like a sponge call, in amplitude.

* **One cell** (`sum_readCell_flip_le`): for a labelling `d` of the cell's contents with
  `d none = false` and `k` filled values labelled `true`, the squared entries of the read
  operators `C |o⟩⟨o| C` between contents of different labels add up, over the outcomes `o`, to at
  most `8 k / |Value|`.
* **The certificate** (`posSemidef_readCell_certificate`): on the sponge register, with an event
  label `q` whose filled cells stay in the event and whose fresh cells enter it for a fraction at
  most `ε` of the values below grade `n`, the commutators of the read operators with the event,
  on grades at most `n`, satisfy `∑ₒ Yₒᴴ Yₒ ≤ 8 ε`. The proof is the block Frobenius bound
  `Quantum.MatrixMap.l2_opNorm_le_of_blocks` on the stacked commutators, the blocks being the
  registers with the read cell cleared.
* **The hardwired register** (`posSemidef_readKraus_certificate`): the read Kraus operators are
  classical on the hardwired cells and the memory, so for an event that does not depend on the
  memory the certificate holds block by block; a hardwired cell commutes with the event.
* **One read** (`rpow_inv_two_potential_readPortKraus_le`): with the fresh-cell bound `ε` of the
  slices of an upward-closed event below `N + 1` entries, on inputs of grade at most `N`, a read
  port raises the square root of the weight by at most `√(8 ε tr σ)`, like a sponge call
  (`rpow_inv_two_tsum_potential_le_of_certificate`: a measurement with a commutator certificate,
  by the `ℓ²` Minkowski inequality over the outcomes).
* **The graded event bound** (`eventWeight_spongeHardwiredRuntime_le_reads`): the sponge and read
  calls are the quantum calls of the mixed event bound, with rate `8 ε n` at the `n`-th of them,
  and only the program calls are charged additively.

Status: a toolkit result. No security statement about leanSphincs is proved in this file.
-/

open IPFunctor Matrix
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## One cell -/

section oneCell

variable {Value : Type} [Fintype Value] [DecidableEq Value] [Nonempty Value]

/-- The squared norm of the amplitude of the uniform superposition. -/
theorem norm_cellAmp_sq : ‖cellAmp Value‖ ^ 2 = (Fintype.card Value : ℝ)⁻¹ := by
  rw [cellAmp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The compression is symmetric up to conjugation, so its entries have symmetric norms. -/
theorem norm_cellCompress_symm (a o : Option Value) :
    ‖cellCompress Value o a‖ = ‖cellCompress Value a o‖ := by
  have h := congrFun (congrFun (conjTranspose_cellCompress Value) a) o
  rw [conjTranspose_apply] at h
  rw [← h, norm_star]

/-- The squared norms of a column of the compression add up to one. -/
theorem sum_norm_cellCompress_sq (o : Option Value) :
    ∑ a, ‖cellCompress Value a o‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (cellCompress_mul_self Value) o) o
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h' : ∑ a, cellCompress Value o a * cellCompress Value a o =
      ∑ a, ((‖cellCompress Value a o‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hs := congrFun (congrFun (conjTranspose_cellCompress Value) o) a
    rw [conjTranspose_apply] at hs
    rw [← hs, Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
    rfl
  rw [h', ← Complex.ofReal_sum] at h
  exact_mod_cast h

theorem norm_cellCompress_none_none_sq : ‖cellCompress Value none none‖ ^ 2 = 0 := by
  rw [cellCompress_none_none, norm_zero, sq, zero_mul]

theorem norm_cellCompress_some_none_sq (v : Value) :
    ‖cellCompress Value (some v) none‖ ^ 2 = (Fintype.card Value : ℝ)⁻¹ := by
  rw [cellCompress_some_none, norm_cellAmp_sq]

theorem norm_cellCompress_none_some_sq (v : Value) :
    ‖cellCompress Value none (some v)‖ ^ 2 = (Fintype.card Value : ℝ)⁻¹ := by
  rw [cellCompress_none_some, norm_cellAmp_sq]

theorem norm_cellCompress_some_some_sq_of_ne {v w : Value} (h : v ≠ w) :
    ‖cellCompress Value (some v) (some w)‖ ^ 2 = (Fintype.card Value : ℝ)⁻¹ ^ 2 := by
  rw [cellCompress_some_some]
  simp only [h, ↓reduceIte, zero_sub, norm_neg, norm_inv, Complex.norm_natCast]

/-- An entry of the read operator `C |o⟩⟨o| C`. -/
theorem readCell_none_apply (o a' a : Option Value) :
    readCell Value none o a' a = cellCompress Value a' o * cellCompress Value o a := by
  change (cellCompress Value * cellProj Value o * cellCompress Value) a' a = _
  rw [Matrix.mul_apply]
  simp only [cellProj, mul_diagonal]
  rw [Finset.sum_eq_single o (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

/-- The pairs of contents of different labels, as a sum of two products. -/
theorem sum_sum_flip_eq (d : Option Value → Bool) (x : Option Value → ℝ) :
    ∑ a', ∑ a, (if d a' = d a then 0 else x a' * x a) =
      2 * ((∑ a, if d a then x a else 0) * ∑ a, if d a then 0 else x a) := by
  set A := ∑ a, if d a then x a else 0
  set B := ∑ a, if d a then 0 else x a
  have h1 : ∀ a', ∑ a, (if d a' = d a then 0 else x a' * x a) =
      (if d a' then x a' else 0) * B + (if d a' then 0 else x a') * A := by
    intro a'
    simp only [A, B, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    cases d a' <;> cases d a <;> simp
  rw [Finset.sum_congr rfl fun a' _ ↦ h1 a', Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul]
  have hA : ∑ a', (if d a' then x a' else 0) = A := rfl
  have hB : ∑ a', (if d a' then 0 else x a') = B := rfl
  rw [hA, hB]
  ring

/-- **One cell.** Let `d` label the contents of a cell, with the empty cell labelled `false`, and
let `k` filled values be labelled `true`. Over the outcomes `o`, the squared entries of the read
operators `C |o⟩⟨o| C` between contents of different labels add up to at most `8 k / |Value|`. -/
theorem sum_readCell_flip_le (d : Option Value → Bool) (hd : d none = false) :
    ∑ o, ∑ a', ∑ a, (if d a' = d a then 0 else ‖readCell Value none o a' a‖ ^ 2) ≤
      8 * ((Finset.univ.filter fun v : Value ↦ d (some v) = true).card : ℝ) /
        Fintype.card Value := by
  set N : ℝ := (Fintype.card Value : ℝ)
  set k : ℝ := ((Finset.univ.filter fun v : Value ↦ d (some v) = true).card : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set x : Option Value → Option Value → ℝ := fun a o ↦ ‖cellCompress Value a o‖ ^ 2
  set A : Option Value → ℝ := fun o ↦ ∑ a, if d a then x a o else 0
  set B : Option Value → ℝ := fun o ↦ ∑ a, if d a then 0 else x a o
  have hx0 : ∀ a o, 0 ≤ x a o := fun a o ↦ sq_nonneg _
  have hA0 : ∀ o, 0 ≤ A o := fun o ↦ Finset.sum_nonneg fun a _ ↦ by split_ifs <;> simp [hx0]
  have hB0 : ∀ o, 0 ≤ B o := fun o ↦ Finset.sum_nonneg fun a _ ↦ by split_ifs <;> simp [hx0]
  have hAB : ∀ o, A o + B o = 1 := fun o ↦ by
    rw [← sum_norm_cellCompress_sq o, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp [x]
  have hA1 : ∀ o, A o ≤ 1 := fun o ↦ by linarith [hAB o, hB0 o]
  have hB1 : ∀ o, B o ≤ 1 := fun o ↦ by linarith [hAB o, hA0 o]
  -- The inner sums.
  have hinner : ∀ o, ∑ a', ∑ a, (if d a' = d a then 0 else ‖readCell Value none o a' a‖ ^ 2) =
      2 * (A o * B o) := fun o ↦ by
    rw [← sum_sum_flip_eq d (fun a ↦ x a o)]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [readCell_none_apply, norm_mul, mul_pow, norm_cellCompress_symm a o]
  -- The weight of a set of filled values in a column.
  have hfill : ∀ (p : Value → Bool) (o : Option Value) (c : ℝ),
      (∀ v, p v = true → x (some v) o ≤ c) →
      ∑ v : Value, (if p v then x (some v) o else 0) ≤
        ((Finset.univ.filter fun v : Value ↦ p v = true).card : ℝ) * c := fun p o c hc ↦ by
    rw [← Finset.sum_filter]
    calc ∑ v ∈ Finset.univ.filter (fun v ↦ p v = true), x (some v) o
        ≤ ∑ v ∈ Finset.univ.filter (fun v ↦ p v = true), c :=
          Finset.sum_le_sum fun v hv ↦ hc v (Finset.mem_filter.1 hv).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hnone : 2 * (A none * B none) ≤ 2 * k / N := by
    have hA : A none ≤ k * N⁻¹ := by
      simp only [A, Fintype.sum_option, hd, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact hfill (fun v ↦ d (some v)) none N⁻¹ fun v _ ↦
        (norm_cellCompress_some_none_sq v).le
    calc 2 * (A none * B none) ≤ 2 * (k * N⁻¹ * 1) := by
          gcongr
          exact hB1 _
      _ = 2 * k / N := by ring
  have hsome : ∀ w, 2 * (A (some w) * B (some w)) ≤
      if d (some w) then 4 / N else 2 * k / N ^ 2 := fun w ↦ by
    rcases hw : d (some w) with _ | _
    · have hA : A (some w) ≤ k * (N⁻¹ ^ 2) := by
        simp only [A, Fintype.sum_option, hd, Bool.false_eq_true, ↓reduceIte, zero_add]
        refine hfill (fun v ↦ d (some v)) (some w) _ fun v hv ↦ ?_
        have hvw : v ≠ w := fun h ↦ by rw [h, hw] at hv; exact absurd hv (by simp)
        exact (norm_cellCompress_some_some_sq_of_ne hvw).le
      simp only [Bool.false_eq_true, ↓reduceIte]
      calc 2 * (A (some w) * B (some w)) ≤ 2 * (k * (N⁻¹ ^ 2) * 1) := by
            gcongr
            exact hB1 _
        _ = 2 * k / N ^ 2 := by ring
    · have hB : B (some w) ≤ N⁻¹ + N * (N⁻¹ ^ 2) := by
        simp only [B, Fintype.sum_option, hd, Bool.false_eq_true, ↓reduceIte]
        refine add_le_add (norm_cellCompress_none_some_sq w).le ?_
        have h := hfill (fun v ↦ !d (some v)) (some w) (N⁻¹ ^ 2) fun v hv ↦ by
          have hvw : v ≠ w := fun h ↦ by rw [h, hw] at hv; exact absurd hv (by simp)
          exact (norm_cellCompress_some_some_sq_of_ne hvw).le
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ ↦ ?_)) (h.trans ?_)
        · cases d (some v) <;> simp
        · gcongr
          simp only [N]
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
      simp only [↓reduceIte]
      calc 2 * (A (some w) * B (some w)) ≤ 2 * (1 * (N⁻¹ + N * (N⁻¹ ^ 2))) := by
            gcongr
            exact hA1 _
        _ = 4 / N := by field_simp; ring
  rw [Finset.sum_congr rfl fun o _ ↦ hinner o, Fintype.sum_option]
  have hsum : ∑ w : Value, (if d (some w) then 4 / N else 2 * k / N ^ 2) ≤
      k * (4 / N) + N * (2 * k / N ^ 2) := by
    calc ∑ w : Value, (if d (some w) then 4 / N else 2 * k / N ^ 2)
        ≤ ∑ w : Value, ((if d (some w) then 4 / N else 0) + 2 * k / N ^ 2) :=
          Finset.sum_le_sum fun w _ ↦ by split_ifs <;> simp; positivity
      _ = k * (4 / N) + N * (2 * k / N ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ]
  calc 2 * (A none * B none) + ∑ w, 2 * (A (some w) * B (some w))
      ≤ 2 * k / N + (k * (4 / N) + N * (2 * k / N ^ 2)) :=
        add_le_add hnone ((Finset.sum_le_sum fun w _ ↦ hsome w).trans hsum)
    _ = 8 * k / N := by field_simp; ring

end oneCell

/-! ## The register -/

section register

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- A one-cell operator between two registers that differ only at the cell. -/
theorem spongeCellOp_setCell_apply (cell : SpongeCell Rate Capacity)
    (M : Matrix (Option cell.Value) (Option cell.Value) ℂ)
    (register : SpongeDatabaseRegister Rate Capacity) (a' a : Option cell.Value) :
    spongeCellOp cell M (register.setCell cell a') (register.setCell cell a) = M a' a := by
  cases cell with
  | capacityKeyIn block =>
    simp only [spongeCellOp, SpongeDatabaseRegister.setCell, kroneckerMap_apply, oneCell_apply,
      Matrix.one_apply_eq, mul_one, Function.update_self]
    exact ite_eq_left (fun j hj ↦ by rw [Function.update_of_ne hj, Function.update_of_ne hj])
  | capacityKeyOut rateMid =>
    simp only [spongeCellOp, SpongeDatabaseRegister.setCell, kroneckerMap_apply, oneCell_apply,
      Matrix.one_apply_eq, mul_one, one_mul, Function.update_self]
    exact ite_eq_left (fun j hj ↦ by rw [Function.update_of_ne hj, Function.update_of_ne hj])
  | rateKey capacity =>
    simp only [spongeCellOp, SpongeDatabaseRegister.setCell, kroneckerMap_apply, oneCell_apply,
      Matrix.one_apply_eq, one_mul, Function.update_self]
    exact ite_eq_left (fun j hj ↦ by rw [Function.update_of_ne hj, Function.update_of_ne hj])

/-- The registers that agree with `register` off the cell are the settings of the cell. -/
theorem sum_setCell_none_eq {M : Type*} [AddCommMonoid M] (cell : SpongeCell Rate Capacity)
    (register : SpongeDatabaseRegister Rate Capacity) (hr : register.cell cell = none)
    (f : SpongeDatabaseRegister Rate Capacity → M) :
    ∑ s, (if s.setCell cell none = register then f s else 0) =
      ∑ a, f (register.setCell cell a) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun s ↦ s.cell cell) (fun a ↦ register.setCell cell a)
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ ↦ ?_) (fun s hs ↦ ?_) (fun a _ ↦ ?_) (fun s hs ↦ ?_)
  · rw [Finset.mem_filter, SpongeDatabaseRegister.setCell_setCell]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hr, SpongeDatabaseRegister.setCell_cell_self]
  · rw [Finset.mem_filter] at hs
    rw [← hs.2, SpongeDatabaseRegister.setCell_setCell, SpongeDatabaseRegister.setCell_cell_self]
  · exact SpongeDatabaseRegister.cell_setCell_self _ _ _
  · rw [Finset.mem_filter] at hs
    rw [← hs.2, SpongeDatabaseRegister.setCell_setCell, SpongeDatabaseRegister.setCell_cell_self]

/-- Clearing a cell and agreeing off it. -/
theorem setCell_none_eq_of_agree {cell : SpongeCell Rate Capacity}
    {register register' : SpongeDatabaseRegister Rate Capacity}
    (h : ∀ cell' ≠ cell, register.cell cell' = register'.cell cell') :
    register.setCell cell none = register'.setCell cell none := by
  refine SpongeDatabaseRegister.ext_cell fun cell' ↦ ?_
  by_cases hc : cell' = cell
  · subst hc
    rw [SpongeDatabaseRegister.cell_setCell_self, SpongeDatabaseRegister.cell_setCell_self]
  · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ hc, SpongeDatabaseRegister.cell_setCell_of_ne _ hc,
      h cell' hc]

/-- Filling an empty database cell does not decrease the size. -/
theorem _root_.Quantum.Database.size_le_size_update {X Y : Type} [Fintype X] [DecidableEq X]
    (D : Database X Y) {x : X} (hx : D x = none) (u : Option Y) :
    D.size ≤ Database.size (Function.update D x u) := by
  refine Finset.card_le_card fun y hy ↦ ?_
  rw [Finset.mem_filter] at hy ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  by_cases h : y = x
  · subst h
    rw [hx] at hy
    exact absurd hy.2 (by simp)
  · rw [Function.update_of_ne h]
    exact hy.2

/-- Filling an empty cell does not decrease the grade. -/
theorem databaseGrade_le_setCell (cell : SpongeCell Rate Capacity)
    (register : SpongeDatabaseRegister Rate Capacity) (hr : register.cell cell = none)
    (a : Option cell.Value) :
    databaseGrade register ≤ databaseGrade (register.setCell cell a) := by
  obtain ⟨D₁, D₂, D₃⟩ := register
  cases cell with
  | capacityKeyIn block =>
    have h := Database.size_le_size_update D₁ hr a
    simp only [databaseGrade, SpongeDatabaseRegister.setCell] at h ⊢
    omega
  | capacityKeyOut rateMid =>
    have h := Database.size_le_size_update D₂ hr a
    simp only [databaseGrade, SpongeDatabaseRegister.setCell] at h ⊢
    omega
  | rateKey capacity =>
    have h := Database.size_le_size_update D₃ hr a
    simp only [databaseGrade, SpongeDatabaseRegister.setCell] at h ⊢
    omega

end register

/-! ## The certificate of a read -/

section certificate

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

open scoped Matrix.Norms.L2Operator

/-- The commutator of the read of `cell` with outcome `o` (the cell not hardwired) with the event
labelled `q`, on the registers of grade at most `n`. -/
noncomputable def readCommutator (cell : SpongeCell Rate Capacity)
    (q : SpongeDatabaseRegister Rate Capacity → Bool) (n : ℕ) (o : Option cell.Value) :
    Matrix (SpongeDatabaseRegister Rate Capacity) (SpongeDatabaseRegister Rate Capacity) ℂ :=
  ((diagonal fun D ↦ if q D then (1 : ℂ) else 0) * spongeCellOp cell (readCell cell.Value none o) -
      spongeCellOp cell (readCell cell.Value none o) * diagonal fun D ↦ if q D then (1 : ℂ) else 0) *
    diagonal fun D ↦ if databaseGrade D ≤ n then (1 : ℂ) else 0

theorem readCommutator_apply (cell : SpongeCell Rate Capacity)
    (q : SpongeDatabaseRegister Rate Capacity → Bool) (n : ℕ) (o : Option cell.Value)
    (D' D : SpongeDatabaseRegister Rate Capacity) :
    readCommutator cell q n o D' D =
      ((if q D' then (1 : ℂ) else 0) - (if q D then 1 else 0)) *
        spongeCellOp cell (readCell cell.Value none o) D' D *
          (if databaseGrade D ≤ n then 1 else 0) := by
  simp only [readCommutator, mul_diagonal, Matrix.sub_apply, diagonal_mul]
  ring

variable [Nonempty Rate] [Nonempty Capacity]

/-- **The certificate of a read.** Let `q` label an event of the sponge register whose members
stay members when the empty cell `cell` is filled, and which a fresh fill of `cell` enters for a
fraction at most `ε` of the values, from registers of grade at most `n`. The commutators of the
read of `cell` with the event, on grades at most `n`, satisfy `∑ₒ Yₒᴴ Yₒ ≤ 8 ε`. -/
theorem posSemidef_readCell_certificate (cell : SpongeCell Rate Capacity)
    (q : SpongeDatabaseRegister Rate Capacity → Bool) (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hup : ∀ ρ : SpongeDatabaseRegister Rate Capacity, q ρ = true → ρ.cell cell = none →
      ∀ v, q (ρ.setCell cell (some v)) = true)
    (hfresh : ∀ ρ : SpongeDatabaseRegister Rate Capacity, q ρ = false → databaseGrade ρ ≤ n →
      ρ.cell cell = none →
      ((Finset.univ.filter fun v ↦ q (ρ.setCell cell (some v)) = true).card : ℝ) /
        Fintype.card cell.Value ≤ ε) :
    ((8 * ε) • (1 : Matrix (SpongeDatabaseRegister Rate Capacity)
        (SpongeDatabaseRegister Rate Capacity) ℂ) -
      ∑ o, (readCommutator cell q n o)ᴴ * readCommutator cell q n o).PosSemidef := by
  set Z : Matrix (Option cell.Value × SpongeDatabaseRegister Rate Capacity)
      (SpongeDatabaseRegister Rate Capacity) ℂ :=
    Matrix.of fun i D ↦ readCommutator cell q n i.1 i.2 D with hZdef
  have hZ : Zᴴ * Z = ∑ o, (readCommutator cell q n o)ᴴ * readCommutator cell q n o := by
    ext D D'
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Z, of_apply,
      Fintype.sum_prod_type]
  rw [← hZ]
  refine MatrixMap.posSemidef_scalar_sub_gram_of_norm_sq_le Z ?_
  have h8 : 0 ≤ 8 * ε := by positivity
  -- Nonzero entries stay in the block of the cleared cell.
  have hA : ∀ (i : Option cell.Value × SpongeDatabaseRegister Rate Capacity) D, Z i D ≠ 0 →
      i.2.setCell cell none = D.setCell cell none := fun i D h ↦ by
    have h' : spongeCellOp cell (readCell cell.Value none i.1) i.2 D ≠ 0 := fun h0 ↦ h (by
      simp only [Z, of_apply, readCommutator_apply, h0, mul_zero, zero_mul])
    exact setCell_none_eq_of_agree fun cell' hc' ↦ spongeCellOp_apply_ne_zero h' cell' hc'
  have hnorm : ‖Z‖ ≤ √(8 * ε) := by
    refine Matrix.l2_opNorm_le_of_blocks (fun i ↦ i.2.setCell cell none)
      (fun D ↦ D.setCell cell none) hA (Real.sqrt_nonneg _) fun D ↦ ?_
    rw [Real.sq_sqrt h8]
    set ρ := D.setCell cell none with hρdef
    have hρ : ρ.cell cell = none := SpongeDatabaseRegister.cell_setCell_self _ _ _
    have hρρ : ρ.setCell cell none = ρ := by
      rw [hρdef, SpongeDatabaseRegister.setCell_setCell]
    set d : Option cell.Value → Bool := fun a ↦ q (ρ.setCell cell a) with hddef
    set G : ℝ := if databaseGrade ρ ≤ n then 1 else 0 with hG
    -- The squared entries of one block.
    have hterm : ∀ o a' a, ‖Z (o, ρ.setCell cell a') (ρ.setCell cell a)‖ ^ 2 ≤
        G * (if d a' = d a then 0 else ‖readCell cell.Value none o a' a‖ ^ 2) := by
      intro o a' a
      simp only [Z, of_apply, readCommutator_apply, spongeCellOp_setCell_apply]
      by_cases hda : d a' = d a
      · have : q (ρ.setCell cell a') = q (ρ.setCell cell a) := hda
        simp [this, hda]
      · simp only [hda, ↓reduceIte]
        have hdiff : ‖(if q (ρ.setCell cell a') then (1 : ℂ) else 0) -
            (if q (ρ.setCell cell a) then 1 else 0)‖ = 1 := by
          have : q (ρ.setCell cell a') ≠ q (ρ.setCell cell a) := hda
          cases h₁ : q (ρ.setCell cell a') <;> cases h₂ : q (ρ.setCell cell a) <;>
            simp_all
        have hg : ‖(if databaseGrade (ρ.setCell cell a) ≤ n then (1 : ℂ) else 0)‖ ≤ G := by
          by_cases hga : databaseGrade (ρ.setCell cell a) ≤ n
          · have : databaseGrade ρ ≤ n := (databaseGrade_le_setCell cell ρ hρ a).trans hga
            simp [hga, this, G]
          · simp only [hga, ↓reduceIte, norm_zero, G]
            split_ifs <;> norm_num
        have hG0 : 0 ≤ G := by simp only [G]; split_ifs <;> norm_num
        have hG1 : G ≤ 1 := by simp only [G]; split_ifs <;> norm_num
        rw [norm_mul, norm_mul, hdiff, one_mul, mul_pow]
        calc ‖readCell cell.Value none o a' a‖ ^ 2 *
              ‖(if databaseGrade (ρ.setCell cell a) ≤ n then (1 : ℂ) else 0)‖ ^ 2
            ≤ ‖readCell cell.Value none o a' a‖ ^ 2 * G ^ 2 := by gcongr
          _ ≤ ‖readCell cell.Value none o a' a‖ ^ 2 * G := by
              gcongr
              nlinarith
          _ = _ := mul_comm _ _
    -- The block sum.
    have hrow : ∀ o a', ∑ j', ‖Z (o, ρ.setCell cell a') j'‖ ^ 2 =
        ∑ a, ‖Z (o, ρ.setCell cell a') (ρ.setCell cell a)‖ ^ 2 := by
      intro o a'
      rw [← sum_setCell_none_eq cell ρ hρ (fun j' ↦ ‖Z (o, ρ.setCell cell a') j'‖ ^ 2)]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      split_ifs with hj
      · rfl
      · have h0 : Z (o, ρ.setCell cell a') j' = 0 := by
          by_contra hne
          refine hj ?_
          rw [← hA _ _ hne]
          simp only [SpongeDatabaseRegister.setCell_setCell, hρρ]
        rw [h0, norm_zero, sq, zero_mul]
    calc ∑ i : Option cell.Value × SpongeDatabaseRegister Rate Capacity,
          (if i.2.setCell cell none = ρ then ∑ j', ‖Z i j'‖ ^ 2 else 0)
        = ∑ o, ∑ a', ∑ a, ‖Z (o, ρ.setCell cell a') (ρ.setCell cell a)‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          rw [sum_setCell_none_eq cell ρ hρ (fun s ↦ ∑ j', ‖Z (o, s) j'‖ ^ 2)]
          exact Finset.sum_congr rfl fun a' _ ↦ hrow o a'
      _ ≤ ∑ o, ∑ a', ∑ a,
            G * (if d a' = d a then 0 else ‖readCell cell.Value none o a' a‖ ^ 2) :=
          Finset.sum_le_sum fun o _ ↦ Finset.sum_le_sum fun a' _ ↦
            Finset.sum_le_sum fun a _ ↦ hterm o a' a
      _ = G * ∑ o, ∑ a', ∑ a,
            (if d a' = d a then 0 else ‖readCell cell.Value none o a' a‖ ^ 2) := by
          simp only [Finset.mul_sum]
      _ ≤ 8 * ε := by
          by_cases hg : databaseGrade ρ ≤ n
          · simp only [G, hg, ↓reduceIte, one_mul]
            have hdnone : d none = q ρ := by simp only [d, hρρ]
            cases hq : q ρ
            · have hd : d none = false := hdnone.trans hq
              refine (sum_readCell_flip_le d hd).trans ?_
              have hf := hfresh ρ hq hg hρ
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_left hf (by norm_num)
            · have hall : ∀ a, d a = true := fun a ↦ by
                rcases a with _ | v
                · exact hdnone.trans hq
                · exact hup ρ hq hρ v
              have h0 : ∑ o, ∑ a', ∑ a,
                  (if d a' = d a then 0 else ‖readCell cell.Value none o a' a‖ ^ 2) = 0 :=
                Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun a' _ ↦
                  Finset.sum_eq_zero fun a _ ↦ by simp [hall a', hall a]
              rw [h0]
              exact h8
          · simp only [G, hg, ↓reduceIte, zero_mul]
            exact h8
  calc ‖Z‖ ^ 2 ≤ √(8 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = 8 * ε := Real.sq_sqrt h8

end certificate

/-! ## A Kraus family with a commutator certificate -/

section kraus

variable {D : Type} [Fintype D] [DecidableEq D] {A : Type} [Fintype A] [DecidableEq A]
  {ι : Type} [Fintype ι]

/-- **A measurement charged like a query.** Let `K r` be a complete family of Kraus operators,
`Q` an operator, and let the commutators `Y r = Q K r - K r Q` satisfy `∑ᵣ (Y r P)ᴴ (Y r P) ≤ c`
for a diagonal `P` that fixes `σ`. Then the weight of `Q` after the measurement satisfies
`√w' ≤ √w + √(c tr σ)`. -/
theorem rpow_inv_two_tsum_potential_le_of_certificate (K : ι → Matrix D D ℂ)
    (hK : ∑ r, (K r)ᴴ * K r = 1) (Q : Matrix D D ℂ) (p : D → ℂ) {c : ℝ}
    (hc : 0 ≤ c)
    (hcert : (c • (1 : Matrix D D ℂ) - ∑ r, ((Q * K r - K r * Q) * diagonal p)ᴴ *
      ((Q * K r - K r * Q) * diagonal p)).PosSemidef)
    {σ : Matrix (A × D) (A × D) ℂ} (hσ : σ.PosSemidef)
    (hsupp : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ diagonal p) σ = σ) :
    (∑' r, potential Q (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K r) σ)) ^ (2⁻¹ : ℝ) ≤
      potential Q σ ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal c * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ) := by
  set I : Matrix A A ℂ := 1
  have hpot : ∀ τ : Matrix (A × D) (A × D) ℂ,
      potential Q τ = ENNReal.ofReal (MatrixMap.conj (I ⊗ₖ Q) τ).trace.re :=
    fun τ ↦ by rw [potential, MatrixMap.amplifyLeft_conj]
  set Y : ι → Matrix D D ℂ := fun r ↦ Q * K r - K r * Q
  have hsplit : ∀ r, (I ⊗ₖ Q) * (I ⊗ₖ K r) = (I ⊗ₖ K r) * (I ⊗ₖ Q) + I ⊗ₖ Y r := fun r ↦ by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, ← kronecker_add]
    congr 1
    simp only [Y]
    abel
  have hterm : ∀ r, potential Q (MatrixMap.conj (I ⊗ₖ K r) σ) ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (MatrixMap.conj ((I ⊗ₖ K r) * (I ⊗ₖ Q)) σ).trace.re ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (MatrixMap.conj (I ⊗ₖ Y r) σ).trace.re ^ (2⁻¹ : ℝ) := fun r ↦ by
    rw [hpot, ← LinearMap.comp_apply, ← MatrixMap.conj_mul, hsplit]
    exact MatrixMap.ofReal_trace_conj_add_rpow_le hσ _ _
  refine (rpow_inv_two_tsum_le_of_le_add hterm).trans (add_le_add (le_of_eq ?_) ?_)
  · -- The weight of `Q` is kept on the average over the outcomes.
    have hnn : ∀ r, 0 ≤ (MatrixMap.conj ((I ⊗ₖ K r) * (I ⊗ₖ Q)) σ).trace.re := fun r ↦
      (hσ.mul_mul_conjTranspose_same _).trace_re_nonneg
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hnn r, hpot]
    congr 2
    rw [← Complex.re_sum]
    congr 1
    simp only [MatrixMap.trace_conj_apply, ← Matrix.trace_sum, ← Finset.sum_mul]
    congr 1
    have h : ∑ r, ((I ⊗ₖ K r) * (I ⊗ₖ Q))ᴴ * ((I ⊗ₖ K r) * (I ⊗ₖ Q)) =
        (I ⊗ₖ Q)ᴴ * (I ⊗ₖ Q) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      simp only [← Matrix.mul_assoc, ← Finset.sum_mul]
      simp only [conjTranspose_kronecker, I, conjTranspose_one, ← mul_kronecker_mul,
        Matrix.one_mul]
      rw [sum_kronecker_right, hK, one_kronecker_one, Matrix.one_mul]
    rw [h]
  · -- The commutators cost at most `c tr σ`.
    have hnn : ∀ r, 0 ≤ (MatrixMap.conj (I ⊗ₖ Y r) σ).trace.re := fun r ↦
      (hσ.mul_mul_conjTranspose_same _).trace_re_nonneg
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hnn r]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hYP : ∀ r, MatrixMap.conj (I ⊗ₖ Y r) σ =
        MatrixMap.conj (I ⊗ₖ (Y r * diagonal p)) σ := fun r ↦ by
      conv_lhs => rw [← hsupp]
      rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul]
    have htr : ∑ r, (MatrixMap.conj (I ⊗ₖ Y r) σ).trace.re =
        ((I ⊗ₖ ∑ r, (Y r * diagonal p)ᴴ * (Y r * diagonal p)) * σ).trace.re := by
      rw [← Complex.re_sum, ← sum_kronecker_right, Finset.sum_mul, Matrix.trace_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hYP, MatrixMap.trace_conj_apply, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.one_mul]
    rw [htr]
    have h := (PosSemidef.one.kronecker hcert).trace_mul_re_nonneg hσ
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, kronecker_add, kronecker_smul, kronecker_smul,
      one_kronecker_one, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
      neg_one_smul, Complex.neg_re, smul_eq_mul] at h
    calc _ = (((1 : Matrix A A ℂ) ⊗ₖ ∑ r, ((Q * K r - K r * Q) * diagonal p)ᴴ *
          ((Q * K r - K r * Q) * diagonal p)) * σ).trace.re := rfl
      _ ≤ c * σ.trace.re := by linarith

end kraus

/-! ## The read ports of the hardwired runtime -/

section classicalKraus

variable {QuantumPart ClassicalPart : Type} [Fintype QuantumPart] [DecidableEq QuantumPart]
  [Fintype ClassicalPart] [DecidableEq ClassicalPart]

/-- A block diagonal operator after a classical Kraus operator acts before its move. -/
theorem classicalKraus_mul_blockDiagonal (accepts : ClassicalPart → Prop) [DecidablePred accepts]
    (move : ClassicalPart → ClassicalPart) (act : ClassicalPart → Matrix QuantumPart QuantumPart ℂ)
    (P : ClassicalPart → Matrix QuantumPart QuantumPart ℂ) :
    classicalKraus accepts move act * blockDiagonal P =
      classicalKraus accepts move fun b ↦ act b * P b := by
  ext ⟨t', b'⟩ ⟨t, b⟩
  simp only [Matrix.mul_apply, blockDiagonal_apply, classicalKraus_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single b (fun b₂ _ hb₂ ↦ by simp [hb₂]) (by simp)]
  by_cases h : accepts b ∧ b' = move b <;> simp [h]

omit [Fintype QuantumPart] [DecidableEq QuantumPart] [Fintype ClassicalPart] in
/-- Classical Kraus operators with the same classical part subtract action by action. -/
theorem classicalKraus_sub (accepts : ClassicalPart → Prop) [DecidablePred accepts]
    (move : ClassicalPart → ClassicalPart)
    (act act' : ClassicalPart → Matrix QuantumPart QuantumPart ℂ) :
    classicalKraus accepts move act - classicalKraus accepts move act' =
      classicalKraus accepts move fun b ↦ act b - act' b := by
  ext s' s
  simp only [Matrix.sub_apply, classicalKraus_apply]
  split_ifs <;> simp

end classicalKraus

section hardwired

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [Nonempty Rate] [Nonempty Capacity] {Memory : Type} [Fintype Memory]
  [DecidableEq Memory]

/-- **The certificate of a read of the hardwired register.** Let `event` not depend on the
memory, let its members stay members when an empty cell `cell` that is not hardwired is filled,
and let a fresh fill of such a cell enter it for a fraction at most `ε` of the values, from
databases of grade at most `n`. The commutators of the read of `cell` with the event, on grades
at most `n`, satisfy `∑ᵣ Yᵣᴴ Yᵣ ≤ 8 ε`. -/
theorem posSemidef_readKraus_certificate (cell : SpongeCell Rate Capacity)
    (update : Memory → Option cell.Value → Memory)
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (hmem : ∀ databases hardwired memory memory',
      (databases, hardwired, memory) ∈ event → (databases, hardwired, memory') ∈ event)
    (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hup : ∀ (hardwired : HardwiredCells Rate Capacity) memory
      (ρ : SpongeDatabaseRegister Rate Capacity), hardwired.cell cell = none →
      (ρ, hardwired, memory) ∈ event → ρ.cell cell = none →
      ∀ v, (ρ.setCell cell (some v), hardwired, memory) ∈ event)
    (hfresh : ∀ (hardwired : HardwiredCells Rate Capacity) memory
      (ρ : SpongeDatabaseRegister Rate Capacity), hardwired.cell cell = none →
      (ρ, hardwired, memory) ∉ event → databaseGrade ρ ≤ n → ρ.cell cell = none →
      ((Finset.univ.filter fun v ↦ (ρ.setCell cell (some v), hardwired, memory) ∈ event).card :
        ℝ) / Fintype.card cell.Value ≤ ε) :
    ((8 * ε) • (1 : Matrix (HardwiredRegister Rate Capacity Memory)
        (HardwiredRegister Rate Capacity Memory) ℂ) -
      ∑ r, ((hardwiredProjector event * readKraus cell update r -
          readKraus cell update r * hardwiredProjector event) *
          diagonal fun s : HardwiredRegister Rate Capacity Memory ↦
            if databaseGrade s.1 ≤ n then (1 : ℂ) else 0)ᴴ *
        ((hardwiredProjector event * readKraus cell update r -
          readKraus cell update r * hardwiredProjector event) *
          diagonal fun s : HardwiredRegister Rate Capacity Memory ↦
            if databaseGrade s.1 ≤ n then (1 : ℂ) else 0)).PosSemidef := by
  set Qb : HardwiredCells Rate Capacity × Memory →
      Matrix (SpongeDatabaseRegister Rate Capacity) (SpongeDatabaseRegister Rate Capacity) ℂ :=
    fun b ↦ diagonal fun D ↦ if (D, b) ∈ event then (1 : ℂ) else 0 with hQbdef
  set Pd : Matrix (SpongeDatabaseRegister Rate Capacity) (SpongeDatabaseRegister Rate Capacity) ℂ :=
    diagonal fun D ↦ if databaseGrade D ≤ n then (1 : ℂ) else 0 with hPddef
  have hQ : hardwiredProjector event = blockDiagonal Qb := by
    rw [hardwiredProjector, labelProjector, hQbdef, blockDiagonal_diagonal]
    congr 1
    funext s
    simp
  have hP : (diagonal fun s : HardwiredRegister Rate Capacity Memory ↦
      if databaseGrade s.1 ≤ n then (1 : ℂ) else 0) = blockDiagonal fun _ ↦ Pd := by
    rw [hPddef, blockDiagonal_diagonal]
  have hQmove : ∀ (memory' : Memory) (b : HardwiredCells Rate Capacity × Memory),
      Qb (b.1, memory') = Qb b := fun memory' b ↦ by
    simp only [hQbdef]
    congr 1
    funext D
    by_cases h : (D, b) ∈ event
    · simp [h, hmem D b.1 b.2 memory' h]
    · have h' : (D, b.1, memory') ∉ event := fun h' ↦ h (hmem D b.1 memory' b.2 h')
      simp [h, h']
  set act : Option cell.Value × Memory → HardwiredCells Rate Capacity × Memory →
      Matrix (SpongeDatabaseRegister Rate Capacity) (SpongeDatabaseRegister Rate Capacity) ℂ :=
    fun r b ↦ spongeCellOp cell (readCell cell.Value (b.1.cell cell) r.1) with hact
  have hY : ∀ r, (hardwiredProjector event * readKraus cell update r -
      readKraus cell update r * hardwiredProjector event) *
        (diagonal fun s : HardwiredRegister Rate Capacity Memory ↦
          if databaseGrade s.1 ≤ n then (1 : ℂ) else 0) =
      classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
        (fun b ↦ (b.1, update r.2 r.1)) fun b ↦ (Qb b * act r b - act r b * Qb b) * Pd := by
    intro r
    rw [hQ, hP, readKraus, blockDiagonal_mul_classicalKraus, classicalKraus_mul_blockDiagonal,
      classicalKraus_sub, classicalKraus_mul_blockDiagonal]
    congr 1
    funext b
    rw [hQmove]
  simp only [hY]
  have hmove : ∀ r : Option cell.Value × Memory, ∀ b b' : HardwiredCells Rate Capacity × Memory,
      b.2 = r.2 → b'.2 = r.2 → (b.1, update r.2 r.1) = (b'.1, update r.2 r.1) → b = b' :=
    fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)
  simp only [conjTranspose_classicalKraus_mul_self _ _ _ (hmove _), sum_blockDiagonal]
  rw [← blockDiagonal_one, ← blockDiagonal_smul, ← blockDiagonal_sub]
  refine posSemidef_blockDiagonal fun b ↦ ?_
  have hsum : ∑ r : Option cell.Value × Memory, (if b.2 = r.2 then
      ((Qb b * act r b - act r b * Qb b) * Pd)ᴴ * ((Qb b * act r b - act r b * Qb b) * Pd)
      else 0) =
      ∑ o : Option cell.Value, ((Qb b * act (o, b.2) b - act (o, b.2) b * Qb b) * Pd)ᴴ *
        ((Qb b * act (o, b.2) b - act (o, b.2) b * Qb b) * Pd) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp
  simp only [Pi.smul_apply, Pi.one_apply, Pi.sub_apply]
  rw [hsum]
  rcases hcell : b.1.cell cell with _ | v
  · -- The cell is not hardwired: the certificate of the read.
    have h := posSemidef_readCell_certificate cell (fun D ↦ decide ((D, b) ∈ event)) n hε0
      (fun ρ hq hρ v ↦ by
        simp only [decide_eq_true_eq] at hq ⊢
        exact hup b.1 b.2 ρ hcell hq hρ v)
      (fun ρ hq hg hρ ↦ by
        simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hq ⊢
        exact hfresh b.1 b.2 ρ hcell hq hg hρ)
    convert h using 3 with o
    simp only [readCommutator, act, hcell, Qb, Pd, decide_eq_true_eq]
  · -- The cell is hardwired: the read commutes with the event.
    have h0 : ∀ o : Option cell.Value, Qb b * act (o, b.2) b - act (o, b.2) b * Qb b = 0 := by
      intro o
      simp only [act, hcell, readCell]
      split_ifs <;> simp
    simp only [h0, Matrix.zero_mul, conjTranspose_zero, Matrix.mul_zero, Finset.sum_const_zero,
      sub_zero]
    exact PosSemidef.one.smul (by positivity)

end hardwired

/-! ## The read ports charged like queries -/

section port

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- Upward closure of the slices, cell by cell on the register. -/
theorem mem_setCell_of_upwardClosed {event : Set (HardwiredRegister Rate Capacity Memory)}
    {hardwired : HardwiredCells Rate Capacity} {memory : Memory}
    (h : UpwardClosed (eventSlice event hardwired memory)) (cell : SpongeCell Rate Capacity)
    (ρ : SpongeDatabaseRegister Rate Capacity) (hmem : (ρ, hardwired, memory) ∈ event)
    (hρ : ρ.cell cell = none) (v : cell.Value) :
    (ρ.setCell cell (some v), hardwired, memory) ∈ event := by
  cases cell with
  | capacityKeyIn block => exact h.capacityKeyIn ρ.toSpongeDatabases hmem block v hρ
  | capacityKeyOut rateMid => exact h.capacityKeyOut ρ.toSpongeDatabases hmem rateMid v hρ
  | rateKey capacity => exact h.rateKey ρ.toSpongeDatabases hmem capacity v hρ

/-- The fresh-cell bound of the slices, cell by cell on the register, in `ℝ`. -/
theorem card_filter_setCell_div_le_of_freshCellBound
    {event : Set (HardwiredRegister Rate Capacity Memory)} [DecidablePred (· ∈ event)]
    {hardwired : HardwiredCells Rate Capacity} {memory : Memory} {N : ℕ} {ε : ℝ≥0∞}
    (hεtop : ε ≠ ⊤) (h : FreshCellBound (eventSlice event hardwired memory) (N + 1) ε)
    (cell : SpongeCell Rate Capacity) (ρ : SpongeDatabaseRegister Rate Capacity)
    (hnot : (ρ, hardwired, memory) ∉ event) (hg : databaseGrade ρ ≤ N)
    (hρ : ρ.cell cell = none) :
    ((Finset.univ.filter fun v ↦ (ρ.setCell cell (some v), hardwired, memory) ∈ event).card :
      ℝ) / Fintype.card cell.Value ≤ ε.toReal := by
  have h₁ : ρ.1.size < N + 1 := by simp only [databaseGrade] at hg; omega
  have h₂ : ρ.2.1.size < N + 1 := by simp only [databaseGrade] at hg; omega
  have h₃ : ρ.2.2.size < N + 1 := by simp only [databaseGrade] at hg; omega
  have hE : ((Finset.univ.filter fun v ↦ (ρ.setCell cell (some v), hardwired, memory) ∈ event).card :
      ℝ≥0∞) / Fintype.card cell.Value ≤ ε := by
    cases cell with
    | capacityKeyIn block =>
      convert h.capacityKeyIn ρ.toSpongeDatabases hnot h₁ h₂ h₃ block hρ using 4
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    | capacityKeyOut rateMid =>
      convert h.capacityKeyOut ρ.toSpongeDatabases hnot h₁ h₂ h₃ rateMid hρ using 4
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    | rateKey capacity =>
      convert h.rateKey ρ.toSpongeDatabases hnot h₁ h₂ h₃ capacity hρ using 4
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
  have h := ENNReal.toReal_mono hεtop hE
  rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h

variable [Nonempty Rate] [Nonempty Capacity]

/-- **A read charged like a query.** Let `event` not depend on the memory, with upward-closed
slices whose fresh cells enter them for a fraction at most `ε` below `N + 1` entries. On inputs
of grade at most `N`, a read raises the square root of the weight of `event` by at most
`√(8 ε tr σ)`. -/
theorem rpow_inv_two_potential_readKraus_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (hmem : ∀ databases hardwired memory memory',
      (databases, hardwired, memory) ∈ event → (databases, hardwired, memory') ∈ event)
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory)) {N : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ hardwired memory, FreshCellBound (eventSlice event hardwired memory) (N + 1) ε)
    (cell : SpongeCell Rate Capacity) (update : Memory → Option cell.Value → Memory)
    (hK : ∑ r, (readKraus cell update r)ᴴ * readKraus cell update r = 1)
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef)
    (hσg : QuerySupportedOn (fun q : Unit × HardwiredRegister Rate Capacity Memory ↦
      databaseGrade q.2.1) (Set.Iic N) σ) :
    (∑' r, potential (hardwiredProjector event)
        (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus cell update r) σ)) ^ (2⁻¹ : ℝ) ≤
      potential (hardwiredProjector event) σ ^ (2⁻¹ : ℝ) +
        (8 * ε * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ) := by
  have hc : (0 : ℝ) ≤ 8 * ε.toReal := by positivity
  have hcert := posSemidef_readKraus_certificate cell update event hmem N ENNReal.toReal_nonneg
    (fun hardwired memory ρ _ hρm hρ v ↦
      mem_setCell_of_upwardClosed (hup hardwired memory) cell ρ hρm hρ v)
    (fun hardwired memory ρ _ hρm hg hρ ↦
      card_filter_setCell_div_le_of_freshCellBound hεtop (hε hardwired memory) cell ρ hρm hg hρ)
  have hsupp : MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ
      diagonal fun s : HardwiredRegister Rate Capacity Memory ↦
        if databaseGrade s.1 ≤ N then (1 : ℂ) else 0) σ = σ := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    exact hσg.conj_diagonal_eq_self fun q hq ↦ by simp [Set.mem_Iic.mp hq]
  refine (rpow_inv_two_tsum_potential_le_of_certificate (readKraus cell update) hK
    (hardwiredProjector event) _ hc ?_ hσ hsupp).trans_eq ?_
  · convert hcert using 2
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hεtop]
    norm_num

/-- **A read port charged like a query**: `rpow_inv_two_potential_readKraus_le` for the read
ports of the hardwired runtime. -/
theorem rpow_inv_two_potential_readPortKraus_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (hmem : ∀ databases hardwired memory memory',
      (databases, hardwired, memory) ∈ event → (databases, hardwired, memory') ∈ event)
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory)) {N : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ hardwired memory, FreshCellBound (eventSlice event hardwired memory) (N + 1) ε)
    (port : ReadPort Rate Capacity Memory)
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef)
    (hσg : QuerySupportedOn (fun q : Unit × HardwiredRegister Rate Capacity Memory ↦
      databaseGrade q.2.1) (Set.Iic N) σ) :
    (∑' r, potential (hardwiredProjector event) (MatrixMap.conj (readPortKraus port r) σ)) ^
        (2⁻¹ : ℝ) ≤
      potential (hardwiredProjector event) σ ^ (2⁻¹ : ℝ) +
        (8 * ε * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ) := by
  have hunit : ∀ {M N : Matrix (HardwiredRegister Rate Capacity Memory)
      (HardwiredRegister Rate Capacity Memory) ℂ},
      (1 : Matrix Unit Unit ℂ) ⊗ₖ M = (1 : Matrix Unit Unit ℂ) ⊗ₖ N → M = N := by
    intro M N h
    ext s s'
    simpa using congrFun (congrFun h ((), s)) ((), s')
  have hK : ∀ (cell : SpongeCell Rate Capacity) (update : Memory → Option cell.Value → Memory),
      ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus cell update r)ᴴ *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus cell update r) = 1 →
      ∑ r, (readKraus cell update r)ᴴ * readKraus cell update r = 1 := by
    intro cell update h
    refine hunit ?_
    calc (1 : Matrix Unit Unit ℂ) ⊗ₖ ∑ r, (readKraus cell update r)ᴴ * readKraus cell update r
        = ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus cell update r)ᴴ *
            ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus cell update r) := by
          rw [← sum_kronecker_right]
          simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
            Matrix.one_mul]
      _ = 1 := h
      _ = (1 : Matrix Unit Unit ℂ) ⊗ₖ 1 := one_kronecker_one.symm
  cases port with
  | readCapacityKeyIn block update =>
    have h := sum_readKrausCapacityKeyIn (Memory := Memory) block update
    simp only [readKrausCapacityKeyIn_eq_readKraus] at h
    simp only [readPortKraus, readKrausCapacityKeyIn_eq_readKraus]
    exact rpow_inv_two_potential_readKraus_le event hmem hup hεtop hε (.capacityKeyIn block) update
      (hK (.capacityKeyIn block) update h) hσ hσg
  | readCapacityKeyOut rateMid update =>
    have h := sum_readKrausCapacityKeyOut (Memory := Memory) rateMid update
    simp only [readKrausCapacityKeyOut_eq_readKraus] at h
    simp only [readPortKraus, readKrausCapacityKeyOut_eq_readKraus]
    exact rpow_inv_two_potential_readKraus_le event hmem hup hεtop hε (.capacityKeyOut rateMid) update
      (hK (.capacityKeyOut rateMid) update h) hσ hσg
  | readRateKey capacity update =>
    have h := sum_readKrausRateKey (Memory := Memory) capacity update
    simp only [readKrausRateKey_eq_readKraus] at h
    simp only [readPortKraus, readKrausRateKey_eq_readKraus]
    exact rpow_inv_two_potential_readKraus_le event hmem hup hεtop hε (.rateKey capacity) update
      (hK (.rateKey capacity) update h) hσ hσg

end port

/-! ## The graded event bound with reads charged like queries -/

section graded

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] {Memory : Type}
  [Fintype Memory] [DecidableEq Memory]

/-- The program ports of the hardwired runtime: the only ports charged additively when the
reads are charged like queries. -/
def hardwiredIsProgram {Memory : Type} : (hardwiredSpec Rate Capacity Memory).Port → Bool
  | .inl _ => false
  | .inr _ => true

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

variable [Nonempty Rate] [Nonempty Capacity]

/-- **The graded event bound, reads charged like queries.** Let `event` not depend on the memory,
with upward-closed slices and without the start `(∅, hardwired₀, memory₀)`. Let a program make
at most `queryCalls` sponge and read calls and `programCalls` program calls, let a fresh cell
enter `event` with probability at most `ε n` at the `n`-th sponge or read call, for databases
below `n + programCalls + 1` entries, and let every program call `port` raise the weight of
`event` by at most `programCost port σ`. Then
`√w ≤ ∑_{n < queryCalls} √(8 ε n) + √(∑ programCost)`. -/
theorem rpow_inv_two_eventWeight_spongeHardwiredRuntime_le_reads
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (hmem : ∀ databases hardwired memory memory',
      (databases, hardwired, memory) ∈ event → (databases, hardwired, memory') ∈ event)
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory))
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (hempty : hardwiredStart hardwired₀ memory₀ ∉ event) {queryCalls programCalls : ℕ}
    (ε : ℕ → ℝ≥0∞) (hεtop : ∀ n < queryCalls, ε n ≠ ⊤)
    (hε : ∀ n < queryCalls, ∀ hardwired memory,
      FreshCellBound (eventSlice event hardwired memory) (n + programCalls + 1) (ε n))
    (programCost : ProgramPort Rate Capacity →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (hprogram : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (programPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + programCost port σ)
    (I : L.Interp) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hxq : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxK : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (ρ : SubState A) :
    (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).eventWeight I
        (hardwiredProjector event) x
        (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ^
          (2⁻¹ : ℝ) ≤
      ∑ n ∈ Finset.range queryCalls, (8 * ε n) ^ (2⁻¹ : ℝ) +
        (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).totalWeight I
          (hardwiredCost (fun _ _ ↦ 0) programCost) x
          (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ^
            (2⁻¹ : ℝ) := by
  set R := spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀
  have hρ0 : (ρ.matrix ⊗ₖ R.init.matrix).PosSemidef := (ρ.prod R.init).posSemidef
  have htr : ENNReal.ofReal (ρ.matrix ⊗ₖ R.init.matrix).trace.re ≤ 1 := by
    rw [← SubState.matrix_prod]
    exact ENNReal.ofReal_le_one.mpr (ρ.prod R.init).trace_re_le_one
  have hz : hardwiredProjector event *
      (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix = 0 := by
    rw [hardwiredProjector, labelProjector, SubState.matrix_basis]
    ext a b
    rw [diagonal_mul, Matrix.single_apply, Matrix.zero_apply]
    by_cases h : hardwiredStart hardwired₀ memory₀ = a ∧ hardwiredStart hardwired₀ memory₀ = b
    · rcases h with ⟨rfl, rfl⟩
      simp [hempty]
    · simp [h]
  have hzero : potential (hardwiredProjector event)
      (ρ.matrix ⊗ₖ (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix) = 0 := by
    rw [potential, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply,
      ← mul_kronecker_mul, hz, kronecker_zero, Matrix.zero_mul, Matrix.trace_zero,
      Complex.zero_re, ENNReal.ofReal_zero]
  have hgrade : QuerySupportedOn
      (fun m : A × HardwiredRegister Rate Capacity Memory ↦ databaseGrade m.2.1) (Set.Iic 0)
      (ρ.matrix ⊗ₖ (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix) := by
    intro m m' hm
    rw [SubState.matrix_basis, kroneckerMap_apply] at hm
    have h := right_ne_zero_of_mul hm
    rw [Matrix.single_apply] at h
    split_ifs at h with he
    · constructor <;> simp [← he.1, ← he.2, databaseGrade, Database.size_empty]
    · exact False.elim (h rfl)
  have h := rpow_inv_two_eventWeight_le_mixed R I (hardwiredProjector event)
    hardwiredIsProgram (fun s : HardwiredRegister Rate Capacity Memory ↦ databaseGrade s.1)
    (fun i r t σ hσ ↦ querySupportedOn_spongeHardwiredRuntime_step hardwired₀ memory₀ i r t σ hσ)
    (fun n ↦ 8 * ε n) (hardwiredCost (fun _ _ ↦ 0) programCost) queryCalls programCalls
    (fun n hn i hi σ hσ hσg ↦ ?_) (fun i hi σ hσ ↦ ?_) x hxq hxK hρ0 hgrade
  · refine h.trans (add_le_add (Finset.sum_le_sum fun n _ ↦ ?_)
      (le_of_eq (congrArg (· ^ (2⁻¹ : ℝ)) ((congrArg (· + _) hzero).trans (zero_add _)))))
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc 8 * ε n * ENNReal.ofReal (ρ.matrix ⊗ₖ R.init.matrix).trace.re ≤ 8 * ε n * 1 := by
          gcongr
      _ = 8 * ε n := mul_one _
  · rcases i with (p | c) | c
    · have hs : ∑' r : Unit, potential (hardwiredProjector event)
          ((R.step (.inl (.inl p))).branch r σ) =
          potential (hardwiredProjector event)
            (MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U p) σ) := by
        rw [tsum_fintype, Fintype.sum_unique, spongeHardwiredRuntime_step_sponge]
        rfl
      refine (congrArg (· ^ (2⁻¹ : ℝ)) hs).trans_le
        ((rpow_inv_two_potential_spongeHardwired_le event hup (hεtop n hn) (hε n hn) hardwired₀
          memory₀ p hσ hσg).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))))
      exact mul_le_mul_left (mul_le_mul_left (by norm_num) _) _
    · have hs : ∑' r : c.Result, potential (hardwiredProjector event)
          ((R.step (.inl (.inr c))).branch r σ) =
          ∑' r : c.Result, potential (hardwiredProjector event)
            (MatrixMap.conj (readPortKraus c r) σ) :=
        tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_read]; rfl
      exact (congrArg (· ^ (2⁻¹ : ℝ)) hs).trans_le
        (rpow_inv_two_potential_readPortKraus_le event hmem hup (hεtop n hn) (hε n hn) c hσ hσg)
    · exact absurd hi (by simp [hardwiredIsProgram])
  · rcases i with (p | c) | c
    · exact absurd hi (by simp [hardwiredIsProgram])
    · exact absurd hi (by simp [hardwiredIsProgram])
    · have hs : ∑' r : c.Result, potential (hardwiredProjector event)
          ((R.step (.inr c)).branch r σ) =
          ∑' r : c.Result, potential (hardwiredProjector event)
            (MatrixMap.conj (programPortKraus c r) σ) :=
        tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_program]; rfl
      exact hs.trans_le (hprogram c σ hσ)

/-- **The graded event bound, reads charged like queries**, squared. -/
theorem eventWeight_spongeHardwiredRuntime_le_reads
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (hmem : ∀ databases hardwired memory memory',
      (databases, hardwired, memory) ∈ event → (databases, hardwired, memory') ∈ event)
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory))
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (hempty : hardwiredStart hardwired₀ memory₀ ∉ event) {queryCalls programCalls : ℕ}
    (ε : ℕ → ℝ≥0∞) (hεtop : ∀ n < queryCalls, ε n ≠ ⊤)
    (hε : ∀ n < queryCalls, ∀ hardwired memory,
      FreshCellBound (eventSlice event hardwired memory) (n + programCalls + 1) (ε n))
    (programCost : ProgramPort Rate Capacity →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (hprogram : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (programPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + programCost port σ)
    (I : L.Interp) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hxq : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxK : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (ρ : SubState A) :
    (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).eventWeight I
        (hardwiredProjector event) x
        (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ≤
      (∑ n ∈ Finset.range queryCalls, (8 * ε n) ^ (2⁻¹ : ℝ) +
        (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).totalWeight I
          (hardwiredCost (fun _ _ ↦ 0) programCost) x
          (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ^
            (2⁻¹ : ℝ)) ^ 2 := by
  have h := ENNReal.rpow_le_rpow (rpow_inv_two_eventWeight_spongeHardwiredRuntime_le_reads event
    hmem hup hardwired₀ memory₀ hempty ε hεtop hε programCost hprogram I x hxq hxK ρ)
    (by norm_num : (0 : ℝ) ≤ 2)
  rwa [rpow_inv_two_rpow_two, ENNReal.rpow_two] at h

end graded

end leanSphincs.Quantum

end
