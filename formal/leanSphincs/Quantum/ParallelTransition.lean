module

public import leanSphincs.Quantum.HardwiredEvent

@[expose] public section

/-!
# The parallel transition lemma

Slice T4 of `quantum-security/qrpm-design.md`, §3.7. A round of `width` calls of one key port
acts on `width` disjoint query registers at once. For an event of the hardwired register that is
a union of one-cell events (some recorded cell of the port's database has its value in a target),
one round moves the square root of the event weight by at most `√(6 · width · ε)`, against
`width · √(6 ε)` for `width` sequential calls. This is the round analogue of the per-call
certificate `posSemidef_spongeHardwired_certificate` of `Quantum/HardwiredEvent.lean`.

* **Union bound over cells** (`l2_opNorm_commutator_le_of_cover`): let `Q` be the projector of
  an event covered by projectors `G c` (`G c ≤ Q`), in the sense that every transition of `U`
  into or out of the event lands in, or leaves, some `G c` with `H c`, a projector commuting with
  `U`. If `‖[G c, U] H c Λ‖ ≤ a c` for every `c`, and every basis state lies in `H c` for a set of
  `c` with `∑ (a c)² ≤ total`, then `‖[Q, U] Λ‖ ≤ √total`. The two directions of `[Q, U]` have
  orthogonal ranges, and the squared amplitude entering the event splits over the cells.
* **The shear** (`shear_addReads_eq`): on the basis states whose slot `slot` queries the cell
  `cell`, subtracting the response of `slot` from the other slots of `cell` turns the round into
  a single call at `slot` followed by the calls of the other cells, which keep the cell event.
* **The parallel transition lemma** (`l2_opNorm_commutator_roundProduct_le`): for a table
  oracle conjugated by an involution `C` of the runtime register, a per-cell commutator bound
  `√r` gives `√(width · r)` for the round.
* **Rounds of `rateKey`** (`l2_opNorm_commutator_rateKeyRound_le`): on the hardwired runtime,
  with the fresh-cell rate `ε`, a round of `width` calls of `rateKey` on grades at most `n` has
  `‖[Q, U] P‖ ≤ √(width · 6 ε)`. The cell events of the capacity keys are handled through the
  lockstep rounds (`Quantum/ParallelEventBound.lean`).

The `eraseCell` lemmas (`eraseCell_of_spongeHardwired_U_ne_zero`): a nonzero entry of a key port
of the hardwired runtime keeps the classical data, the queried cell, and the databases with the
queried cell erased.

**Status.** No security theorem of leanSphincs is proved yet. This file is a toolkit used by
`Quantum/ParallelEventBound.lean`.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace leanSphincs.Quantum.Parallel

open _root_.Quantum leanSphincs.Quantum

/-! ## Diagonal projectors on vectors -/

section diag

variable {Index : Type*} [Fintype Index] [DecidableEq Index]

theorem labelProjector_mulVec (labelling : Index → Bool) (label : Bool) (v : Index → ℂ)
    (index : Index) :
    (labelProjector labelling label *ᵥ v) index =
      if labelling index = label then v index else 0 := by
  simp [labelProjector, mulVec_diagonal]

omit [Fintype Index] in
/-- The label projector of the constant label `true` is the identity. -/
theorem labelProjector_const_true :
    labelProjector (fun _ : Index ↦ true) true = (1 : Matrix Index Index ℂ) := by
  simp [labelProjector]

theorem labelProjector_mul_self (labelling : Index → Bool) (label : Bool) :
    (labelProjector labelling label * labelProjector labelling label : Matrix Index Index ℂ) =
      labelProjector labelling label :=
  (isStarProjection_labelProjector labelling label).isIdempotentElem

theorem labelProjector_true_mul_false (labelling : Index → Bool) :
    (labelProjector labelling true * labelProjector labelling false : Matrix Index Index ℂ) = 0 :=
  labelProjector_mul_labelProjector_of_ne labelling (by decide)

theorem labelProjector_mul_mul_self (labelling labelling' : Index → Bool) (label label' : Bool) :
    (labelProjector labelling label *
        (labelProjector labelling' label' * labelProjector labelling label) :
      Matrix Index Index ℂ) =
      labelProjector labelling label * labelProjector labelling' label' := by
  simp only [labelProjector, diagonal_mul_diagonal]
  congr 1
  funext index
  split_ifs <;> simp

omit [Fintype Index] in
theorem conjTranspose_labelProjector_eq (labelling : Index → Bool) (label : Bool) :
    (labelProjector labelling label : Matrix Index Index ℂ)ᴴ = labelProjector labelling label :=
  conjTranspose_labelProjector labelling label

/-- A projector of a label preserved by `U` commutes with `U`. -/
theorem labelProjector_mul_comm_of_preserves (U : Matrix Index Index ℂ) (labelling : Index → Bool)
    (label : Bool) (h : ∀ x x', U x' x ≠ 0 → labelling x' = labelling x) :
    labelProjector labelling label * U = U * labelProjector labelling label := by
  ext x' x
  simp only [labelProjector, diagonal_mul, mul_diagonal]
  by_cases hU : U x' x = 0
  · simp [hU]
  · rw [h x x' hU, mul_comm]

/-- The squared length of a vector. -/
noncomputable def sumNormSq (v : Index → ℂ) : ℝ :=
  ∑ index, ‖v index‖ ^ 2

omit [DecidableEq Index] in
theorem sumNormSq_nonneg (v : Index → ℂ) : 0 ≤ sumNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq Index] in
/-- Squared lengths of vectors with disjoint supports add. -/
theorem sumNormSq_sub_of_disjoint {v v' : Index → ℂ} (h : ∀ index, v index = 0 ∨ v' index = 0) :
    sumNormSq (v - v') = sumNormSq v + sumNormSq v' := by
  simp only [sumNormSq, ← Finset.sum_add_distrib, Pi.sub_apply]
  refine Finset.sum_congr rfl fun index _ ↦ ?_
  rcases h index with h | h <;> simp [h]

/-- A vector splits into its parts on and off a label. -/
theorem sumNormSq_labelProjector_add (labelling : Index → Bool) (v : Index → ℂ) :
    sumNormSq (labelProjector labelling true *ᵥ v) +
      sumNormSq (labelProjector labelling false *ᵥ v) = sumNormSq v := by
  simp only [sumNormSq, ← Finset.sum_add_distrib, labelProjector_mulVec]
  refine Finset.sum_congr rfl fun index _ ↦ ?_
  cases labelling index <;> simp

theorem sumNormSq_labelProjector_le (labelling : Index → Bool) (label : Bool) (v : Index → ℂ) :
    sumNormSq (labelProjector labelling label *ᵥ v) ≤ sumNormSq v := by
  refine Finset.sum_le_sum fun index _ ↦ ?_
  rw [labelProjector_mulVec]
  split_ifs <;> simp

theorem sumNormSq_mulVec_le {Index' : Type*} [Fintype Index'] (K : Matrix Index' Index ℂ)
    (v : Index → ℂ) : sumNormSq (K *ᵥ v) ≤ ‖K‖ ^ 2 * sumNormSq v :=
  Matrix.sum_norm_mulVec_sq_le K v

theorem l2_opNorm_le_of_sumNormSq_le {Index' : Type*} [Fintype Index'] {K : Matrix Index' Index ℂ}
    {total : ℝ} (htotal : 0 ≤ total) (h : ∀ v, sumNormSq (K *ᵥ v) ≤ total * sumNormSq v) :
    ‖K‖ ≤ √total := by
  refine Matrix.l2_opNorm_le_of_sum_norm_mulVec_sq_le (Real.sqrt_nonneg total) fun v ↦ ?_
  rw [Real.sq_sqrt htotal]
  exact h v

/-- Multiplying by contractions on both sides does not increase the norm. -/
theorem l2_opNorm_sandwich_le {A B C : Matrix Index Index ℂ} (hA : ‖A‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖A * B * C‖ ≤ ‖B‖ :=
  (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hC).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)))

end diag

/-! ## Certificates and norms -/

section cert

variable {Index Index' : Type*} [Fintype Index'] [Fintype Index] [DecidableEq Index]

/-- A Gram certificate `r • 1 - Kᴴ K ⪰ 0` bounds the squared norm of `K`. -/
theorem l2_opNorm_sq_le_of_posSemidef {K : Matrix Index' Index ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : (r • (1 : Matrix Index Index ℂ) - Kᴴ * K).PosSemidef) : ‖K‖ ^ 2 ≤ r := by
  have hv : ∀ v : Index → ℂ, sumNormSq (K *ᵥ v) ≤ r * sumNormSq v := fun v ↦ by
    have h0 := h.dotProduct_mulVec_nonneg v
    rw [sub_mulVec, dotProduct_sub, star_dotProduct_conjTranspose_mul_self_mulVec, smul_mulVec,
      one_mulVec, dotProduct_smul, sub_nonneg, Complex.real_smul] at h0
    simp only [star_dotProduct_self_eq_sum_norm_sq] at h0
    have h1 : ((sumNormSq (K *ᵥ v) : ℝ) : ℂ) ≤ ((r * sumNormSq v : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
      exact h0
    exact Complex.real_le_real.mp h1
  have := l2_opNorm_le_of_sumNormSq_le hr hv
  calc ‖K‖ ^ 2 ≤ (√r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = r := Real.sq_sqrt hr

end cert

/-! ## The union bound over cells -/

section union

variable {Index : Type*} [Fintype Index] [DecidableEq Index] {CellIndex : Type*}
  [Fintype CellIndex]

/-- The label projector on the register `Index`; an abbreviation local to the union bound. -/
abbrev proj (labelling : Index → Bool) (label : Bool) : Matrix Index Index ℂ :=
  labelProjector labelling label

/-- **Entering the event, cell by cell.** The amplitude that `U` carries from outside the event
`event` (inputs restricted to `inputs`, outputs to `outputs`) into it is bounded through the
cells. -/
theorem l2_opNorm_enter_le (U : Matrix Index Index ℂ) (outputs event inputs : Index → Bool)
    (cellEvent cellLabel : CellIndex → Index → Bool) (bound : CellIndex → ℝ) {total : ℝ}
    (htotal : 0 ≤ total)
    (hsub : ∀ c x, cellEvent c x = true → event x = true)
    (hlabel : ∀ c x x', U x' x ≠ 0 → cellLabel c x' = cellLabel c x)
    (hcover : ∀ x x', U x' x ≠ 0 → event x = false → event x' = true → outputs x' = true →
      ∃ c, cellEvent c x' = true ∧ cellLabel c x' = true)
    (hcell : ∀ c, ‖proj outputs true * proj (cellEvent c) true * U * proj (cellEvent c) false *
      proj (cellLabel c) true * proj inputs true‖ ≤ bound c)
    (hmult : ∀ x, inputs x = true →
      ∑ c, (if cellLabel c x = true then bound c ^ 2 else 0) ≤ total) :
    ‖proj outputs true * proj event true * U * proj event false * proj inputs true‖ ≤ √total := by
  refine l2_opNorm_le_of_sumNormSq_le htotal fun v ↦ ?_
  set x := proj event false *ᵥ (proj inputs true *ᵥ v) with hx
  set y := U *ᵥ x with hy
  have hlhs : (proj outputs true * proj event true * U * proj event false * proj inputs true) *ᵥ v =
      proj outputs true *ᵥ (proj event true *ᵥ y) := by
    simp only [hy, hx, ← mulVec_mulVec]
  -- The cell pieces of the output.
  have hpiece : ∀ c, proj outputs true *ᵥ
        (proj (cellEvent c) true *ᵥ (proj (cellLabel c) true *ᵥ y)) =
      (proj outputs true * proj (cellEvent c) true * U * proj (cellEvent c) false *
        proj (cellLabel c) true * proj inputs true) *ᵥ (proj event false *ᵥ v) := fun c ↦ by
    have hm : proj outputs true * proj (cellEvent c) true * U * proj (cellEvent c) false *
        proj (cellLabel c) true * proj inputs true * proj event false =
        proj outputs true * proj (cellEvent c) true * proj (cellLabel c) true * U *
          proj event false * proj inputs true := by
      ext x' x
      simp only [labelProjector, Matrix.mul_assoc, diagonal_mul_diagonal, diagonal_mul,
        mul_diagonal]
      by_cases hU : U x' x = 0
      · simp [hU]
      · rw [hlabel c x x' hU]
        by_cases hq : event x = false
        · have hg : cellEvent c x = false := by
            by_contra hg
            simp only [Bool.not_eq_false] at hg
            simp [hsub c x hg] at hq
          by_cases h1 : outputs x' = true <;> by_cases h2 : cellEvent c x' = true <;>
            by_cases h3 : cellLabel c x = true <;> by_cases h4 : inputs x = true <;>
            simp [hq, hg, h1, h2, h3, h4]
        · simp [hq]
    rw [mulVec_mulVec v, hm]
    simp only [hy, hx, ← mulVec_mulVec]
  -- Pointwise: the event output is covered by the cell outputs.
  have hpt : ∀ x', ‖(proj outputs true *ᵥ (proj event true *ᵥ y)) x'‖ ^ 2 ≤
      ∑ c, ‖(proj outputs true *ᵥ
        (proj (cellEvent c) true *ᵥ (proj (cellLabel c) true *ᵥ y))) x'‖ ^ 2 :=
    fun x' ↦ by
    simp only [labelProjector_mulVec]
    by_cases hox : outputs x' = true
    · by_cases hqx : event x' = true
      · by_cases hyx : y x' = 0
        · simp [hyx]
        · obtain ⟨x₀, -, hx₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyx
          have hU : U x' x₀ ≠ 0 := left_ne_zero_of_mul hx₀
          have hxx : x x₀ ≠ 0 := right_ne_zero_of_mul hx₀
          have hq0 : event x₀ = false := by
            by_contra hq0
            apply hxx
            simp only [hx, labelProjector_mulVec]
            simp [hq0]
          obtain ⟨c, hgc, hhc⟩ := hcover x₀ x' hU hq0 hqx hox
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun c ↦
            ‖(if outputs x' = true then (if cellEvent c x' = true then
              (if cellLabel c x' = true then y x' else 0) else 0) else 0)‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c))
          simp [hox, hqx, hgc, hhc]
      · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        simp [hox, hqx]
    · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp [hox]
  -- Each cell piece is bounded by its weighted input.
  have hcellv : ∀ c,
      sumNormSq (proj outputs true *ᵥ (proj (cellEvent c) true *ᵥ (proj (cellLabel c) true *ᵥ y))) ≤
        bound c ^ 2 *
          sumNormSq (proj (cellLabel c) true *ᵥ (proj inputs true *ᵥ (proj event false *ᵥ v))) :=
    fun c ↦ by
    rw [hpiece c]
    have hK : ∀ u, (proj outputs true * proj (cellEvent c) true * U * proj (cellEvent c) false *
        proj (cellLabel c) true * proj inputs true) *ᵥ u =
        (proj outputs true * proj (cellEvent c) true * U * proj (cellEvent c) false *
          proj (cellLabel c) true * proj inputs true) *ᵥ
            (proj (cellLabel c) true *ᵥ (proj inputs true *ᵥ u)) := fun u ↦ by
      rw [mulVec_mulVec, mulVec_mulVec]
      congr 1
      ext x' x
      simp only [labelProjector, mul_diagonal]
      by_cases h1 : cellLabel c x = true <;> by_cases h2 : inputs x = true <;> simp [h1, h2]
    rw [hK]
    refine (sumNormSq_mulVec_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcell c) 2)
      (sumNormSq_nonneg _)
  -- Sum over the cells.
  rw [hlhs]
  calc sumNormSq (proj outputs true *ᵥ (proj event true *ᵥ y))
      ≤ ∑ c, sumNormSq (proj outputs true *ᵥ (proj (cellEvent c) true *ᵥ
          (proj (cellLabel c) true *ᵥ y))) := by
        simp only [sumNormSq]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun x' _ ↦ hpt x'
    _ ≤ ∑ c, bound c ^ 2 *
          sumNormSq (proj (cellLabel c) true *ᵥ (proj inputs true *ᵥ (proj event false *ᵥ v))) :=
        Finset.sum_le_sum fun c _ ↦ hcellv c
    _ = ∑ x', (if inputs x' = true then (if event x' = false then ‖v x'‖ ^ 2 else 0) else 0) *
          ∑ c, (if cellLabel c x' = true then bound c ^ 2 else 0) := by
        simp only [sumNormSq, labelProjector_mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases h1 : cellLabel c x' = true <;> by_cases h2 : inputs x' = true <;>
          by_cases h3 : event x' = false <;> simp [h1, h2, h3, mul_comm]
    _ ≤ ∑ x', total * ‖v x'‖ ^ 2 := by
        refine Finset.sum_le_sum fun x' _ ↦ ?_
        split_ifs with h2 h3
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hmult x' h2) (sq_nonneg _)
        · rw [zero_mul]
          exact mul_nonneg htotal (sq_nonneg _)
        · rw [zero_mul]
          exact mul_nonneg htotal (sq_nonneg _)
    _ = total * sumNormSq v := by rw [sumNormSq, Finset.mul_sum]

/-- The amplitude a cell event gains, bounded by its commutator. -/
theorem l2_opNorm_cell_enter_le (U : Matrix Index Index ℂ)
    (cellEvent cellLabel inputs : Index → Bool) :
    ‖proj cellEvent true * U * proj cellEvent false * proj cellLabel true * proj inputs true‖ ≤
      ‖(proj cellEvent true * U - U * proj cellEvent true) * proj cellLabel true *
        proj inputs true‖ := by
  have he : proj cellEvent true * U * proj cellEvent false * proj cellLabel true *
        proj inputs true =
      proj cellEvent true * ((proj cellEvent true * U - U * proj cellEvent true) *
        proj cellLabel true * proj inputs true) * proj cellEvent false := by
    ext x' x
    simp only [labelProjector, diagonal_mul, mul_diagonal, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.sub_apply]
    cases cellEvent x <;> cases cellEvent x' <;> simp
  rw [he]
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (l2_opNorm_labelProjector_le_one _ _)).trans ?_
  refine (l2_opNorm_mul _ _).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_labelProjector_le_one _ _)

/-- The amplitude a cell event loses, bounded by its commutator, for `U` preserving the
label. -/
theorem l2_opNorm_cell_leave_le (U : Matrix Index Index ℂ)
    (cellEvent cellLabel inputs : Index → Bool)
    (hlabel : ∀ x x', U x' x ≠ 0 → cellLabel x' = cellLabel x) :
    ‖proj inputs true * proj cellEvent true * Uᴴ * proj cellEvent false * proj cellLabel true‖ ≤
      ‖(proj cellEvent true * U - U * proj cellEvent true) * proj cellLabel true *
        proj inputs true‖ := by
  rw [← l2_opNorm_conjTranspose]
  have he : (proj inputs true * proj cellEvent true * Uᴴ * proj cellEvent false *
        proj cellLabel true)ᴴ =
      -(proj cellEvent false * ((proj cellEvent true * U - U * proj cellEvent true) *
        proj cellLabel true * proj inputs true) * proj cellEvent true) := by
    simp only [conjTranspose_mul, conjTranspose_labelProjector_eq, conjTranspose_conjTranspose]
    ext x' x
    simp only [labelProjector, diagonal_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.sub_apply, Matrix.neg_apply]
    by_cases hU : U x' x = 0
    · simp [hU]
    · rw [hlabel x x' hU]
      by_cases hgx : cellEvent x = true <;> by_cases hgx' : cellEvent x' = true <;>
        simp [hgx, hgx']
  rw [he, norm_neg]
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (l2_opNorm_labelProjector_le_one _ _)).trans ?_
  refine (l2_opNorm_mul _ _).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_labelProjector_le_one _ _)

/-- The commutator splits into the amplitude entering and the amplitude leaving the event. -/
theorem l2_opNorm_commutator_le_of_enter_leave (U : Matrix Index Index ℂ)
    (event inputs : Index → Bool) {total : ℝ} (htotal : 0 ≤ total)
    (hin : ‖proj event true * U * proj event false * proj inputs true‖ ≤ √total)
    (hout : ‖proj inputs true * proj event true * Uᴴ * proj event false‖ ≤ √total) :
    ‖(proj event true * U - U * proj event true) * proj inputs true‖ ≤ √total := by
  have hout' : ‖proj event false * U * proj event true * proj inputs true‖ ≤ √total := by
    rw [← l2_opNorm_conjTranspose]
    simpa only [conjTranspose_mul, conjTranspose_labelProjector_eq, conjTranspose_conjTranspose,
      Matrix.mul_assoc] using hout
  refine l2_opNorm_le_of_sumNormSq_le htotal fun v ↦ ?_
  have hsplit : (proj event true * U - U * proj event true) * proj inputs true =
      proj event true * U * proj event false * proj inputs true -
        proj event false * U * proj event true * proj inputs true := by
    have h1 : (proj event false : Matrix Index Index ℂ) = 1 - proj event true := by
      rw [one_sub_labelProjector_bool]
      rfl
    rw [h1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [hsplit, sub_mulVec, sumNormSq_sub_of_disjoint]
  · have e1 : (proj event true * U * proj event false * proj inputs true) *ᵥ v =
        (proj event true * U * proj event false * proj inputs true) *ᵥ (proj event false *ᵥ v) := by
      rw [mulVec_mulVec]
      congr 1
      simp only [Matrix.mul_assoc, labelProjector_mul_mul_self]
    have e2 : (proj event false * U * proj event true * proj inputs true) *ᵥ v =
        (proj event false * U * proj event true * proj inputs true) *ᵥ (proj event true *ᵥ v) := by
      rw [mulVec_mulVec]
      congr 1
      simp only [Matrix.mul_assoc, labelProjector_mul_mul_self]
    rw [e1, e2]
    have hs : 0 ≤ √total := Real.sqrt_nonneg total
    calc sumNormSq ((proj event true * U * proj event false * proj inputs true) *ᵥ
            (proj event false *ᵥ v)) +
          sumNormSq ((proj event false * U * proj event true * proj inputs true) *ᵥ
            (proj event true *ᵥ v))
        ≤ (√total) ^ 2 * sumNormSq (proj event false *ᵥ v) +
            (√total) ^ 2 * sumNormSq (proj event true *ᵥ v) := by
          refine add_le_add ?_ ?_
          · exact (sumNormSq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hin 2) (sumNormSq_nonneg _))
          · exact (sumNormSq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hout' 2) (sumNormSq_nonneg _))
      _ = total * sumNormSq v := by
          rw [Real.sq_sqrt htotal, ← mul_add, add_comm, sumNormSq_labelProjector_add]
  · intro x'
    simp only [← mulVec_mulVec, labelProjector_mulVec]
    cases event x' <;> simp

/-- **The union bound over cells.** Let the event `event` be covered by the cell events
`cellEvent c` (`cellEvent c ≤ event`), each paired with a label `cellLabel c` preserved by `U`:
every transition of `U` into or out of the event has some cell `c` with `cellEvent c` and
`cellLabel c` on its event side. If the commutator of `U` with each cell event, restricted to
`cellLabel c` and to inputs in `inputs`, has norm at most `bound c`, and every basis state meets
the labels `cellLabel c` with `∑ (bound c)² ≤ total`, then `‖[Q, U] Λ‖ ≤ √total`. -/
theorem l2_opNorm_commutator_le_of_cover (U : Matrix Index Index ℂ) (event inputs : Index → Bool)
    (cellEvent cellLabel : CellIndex → Index → Bool) (bound : CellIndex → ℝ) {total : ℝ}
    (htotal : 0 ≤ total)
    (hsub : ∀ c x, cellEvent c x = true → event x = true)
    (hlabel : ∀ c x x', U x' x ≠ 0 → cellLabel c x' = cellLabel c x)
    (hcover : ∀ x x', U x' x ≠ 0 → event x ≠ event x' →
      ∃ c, (cellEvent c x' = true ∧ cellLabel c x' = true ∧ event x' = true) ∨
        (cellEvent c x = true ∧ cellLabel c x = true ∧ event x = true))
    (hcell : ∀ c, ‖(proj (cellEvent c) true * U - U * proj (cellEvent c) true) *
      proj (cellLabel c) true * proj inputs true‖ ≤ bound c)
    (hmult : ∀ x, ∑ c, (if cellLabel c x = true then bound c ^ 2 else 0) ≤ total) :
    ‖(proj event true * U - U * proj event true) * proj inputs true‖ ≤ √total := by
  refine l2_opNorm_commutator_le_of_enter_leave U event inputs htotal ?_ ?_
  · -- Entering.
    have h := l2_opNorm_enter_le (outputs := fun _ ↦ true) U event inputs cellEvent cellLabel
      bound htotal hsub hlabel
      (fun x x' hU hq hq' _ ↦ by
        obtain ⟨c, hc⟩ := hcover x x' hU (by rw [hq, hq']; decide)
        rcases hc with ⟨h1, h2, -⟩ | ⟨-, -, h3⟩
        · exact ⟨c, h1, h2⟩
        · simp [hq] at h3)
      (fun c ↦ by
        simp only [proj]
        rw [labelProjector_const_true, Matrix.one_mul]
        exact (l2_opNorm_cell_enter_le U (cellEvent c) (cellLabel c) inputs).trans (hcell c))
      fun x _ ↦ hmult x
    simp only [proj] at h
    rwa [labelProjector_const_true, Matrix.one_mul] at h
  · -- Leaving: entering for `Uᴴ`.
    have h := l2_opNorm_enter_le (inputs := fun _ ↦ true) Uᴴ inputs event cellEvent cellLabel
      bound htotal hsub
      (fun c x x' hU ↦ (hlabel c x' x fun h0 ↦ hU (by simp [conjTranspose_apply, h0])).symm)
      (fun x x' hU hq hq' _ ↦ by
        have hU' : U x x' ≠ 0 := fun h0 ↦ hU (by simp [conjTranspose_apply, h0])
        obtain ⟨c, hc⟩ := hcover x' x hU' (by rw [hq, hq']; decide)
        rcases hc with ⟨-, -, h3⟩ | ⟨h1, h2, -⟩
        · simp [hq] at h3
        · exact ⟨c, h1, h2⟩)
      (fun c ↦ by
        simp only [proj]
        rw [labelProjector_const_true, Matrix.mul_one]
        exact (l2_opNorm_cell_leave_le U (cellEvent c) (cellLabel c) inputs (hlabel c)).trans
          (hcell c))
      (fun x _ ↦ hmult x)
    simp only [proj] at h
    rwa [labelProjector_const_true, Matrix.mul_one] at h

end union

/-! ## Products of rounds -/

section prod

variable {Index : Type*} [Fintype Index] [DecidableEq Index]

/-- The product of the calls of a round, slot `0` first. -/
def roundProduct : {width : ℕ} → (Fin width → Matrix Index Index ℂ) → Matrix Index Index ℂ
  | 0, _ => 1
  | _ + 1, V => roundProduct (fun i ↦ V i.succ) * V 0

theorem roundProduct_zero (V : Fin 0 → Matrix Index Index ℂ) : roundProduct V = 1 :=
  rfl

theorem roundProduct_succ {width : ℕ} (V : Fin (width + 1) → Matrix Index Index ℂ) :
    roundProduct V = roundProduct (fun i ↦ V i.succ) * V 0 :=
  rfl

omit [Fintype Index] in
/-- Matrices whose nonzero entries keep a label. -/
def PreservesLabel {Label : Type*} (labelling : Index → Label) (M : Matrix Index Index ℂ) : Prop :=
  ∀ x x', M x' x ≠ 0 → labelling x' = labelling x

omit [DecidableEq Index] in
theorem PreservesLabel.mul {Label : Type*} {labelling : Index → Label}
    {M M' : Matrix Index Index ℂ} (h : PreservesLabel labelling M)
    (h' : PreservesLabel labelling M') : PreservesLabel labelling (M * M') := fun x x' hx ↦ by
  rw [Matrix.mul_apply] at hx
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact (h y x' (left_ne_zero_of_mul hy)).trans (h' x y (right_ne_zero_of_mul hy))

omit [Fintype Index] in
theorem preservesLabel_one {Label : Type*} (labelling : Index → Label) :
    PreservesLabel labelling (1 : Matrix Index Index ℂ) := fun x x' h ↦ by
  rw [Matrix.one_apply] at h
  split_ifs at h with hx
  · rw [hx]
  · exact absurd rfl h

omit [Fintype Index] in
theorem preservesLabel_basisMatrix {Label : Type*} (labelling : Index → Label) (f : Index → Index)
    (hf : ∀ x, labelling (f x) = labelling x) : PreservesLabel labelling (basisMatrix f) :=
  fun x x' h ↦ by
  rw [basisMatrix_apply] at h
  split_ifs at h with hx
  · rw [hx, hf]
  · exact absurd rfl h

/-- A label preserved by every call is preserved by the round. -/
theorem PreservesLabel.roundProduct {Label : Type*} {labelling : Index → Label} :
    ∀ {width : ℕ} {V : Fin width → Matrix Index Index ℂ}, (∀ i, PreservesLabel labelling (V i)) →
      PreservesLabel labelling (roundProduct V)
  | 0, _, _ => preservesLabel_one labelling
  | _ + 1, _, hV => (PreservesLabel.roundProduct fun i ↦ hV i.succ).mul (hV 0)

/-- A projector of a preserved label commutes. -/
theorem PreservesLabel.labelProjector_mul_comm {labelling : Index → Bool}
    {M : Matrix Index Index ℂ} (h : PreservesLabel labelling M) (label : Bool) :
    labelProjector labelling label * M = M * labelProjector labelling label :=
  labelProjector_mul_comm_of_preserves M labelling label h

/-- Conjugating every call by an involution conjugates the round. -/
theorem roundProduct_conj (C : Matrix Index Index ℂ) (hC : C * C = 1) :
    ∀ {width : ℕ} (B : Fin width → Matrix Index Index ℂ),
      roundProduct (fun i ↦ C * B i * C) = C * roundProduct B * C
  | 0, _ => by simp [roundProduct_zero, hC]
  | _ + 1, B => by
      rw [roundProduct_succ, roundProduct_succ, roundProduct_conj C hC (fun i ↦ B i.succ)]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc C C (B 0 * C), hC, Matrix.one_mul]

/-- A round of contractions is a contraction. -/
theorem l2_opNorm_roundProduct_le_one :
    ∀ {width : ℕ} {V : Fin width → Matrix Index Index ℂ}, (∀ i, ‖V i‖ ≤ 1) →
      ‖roundProduct V‖ ≤ 1
  | 0, _, _ => Matrix.l2_opNorm_one_le
  | _ + 1, _, hV => (l2_opNorm_mul _ _).trans ((mul_le_mul (l2_opNorm_roundProduct_le_one
      fun i ↦ hV i.succ) (hV 0) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

end prod

/-! ## Calls on one slot of a round -/

section slot

variable {width : ℕ} {Slot Register : Type} [Fintype Slot] [DecidableEq Slot] [Fintype Register]
  [DecidableEq Register]

/-- Splitting the round register into the slot `slot` with the runtime register, and the other
slots. -/
def slotEquiv (slot : Fin width) :
    (Fin width → Slot) × Register ≃ (Slot × Register) × ({i // i ≠ slot} → Slot) where
  toFun x := ((x.1 slot, x.2), fun i ↦ x.1 i)
  invFun y := (fun i ↦ if h : i = slot then y.1.1 else y.2 ⟨i, h⟩, y.1.2)
  left_inv x := Prod.ext (funext fun i ↦ by
    by_cases h : i = slot
    · subst h
      simp
    · simp [h]) rfl
  right_inv y := by
    obtain ⟨⟨s, d⟩, r⟩ := y
    refine Prod.ext (by simp) (funext fun i ↦ ?_)
    simp [i.2]

/-- An operator on the slot `slot` and the runtime register, the identity on the other slots. -/
noncomputable def slotLift (slot : Fin width) (M : Matrix (Slot × Register) (Slot × Register) ℂ) :
    Matrix ((Fin width → Slot) × Register) ((Fin width → Slot) × Register) ℂ :=
  onFactor (slotEquiv slot) M

omit [Fintype Slot] [Fintype Register] [DecidableEq Register] in
theorem slotLift_apply (slot : Fin width) (M : Matrix (Slot × Register) (Slot × Register) ℂ)
    (x' x : (Fin width → Slot) × Register) :
    slotLift slot M x' x =
      if (fun i : {i // i ≠ slot} ↦ x'.1 i) = (fun i : {i // i ≠ slot} ↦ x.1 i) then
        M (x'.1 slot, x'.2) (x.1 slot, x.2)
        else 0 := by
  rw [slotLift, onFactor_apply]
  rfl

omit [DecidableEq Register] in
theorem slotLift_mul (slot : Fin width) (M M' : Matrix (Slot × Register) (Slot × Register) ℂ) :
    slotLift slot (M * M') = slotLift slot M * slotLift slot M' :=
  onFactor_mul _ M M'

omit [Fintype Slot] [Fintype Register] [DecidableEq Register] in
theorem slotLift_sub (slot : Fin width) (M M' : Matrix (Slot × Register) (Slot × Register) ℂ) :
    slotLift slot (M - M') = slotLift slot M - slotLift slot M' := by
  ext x' x
  simp only [slotLift_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem l2_opNorm_slotLift_le (slot : Fin width)
    (M : Matrix (Slot × Register) (Slot × Register) ℂ) : ‖slotLift slot M‖ ≤ ‖M‖ := by
  rw [slotLift, onFactor, reindex_apply, Equiv.symm_symm, Matrix.l2_opNorm_submatrix_equiv]
  exact Matrix.l2_opNorm_kronecker_one_le M

omit [Fintype Slot] [Fintype Register] [DecidableEq Register] in
/-- An operator on the runtime register alone stays one. -/
theorem slotLift_one_kronecker (slot : Fin width) (C : Matrix Register Register ℂ) :
    slotLift slot ((1 : Matrix Slot Slot ℂ) ⊗ₖ C) =
      (1 : Matrix (Fin width → Slot) (Fin width → Slot) ℂ) ⊗ₖ C := by
  ext ⟨a', s'⟩ ⟨a, s⟩
  rw [slotLift_apply, kroneckerMap_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases ha : a' = a
  · subst ha
    simp
  · have hne : ¬((fun i : {i // i ≠ slot} ↦ a' i) = (fun i : {i // i ≠ slot} ↦ a i) ∧
        a' slot = a slot) :=
      fun h ↦ ha (funext fun i ↦ by
        by_cases hi : i = slot
        · subst hi
          exact h.2
        · exact congrFun h.1 (⟨i, hi⟩ : {i // i ≠ slot}))
    simp only [ha, ↓reduceIte, zero_mul]
    split_ifs with h1 h2
    · exact absurd (And.intro h1 h2) hne
    · simp
    · rfl

omit [Fintype Slot] [Fintype Register] in
/-- A label of the runtime register stays one. -/
theorem slotLift_labelProjector (slot : Fin width) (labelling : Register → Bool) (label : Bool) :
    slotLift slot (labelProjector (fun p : Slot × Register ↦ labelling p.2) label) =
      labelProjector (fun x : (Fin width → Slot) × Register ↦ labelling x.2) label := by
  rw [← one_kronecker_labelProjector, slotLift_one_kronecker, one_kronecker_labelProjector]

end slot

/-! ## Two ring identities -/

section ring

variable {R : Type*} [Ring R]

/-- Conjugating a commutator by an invertible element commuting with the projectors. -/
theorem conj_commutator_eq {G U Sh Sh' P : R} (h1 : Sh' * Sh = 1) (hG : Sh' * G = G * Sh')
    (hP : P * Sh = Sh * P) :
    Sh' * ((G * (Sh * U * Sh') - Sh * U * Sh' * G) * P) * Sh = (G * U - U * G) * P := by
  rw [sub_mul, mul_sub, sub_mul, sub_mul]
  congr 1
  · rw [show Sh' * (G * (Sh * U * Sh') * P) * Sh = Sh' * G * Sh * U * Sh' * (P * Sh) by
      simp only [mul_assoc], hG, hP,
      show G * Sh' * Sh * U * Sh' * (Sh * P) = G * (Sh' * Sh) * U * (Sh' * Sh) * P by
        simp only [mul_assoc], h1, mul_one, mul_one]
  · rw [show Sh' * (Sh * U * Sh' * G * P) * Sh = Sh' * Sh * U * (Sh' * G) * (P * Sh) by
      simp only [mul_assoc], hG, hP,
      show Sh' * Sh * U * (G * Sh') * (Sh * P) = Sh' * Sh * U * G * (Sh' * Sh) * P by
        simp only [mul_assoc], h1, one_mul, mul_one]

/-- A commutator through an operator that agrees with `E V` on a projector. -/
theorem commutator_mul_eq_of_mul_eq {G U E V H L : R} (hU : U * H = E * V * H)
    (hGE : G * E = E * G) (hGH : H * G = G * H) (hHL : H * L = L * H) :
    (G * U - U * G) * (H * L) = E * ((G * V - V * G) * L) * H := by
  simp only [sub_mul, mul_sub]
  congr 1
  · rw [show G * U * (H * L) = G * (U * H) * L by simp only [mul_assoc], hU,
      show G * (E * V * H) * L = G * E * V * (H * L) by simp only [mul_assoc], hGE, hHL]
    simp only [mul_assoc]
  · rw [show U * G * (H * L) = U * (H * G) * L by rw [hGH]; simp only [mul_assoc],
      show U * (H * G) * L = U * H * G * L by simp only [mul_assoc], hU,
      show E * V * H * G * L = E * V * (H * G) * L by simp only [mul_assoc], hGH,
      show E * V * (G * H) * L = E * V * G * (H * L) by simp only [mul_assoc], hHL]
    simp only [mul_assoc]

end ring

/-! ## Rounds of one oracle port -/

section port

variable {width : ℕ} {Cell Value Register : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value]
  [DecidableEq Value] [AddCommGroup Value] [Fintype Register] [DecidableEq Register]

/-- Adding the read values `read s` at the queried cells into the slots selected by
`selection`. -/
def addReads (read : Register → Cell → Value)
    (selection : Fin width → (Fin width → Cell × Value) → Bool)
    (x : (Fin width → Cell × Value) × Register) : (Fin width → Cell × Value) × Register :=
  (fun i ↦ if selection i x.1 then ((x.1 i).1, (x.1 i).2 + read x.2 (x.1 i).1) else x.1 i, x.2)

/-- A slot selection reading only the queried cells. -/
def CellsOnly (selection : Fin width → (Fin width → Cell × Value) → Bool) : Prop :=
  ∀ i a a', (∀ j, (a j).1 = (a' j).1) → selection i a = selection i a'

/-- The queried cells of a basis state of the round register. -/
def queriedCells (x : (Fin width → Cell × Value) × Register) : Fin width → Cell :=
  fun i ↦ (x.1 i).1

omit [Fintype Cell] [DecidableEq Cell] [Fintype Value] [DecidableEq Value] [Fintype Register]
  [DecidableEq Register] in
theorem queriedCells_addReads (read : Register → Cell → Value)
    (selection : Fin width → (Fin width → Cell × Value) → Bool)
    (x : (Fin width → Cell × Value) × Register) :
    queriedCells (addReads read selection x) = queriedCells x := by
  funext i
  simp only [queriedCells, addReads]
  split_ifs <;> rfl

omit [Fintype Cell] [DecidableEq Cell] [Fintype Value] [DecidableEq Value] [Fintype Register]
  [DecidableEq Register] in
theorem addReads_comp (read : Register → Cell → Value)
    {selection selection' : Fin width → (Fin width → Cell × Value) → Bool}
    (hsel : CellsOnly selection)
    (hdisjoint : ∀ i a, selection i a = true → selection' i a = false) :
    addReads read selection ∘ addReads read selection' =
      addReads read (fun i a ↦ selection i a || selection' i a) := by
  funext x
  refine Prod.ext (funext fun i ↦ ?_) rfl
  have hc : selection i (addReads read selection' x).1 = selection i x.1 :=
    hsel i _ _ fun j ↦ congrFun (queriedCells_addReads read selection' x) j
  change (if selection i (addReads read selection' x).1 then _ else _) = _
  rw [hc]
  simp only [addReads]
  by_cases h1 : selection i x.1 = true
  · have h2 := hdisjoint i x.1 h1
    simp [h1, h2]
  · by_cases h2 : selection' i x.1 = true <;> simp [h1, h2]

omit [Fintype Cell] [DecidableEq Cell] [Fintype Value] [DecidableEq Value] [Fintype Register]
  [DecidableEq Register] in
theorem addReads_injective (read : Register → Cell → Value)
    {selection : Fin width → (Fin width → Cell × Value) → Bool} (hsel : CellsOnly selection) :
    Function.Injective (addReads read selection) := by
  intro x x' h
  have h2 : x.2 = x'.2 := by
    have h' := congrArg Prod.snd h
    exact h'
  have hc : queriedCells x = queriedCells x' := by
    rw [← queriedCells_addReads read selection x, h, queriedCells_addReads]
  refine Prod.ext (funext fun i ↦ ?_) h2
  have hi := congrFun (congrArg Prod.fst h) i
  have hsi : selection i x.1 = selection i x'.1 := hsel i _ _ fun j ↦ congrFun hc j
  have hci : (x.1 i).1 = (x'.1 i).1 := congrFun hc i
  simp only [addReads, hsi, h2] at hi
  split_ifs at hi
  · refine Prod.ext hci ?_
    have h' := congrArg Prod.snd hi
    simp only [hci] at h'
    exact add_right_cancel h'
  · exact hi

omit [Fintype Cell] [DecidableEq Cell] [Fintype Value] [DecidableEq Value] [AddCommGroup Value]
  [Fintype Register] [DecidableEq Register] in
theorem cellsOnly_const (label : Bool) :
    CellsOnly (fun _ _ ↦ label : Fin width → (Fin width → Cell × Value) → Bool) :=
  fun _ _ _ _ ↦ rfl

/-- The calls of a round on the slots `enumeration t`, as one basis map. -/
theorem roundProduct_basisMatrix_addReads (read : Register → Cell → Value)
    (selection : Fin width → (Fin width → Cell × Value) → Bool) (hsel : CellsOnly selection) :
    ∀ {count : ℕ} (enumeration : Fin count → Fin width), Function.Injective enumeration →
      roundProduct (fun t ↦ basisMatrix
        (addReads read (fun i a ↦ decide (i = enumeration t) && selection i a))) =
        basisMatrix (addReads read (fun i a ↦ decide (∃ t, enumeration t = i) && selection i a))
  | 0, enumeration, _ => by
      rw [roundProduct_zero]
      have h : addReads read (fun i a ↦ decide (∃ t, enumeration t = i) && selection i a) =
          id := by
        funext x
        refine Prod.ext (funext fun i ↦ ?_) rfl
        simp [addReads]
      rw [h, basisMatrix_id]
  | count + 1, enumeration, henum => by
      rw [roundProduct_succ, roundProduct_basisMatrix_addReads read selection hsel
        (fun t ↦ enumeration t.succ) (henum.comp (Fin.succ_injective _)), ← basisMatrix_comp,
        addReads_comp read (fun i a a' h ↦ by simp [hsel i a a' h]) (fun i a h ↦ by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨t, ht⟩, -⟩ := h
          have hne : enumeration t.succ ≠ enumeration 0 :=
            fun he ↦ Fin.succ_ne_zero t (henum he)
          simp [← ht, hne])]
      congr 2
      funext i a
      by_cases h0 : i = enumeration 0
      · subst h0
        cases selection (enumeration 0) a <;> simp
      · have h0' : enumeration 0 ≠ i := Ne.symm h0
        cases selection i a <;> simp [Fin.exists_fin_succ, h0, h0']

/-- The oracle port: the table oracle of `read` conjugated by `C` on the runtime register. -/
noncomputable def conjugatedTableOracle (read : Register → Cell → Value)
    (C : Matrix Register Register ℂ) :
    Matrix ((Cell × Value) × Register) ((Cell × Value) × Register) ℂ :=
  ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) * tableOracle read *
    ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C)

/-- A basis map of the round register conjugated by `C` on the runtime register. -/
noncomputable def conjugatedBasisMatrix (C : Matrix Register Register ℂ)
    (f : (Fin width → Cell × Value) × Register → (Fin width → Cell × Value) × Register) :
    Matrix ((Fin width → Cell × Value) × Register) ((Fin width → Cell × Value) × Register) ℂ :=
  ((1 : Matrix (Fin width → Cell × Value) (Fin width → Cell × Value) ℂ) ⊗ₖ C) * basisMatrix f *
    ((1 : Matrix (Fin width → Cell × Value) (Fin width → Cell × Value) ℂ) ⊗ₖ C)

omit [Fintype Cell] [Fintype Value] [Fintype Register] in
theorem slotLift_tableOracle (read : Register → Cell → Value) (slot : Fin width) :
    slotLift slot (tableOracle read) =
      basisMatrix (addReads read (fun i _ ↦ decide (i = slot))) := by
  rw [slotLift, tableOracle, onFactor_basisMatrix]
  congr 1
  funext x
  refine Prod.ext (funext fun i ↦ ?_) rfl
  by_cases hi : i = slot
  · subst hi
    simp [slotEquiv, addReads, oracleEquiv_apply]
  · simp [slotEquiv, addReads, hi]

theorem slotLift_conjugatedTableOracle (read : Register → Cell → Value)
    (C : Matrix Register Register ℂ) (slot : Fin width) :
    slotLift slot (conjugatedTableOracle read C) =
      conjugatedBasisMatrix C (addReads read (fun i _ ↦ decide (i = slot))) := by
  rw [conjugatedTableOracle, slotLift_mul, slotLift_mul, slotLift_one_kronecker,
    slotLift_tableOracle, conjugatedBasisMatrix]

variable {C : Matrix Register Register ℂ}

omit [AddCommGroup Value] in
theorem one_kronecker_mul_self (hC : C * C = 1) :
    ((1 : Matrix (Fin width → Cell × Value) (Fin width → Cell × Value) ℂ) ⊗ₖ C) *
      ((1 : Matrix (Fin width → Cell × Value) (Fin width → Cell × Value) ℂ) ⊗ₖ C) = 1 := by
  rw [← mul_kronecker_mul, Matrix.one_mul, hC, one_kronecker_one]

omit [AddCommGroup Value] in
theorem conjugatedBasisMatrix_comp (hC : C * C = 1)
    (f g : (Fin width → Cell × Value) × Register → (Fin width → Cell × Value) × Register) :
    conjugatedBasisMatrix C (f ∘ g) = conjugatedBasisMatrix C f * conjugatedBasisMatrix C g := by
  rw [conjugatedBasisMatrix, conjugatedBasisMatrix, conjugatedBasisMatrix, basisMatrix_comp]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (Fin width → Cell × Value) (Fin width → Cell × Value) ℂ) ⊗ₖ C)
    ((1 : Matrix (Fin width → Cell × Value) (Fin width → Cell × Value) ℂ) ⊗ₖ C),
    one_kronecker_mul_self hC, Matrix.one_mul]

omit [AddCommGroup Value] in
theorem conjugatedBasisMatrix_id (hC : C * C = 1) :
    conjugatedBasisMatrix C (id : (Fin width → Cell × Value) × Register → _) = 1 := by
  rw [conjugatedBasisMatrix, basisMatrix_id, Matrix.mul_one, one_kronecker_mul_self hC]

omit [Fintype Cell] [Fintype Value] [Fintype Register] [DecidableEq Register]
  [AddCommGroup Value] in
/-- An operator on the runtime register keeps the slots. -/
theorem preservesLabel_one_kronecker {Label : Type*} (φ : (Fin width → Cell × Value) → Label) :
    PreservesLabel (fun x : (Fin width → Cell × Value) × Register ↦ φ x.1)
      ((1 : Matrix (Fin width → Cell × Value) (Fin width → Cell × Value) ℂ) ⊗ₖ C) :=
  fun x x' h ↦ by
  obtain ⟨a, s⟩ := x
  obtain ⟨a', s'⟩ := x'
  rw [(one_kronecker_ne_zero h).1]

omit [AddCommGroup Value] in
/-- A basis map agreeing with another on a label of the slots, conjugated. -/
theorem conjugatedBasisMatrix_mul_labelProjector
    (f g : (Fin width → Cell × Value) × Register → (Fin width → Cell × Value) × Register)
    (labelling : (Fin width → Cell × Value) → Bool)
    (h : ∀ x, labelling x.1 = true → f x = g x) :
    conjugatedBasisMatrix C f *
        labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ labelling x.1) true =
      conjugatedBasisMatrix C g *
        labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ labelling x.1) true := by
  have hc := (preservesLabel_one_kronecker (Register := Register) (C := C)
    labelling).labelProjector_mul_comm true
  have hb : basisMatrix f *
      labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ labelling x.1) true =
      basisMatrix g *
        labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ labelling x.1) true := by
    ext x' x
    simp only [labelProjector, mul_diagonal, basisMatrix_apply]
    by_cases hx : labelling x.1 = true
    · rw [h x hx]
    · simp [hx]
  rw [conjugatedBasisMatrix, conjugatedBasisMatrix, Matrix.mul_assoc _ _ (labelProjector _ true),
    ← hc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (basisMatrix f), hb, ← Matrix.mul_assoc,
    Matrix.mul_assoc, hc, ← Matrix.mul_assoc]

omit [DecidableEq Register] in
theorem entry_eq_of_mul_labelProjector_eq {Index : Type*} [Fintype Index] [DecidableEq Index]
    {M M' : Matrix Index Index ℂ} {labelling : Index → Bool}
    (h : M * labelProjector labelling true = M' * labelProjector labelling true)
    {x x' : Index} (hx : labelling x = true) : M x' x = M' x' x := by
  have := congrFun (congrFun h x') x
  simpa [labelProjector, mul_diagonal, hx] using this

omit [AddCommGroup Value] in
theorem l2_opNorm_one_kronecker_le_one (hC : C * C = 1) (hCh : Cᴴ = C) :
    ‖(1 : Matrix (Fin width → Cell × Value) (Fin width → Cell × Value) ℂ) ⊗ₖ C‖ ≤ 1 :=
  Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self (by
    rw [conjTranspose_kronecker, conjTranspose_one, hCh, one_kronecker_mul_self hC])

omit [DecidableEq Register] in
theorem l2_opNorm_basisMatrix_le_one {Index : Type*} [Fintype Index] [DecidableEq Index]
    {f : Index → Index} (hf : Function.Injective f) : ‖basisMatrix f‖ ≤ 1 :=
  Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self (conjTranspose_basisMatrix_mul_self hf)

omit [AddCommGroup Value] in
theorem l2_opNorm_conjugatedBasisMatrix_le_one (hC : C * C = 1) (hCh : Cᴴ = C)
    {f : (Fin width → Cell × Value) × Register → (Fin width → Cell × Value) × Register}
    (hf : Function.Injective f) : ‖conjugatedBasisMatrix C f‖ ≤ 1 := by
  have h1 := l2_opNorm_one_kronecker_le_one (width := width) (Cell := Cell) (Value := Value) hC hCh
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul ((l2_opNorm_mul _ _).trans ?_) h1 (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)
  exact (mul_le_mul h1 (l2_opNorm_basisMatrix_le_one hf) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

/-- The round of a port as one conjugated basis map. -/
theorem roundProduct_conjugatedTableOracle (read : Register → Cell → Value) (hC : C * C = 1) :
    roundProduct (fun slot : Fin width ↦ slotLift slot (conjugatedTableOracle read C)) =
      conjugatedBasisMatrix C (addReads read (fun _ _ ↦ true)) := by
  simp only [slotLift_conjugatedTableOracle, conjugatedBasisMatrix]
  rw [roundProduct_conj _ (one_kronecker_mul_self hC)]
  have h := roundProduct_basisMatrix_addReads read (fun _ _ ↦ true) (cellsOnly_const true)
    (id : Fin width → Fin width) Function.injective_id
  simp only [id, Bool.and_true] at h
  have he : (fun i a ↦ decide (∃ t, t = i)) =
      (fun _ _ ↦ true : Fin width → (Fin width → Cell × Value) → Bool) := by
    funext i a
    simp
  rw [h, he]

/-- A round, and its pieces, keep the queried cells. -/
theorem preservesLabel_conjugatedBasisMatrix_queriedCells (read : Register → Cell → Value)
    (selection : Fin width → (Fin width → Cell × Value) → Bool) :
    PreservesLabel (queriedCells (Register := Register))
      (conjugatedBasisMatrix C (addReads read selection)) :=
  ((preservesLabel_one_kronecker (C := C) fun a i ↦ (a i).1).mul
    (preservesLabel_basisMatrix _ _ (queriedCells_addReads read selection))).mul
    (preservesLabel_one_kronecker (C := C) fun a i ↦ (a i).1)

/-- The calls of a round on the slots of cells other than `cell` keep every label `labelling`
that the port keeps on queries of other cells. -/
theorem preservesLabel_conjugatedBasisMatrix_addReads_ne (read : Register → Cell → Value)
    (hC : C * C = 1) (cell : Cell) (labelling : Register → Bool)
    (hpres : ∀ p p' : (Cell × Value) × Register, conjugatedTableOracle read C p' p ≠ 0 →
      p.1.1 ≠ cell → labelling p'.2 = labelling p.2) :
    PreservesLabel (fun x : (Fin width → Cell × Value) × Register ↦ labelling x.2)
      (conjugatedBasisMatrix C (addReads read (fun i a ↦ decide ((a i).1 ≠ cell)))) := by
  have hsel : CellsOnly
      (fun i a ↦ decide ((a i).1 ≠ cell) : Fin width → (Fin width → Cell × Value) → Bool) :=
    fun i a a' h ↦ by simp [h i]
  have h := roundProduct_basisMatrix_addReads read _ hsel (id : Fin width → Fin width)
    Function.injective_id
  have he : addReads read (fun i a ↦ decide (∃ t, id t = i) && decide ((a i).1 ≠ cell)) =
      addReads read
        (fun i a ↦ decide ((a i).1 ≠ cell) : Fin width → (Fin width → Cell × Value) → Bool) := by
    congr 1
    funext i a
    simp
  rw [he] at h
  rw [conjugatedBasisMatrix, ← h, ← roundProduct_conj _ (one_kronecker_mul_self hC)]
  refine PreservesLabel.roundProduct fun slot x x' hx ↦ ?_
  change conjugatedBasisMatrix C
    (addReads read (fun i a ↦ decide (i = id slot) && decide ((a i).1 ≠ cell))) x' x ≠ 0 at hx
  by_cases hslot : (x.1 slot).1 ≠ cell
  · have hag := conjugatedBasisMatrix_mul_labelProjector (C := C)
      (addReads read (fun i a ↦ decide (i = id slot) && decide ((a i).1 ≠ cell)))
      (addReads read (fun i _ ↦ decide (i = slot))) (fun a ↦ decide ((a slot).1 ≠ cell))
      fun y hy ↦ by
        refine Prod.ext (funext fun i ↦ ?_) rfl
        by_cases hi : i = slot
        · subst hi
          simp only [decide_eq_true_eq] at hy
          simp [addReads, hy]
        · simp [addReads, hi]
    rw [entry_eq_of_mul_labelProjector_eq hag (by simpa using hslot),
      ← slotLift_conjugatedTableOracle, slotLift_apply] at hx
    split_ifs at hx
    · exact hpres (x.1 slot, x.2) (x'.1 slot, x'.2) hx hslot
    · exact absurd rfl hx
  · have hag := conjugatedBasisMatrix_mul_labelProjector (C := C)
      (addReads read (fun i a ↦ decide (i = id slot) && decide ((a i).1 ≠ cell))) id
      (fun a ↦ decide ((a slot).1 = cell)) fun y hy ↦ by
        refine Prod.ext (funext fun i ↦ ?_) rfl
        by_cases hi : i = slot
        · subst hi
          simp only [decide_eq_true_eq] at hy
          simp [addReads, hy]
        · simp [addReads, hi]
    rw [entry_eq_of_mul_labelProjector_eq hag (by simpa using hslot), conjugatedBasisMatrix_id hC,
      Matrix.one_apply] at hx
    split_ifs at hx with hxx
    · rw [hxx]
    · exact absurd rfl hx

/-! ### The shear -/

/-- Subtract the response of the slot `slot` from the other slots querying `cell`. -/
def shearSubtract (slot : Fin width) (cell : Cell) (a : Fin width → Cell × Value) :
    Fin width → Cell × Value :=
  fun i ↦ if i ≠ slot ∧ (a i).1 = cell then ((a i).1, (a i).2 - (a slot).2) else a i

/-- Add the response of the slot `slot` to the other slots querying `cell`. -/
def shearAdd (slot : Fin width) (cell : Cell) (a : Fin width → Cell × Value) :
    Fin width → Cell × Value :=
  fun i ↦ if i ≠ slot ∧ (a i).1 = cell then ((a i).1, (a i).2 + (a slot).2) else a i

omit [Fintype Cell] [Fintype Value] [DecidableEq Value] in
theorem shearSubtract_fst (slot : Fin width) (cell : Cell) (a : Fin width → Cell × Value)
    (i : Fin width) : (shearSubtract slot cell a i).1 = (a i).1 := by
  unfold shearSubtract
  split_ifs <;> rfl

omit [Fintype Cell] [Fintype Value] [DecidableEq Value] in
theorem shearAdd_fst (slot : Fin width) (cell : Cell) (a : Fin width → Cell × Value)
    (i : Fin width) : (shearAdd slot cell a i).1 = (a i).1 := by
  unfold shearAdd
  split_ifs <;> rfl

omit [Fintype Cell] [Fintype Value] [DecidableEq Value] in
theorem shearSubtract_self (slot : Fin width) (cell : Cell) (a : Fin width → Cell × Value) :
    shearSubtract slot cell a slot = a slot := by
  simp [shearSubtract]

omit [Fintype Cell] [Fintype Value] [DecidableEq Value] in
theorem shearAdd_self (slot : Fin width) (cell : Cell) (a : Fin width → Cell × Value) :
    shearAdd slot cell a slot = a slot := by
  simp [shearAdd]

omit [Fintype Cell] [Fintype Value] [DecidableEq Value] in
theorem shearSubtract_shearAdd (slot : Fin width) (cell : Cell) (a : Fin width → Cell × Value) :
    shearSubtract slot cell (shearAdd slot cell a) = a := by
  funext i
  unfold shearSubtract
  rw [shearAdd_self, shearAdd_fst]
  unfold shearAdd
  split_ifs <;> simp

omit [Fintype Cell] [Fintype Value] [DecidableEq Value] in
theorem shearAdd_shearSubtract (slot : Fin width) (cell : Cell) (a : Fin width → Cell × Value) :
    shearAdd slot cell (shearSubtract slot cell a) = a := by
  funext i
  unfold shearAdd
  rw [shearSubtract_self, shearSubtract_fst]
  unfold shearSubtract
  split_ifs <;> simp

omit [Fintype Cell] [Fintype Value] [DecidableEq Value] [Fintype Register]
  [DecidableEq Register] in
/-- **The shear merges the slots of one cell.** Conjugated by the shear of the slot `slot`
querying `cell`, the round adds into `slot` and into the slots of the other cells only. -/
theorem shear_addReads_eq (read : Register → Cell → Value) (slot : Fin width) (cell : Cell)
    (x : (Fin width → Cell × Value) × Register) (hx : (x.1 slot).1 = cell) :
    Prod.map (shearSubtract slot cell) id
        (addReads read (fun _ _ ↦ true) (Prod.map (shearAdd slot cell) id x)) =
      (addReads read (fun i a ↦ decide ((a i).1 ≠ cell)) ∘
        addReads read (fun i _ ↦ decide (i = slot))) x := by
  obtain ⟨a, s⟩ := x
  simp only at hx
  refine Prod.ext (funext fun i ↦ ?_) rfl
  by_cases hislot : i = slot
  · subst hislot
    simp [shearSubtract, shearAdd, addReads, hx]
  · by_cases hc : (a i).1 = cell
    · simp [shearSubtract, shearAdd, addReads, hislot, hc, hx]
      exact Prod.ext hc.symm rfl
    · simp [shearSubtract, shearAdd, addReads, hislot, hc]

/-- The shear as a basis map of the round register. -/
noncomputable def shearMatrix (slot : Fin width) (cell : Cell) (add : Bool) :
    Matrix ((Fin width → Cell × Value) × Register) ((Fin width → Cell × Value) × Register) ℂ :=
  basisMatrix (Prod.map (if add then shearAdd slot cell else shearSubtract slot cell) id)

omit [AddCommGroup Value] in
theorem conjugatedBasisMatrix_prodMap (hC : C * C = 1)
    (f : (Fin width → Cell × Value) → (Fin width → Cell × Value)) :
    conjugatedBasisMatrix C (Prod.map f id : (Fin width → Cell × Value) × Register → _) =
      basisMatrix (Prod.map f id) := by
  rw [conjugatedBasisMatrix, ← basisMatrix_kronecker_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, hC]

omit [Fintype Cell] [Fintype Value] [Fintype Register] [AddCommGroup Value] in
theorem preservesLabel_basisMatrix_prodMap {Label : Type*} (labelling : Register → Label)
    (f : (Fin width → Cell × Value) → (Fin width → Cell × Value)) :
    PreservesLabel (fun x : (Fin width → Cell × Value) × Register ↦ labelling x.2)
      (basisMatrix (Prod.map f id)) :=
  preservesLabel_basisMatrix _ _ fun _ ↦ rfl

omit [Fintype Cell] [Fintype Value] [Fintype Register] in
theorem preservesLabel_shearMatrix_queriedCells (slot : Fin width) (cell : Cell) (add : Bool) :
    PreservesLabel (queriedCells (Register := Register))
      (shearMatrix (Register := Register) (Value := Value) slot cell add) := by
  refine preservesLabel_basisMatrix _ _ fun x ↦ funext fun i ↦ ?_
  cases add
  · exact shearSubtract_fst slot cell x.1 i
  · exact shearAdd_fst slot cell x.1 i

theorem shearMatrix_mul_shearMatrix (slot : Fin width) (cell : Cell) (add : Bool) :
    shearMatrix (Register := Register) (Value := Value) slot cell add *
      shearMatrix slot cell (!add) = 1 := by
  rw [shearMatrix, shearMatrix, ← basisMatrix_comp, Prod.map_comp_map]
  have h : (if add then shearAdd slot cell else shearSubtract slot cell) ∘
      (if (!add) then shearAdd slot cell else shearSubtract slot cell) =
        (id : (Fin width → Cell × Value) → _) := by
    funext a
    cases add
    · exact shearSubtract_shearAdd slot cell a
    · exact shearAdd_shearSubtract slot cell a
  rw [h, Function.id_comp, Prod.map_id, basisMatrix_id]

theorem l2_opNorm_shearMatrix_le_one (slot : Fin width) (cell : Cell) (add : Bool) :
    ‖shearMatrix (Register := Register) (Value := Value) slot cell add‖ ≤ 1 := by
  refine l2_opNorm_basisMatrix_le_one (Function.LeftInverse.injective
    (g := Prod.map (if (!add) then shearAdd slot cell else shearSubtract slot cell) id)
    fun x ↦ ?_)
  obtain ⟨a, s⟩ := x
  cases add
  · exact Prod.ext (shearAdd_shearSubtract slot cell a) rfl
  · exact Prod.ext (shearSubtract_shearAdd slot cell a) rfl

/-! ### One cell of the union -/

/-- **The commutator of a round with one cell event, on the states querying the cell at the slot
`slot`**, is at most that of a single call: by the shear, the slots of the cell act as `slot`
alone, and the other slots keep the cell event. -/
theorem l2_opNorm_commutator_cell_le (read : Register → Cell → Value) (hC : C * C = 1)
    (hCh : Cᴴ = C) (cellEvent inputs : Register → Bool) (slot : Fin width) (cell : Cell)
    (hE : PreservesLabel (fun x : (Fin width → Cell × Value) × Register ↦ cellEvent x.2)
      (conjugatedBasisMatrix C (addReads read (fun i a ↦ decide ((a i).1 ≠ cell)))))
    {bound : ℝ}
    (hcell : ‖(labelProjector (fun p : (Cell × Value) × Register ↦ cellEvent p.2) true *
        conjugatedTableOracle read C -
      conjugatedTableOracle read C *
        labelProjector (fun p : (Cell × Value) × Register ↦ cellEvent p.2) true) *
        labelProjector (fun p : (Cell × Value) × Register ↦ inputs p.2) true‖ ≤ bound) :
    ‖(labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ cellEvent x.2) true *
          roundProduct (fun j : Fin width ↦ slotLift j (conjugatedTableOracle read C)) -
        roundProduct (fun j : Fin width ↦ slotLift j (conjugatedTableOracle read C)) *
          labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ cellEvent x.2) true) *
      labelProjector
        (fun x : (Fin width → Cell × Value) × Register ↦ decide ((x.1 slot).1 = cell)) true *
        labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ inputs x.2) true‖ ≤
        bound := by
  set U := roundProduct (fun j : Fin width ↦ slotLift j (conjugatedTableOracle read C))
  set Sh := shearMatrix (Register := Register) (Value := Value) slot cell false
  set Sh' := shearMatrix (Register := Register) (Value := Value) slot cell true
  set H : Matrix ((Fin width → Cell × Value) × Register) ((Fin width → Cell × Value) × Register)
      ℂ :=
    labelProjector
      (fun x : (Fin width → Cell × Value) × Register ↦ decide ((x.1 slot).1 = cell)) true
  set E := conjugatedBasisMatrix C (addReads read (fun i a ↦ decide ((a i).1 ≠ cell)))
  set V := slotLift slot (conjugatedTableOracle read C)
  set G : Matrix ((Fin width → Cell × Value) × Register) ((Fin width → Cell × Value) × Register)
      ℂ :=
    labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ cellEvent x.2) true
  set L : Matrix ((Fin width → Cell × Value) × Register) ((Fin width → Cell × Value) × Register)
      ℂ :=
    labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ inputs x.2) true
  have hU : U = conjugatedBasisMatrix C (addReads read (fun _ _ ↦ true)) :=
    roundProduct_conjugatedTableOracle read hC
  have hSh : Sh = conjugatedBasisMatrix C (Prod.map (shearSubtract slot cell) id) :=
    (conjugatedBasisMatrix_prodMap hC _).symm
  have hSh' : Sh' = conjugatedBasisMatrix C (Prod.map (shearAdd slot cell) id) :=
    (conjugatedBasisMatrix_prodMap hC _).symm
  have hU' : Sh * U * Sh' * H = E * V * H := by
    have hag : conjugatedBasisMatrix C ((Prod.map (shearSubtract slot cell) id ∘
        addReads read (fun _ _ ↦ true)) ∘ Prod.map (shearAdd slot cell) id) * H =
        conjugatedBasisMatrix C (addReads read (fun i a ↦ decide ((a i).1 ≠ cell)) ∘
          addReads read (fun i _ ↦ decide (i = slot))) * H :=
      conjugatedBasisMatrix_mul_labelProjector _ _ (fun a ↦ decide ((a slot).1 = cell))
        fun x hx ↦ shear_addReads_eq read slot cell x (by simpa using hx)
    rw [hU, hSh, hSh', ← conjugatedBasisMatrix_comp hC, ← conjugatedBasisMatrix_comp hC, hag,
      conjugatedBasisMatrix_comp hC, ← slotLift_conjugatedTableOracle]
  have h1 : Sh' * Sh = 1 := shearMatrix_mul_shearMatrix slot cell true
  have hG : Sh' * G = G * Sh' :=
    ((preservesLabel_basisMatrix_prodMap cellEvent _).labelProjector_mul_comm true).symm
  have hHL : H * L = L * H := labelProjector_mul_comm _ _ _ _
  have hH : H * Sh = Sh * H :=
    labelProjector_mul_comm_of_preserves Sh _ true fun x x' h ↦ by
      have := preservesLabel_shearMatrix_queriedCells (Register := Register) slot cell false x x' h
      rw [show (x'.1 slot).1 = (x.1 slot).1 from congrFun this slot]
  have hLSh : L * Sh = Sh * L :=
    (preservesLabel_basisMatrix_prodMap inputs _).labelProjector_mul_comm true
  have hP : H * L * Sh = Sh * (H * L) := by
    rw [Matrix.mul_assoc, hLSh, ← Matrix.mul_assoc, hH, Matrix.mul_assoc]
  have hGE : G * E = E * G := hE.labelProjector_mul_comm true
  have hGH : H * G = G * H := labelProjector_mul_comm _ _ _ _
  have key := conj_commutator_eq (G := G) (U := U) h1 hG hP
  have key2 := commutator_mul_eq_of_mul_eq (G := G) (L := L) hU' hGE hGH hHL
  have hX : (G * V - V * G) * L =
      slotLift slot ((labelProjector (fun p : (Cell × Value) × Register ↦ cellEvent p.2) true *
          conjugatedTableOracle read C -
        conjugatedTableOracle read C *
          labelProjector (fun p : (Cell × Value) × Register ↦ cellEvent p.2) true) *
          labelProjector (fun p : (Cell × Value) × Register ↦ inputs p.2) true) := by
    rw [slotLift_mul, slotLift_sub, slotLift_mul, slotLift_mul, slotLift_labelProjector,
      slotLift_labelProjector]
  rw [Matrix.mul_assoc _ H, ← key, key2, hX]
  have hE1 : ‖E‖ ≤ 1 :=
    l2_opNorm_conjugatedBasisMatrix_le_one hC hCh (addReads_injective read fun i a a' h ↦ by
      simp [h i])
  calc _ ≤ ‖E * slotLift slot _ * H‖ :=
        l2_opNorm_sandwich_le (l2_opNorm_shearMatrix_le_one slot cell true)
          (l2_opNorm_shearMatrix_le_one slot cell false)
    _ ≤ ‖slotLift slot _‖ := l2_opNorm_sandwich_le hE1 (l2_opNorm_labelProjector_le_one _ _)
    _ ≤ _ := l2_opNorm_slotLift_le _ _
    _ ≤ bound := hcell

/-- **The parallel transition lemma.** Let the event `event` of the runtime register be the
union of the cell events `cellEvent c` (`cellEvent c ≤ event`), each kept by the port on queries
of other cells, and let a single call satisfy `‖[G c, O] Λ‖ ≤ √r` for every cell. Then a round of
`width` calls satisfies `‖[Q, U] Λ‖ ≤ √(width · r)`. -/
theorem l2_opNorm_commutator_roundProduct_le (read : Register → Cell → Value) (hC : C * C = 1)
    (hCh : Cᴴ = C) (event inputs : Register → Bool) (cellEvent : Cell → Register → Bool) {r : ℝ}
    (hr : 0 ≤ r) (hsub : ∀ c s, cellEvent c s = true → event s = true)
    (hunion : ∀ s, event s = true → ∃ c, cellEvent c s = true)
    (hpres : ∀ c (p p' : (Cell × Value) × Register), conjugatedTableOracle read C p' p ≠ 0 →
      p.1.1 ≠ c → cellEvent c p'.2 = cellEvent c p.2)
    (hcell : ∀ c, ‖(labelProjector (fun p : (Cell × Value) × Register ↦ cellEvent c p.2) true *
        conjugatedTableOracle read C -
      conjugatedTableOracle read C *
        labelProjector (fun p : (Cell × Value) × Register ↦ cellEvent c p.2) true) *
        labelProjector (fun p : (Cell × Value) × Register ↦ inputs p.2) true‖ ≤ √r) :
    ‖(labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ event x.2) true *
          roundProduct (fun j : Fin width ↦ slotLift j (conjugatedTableOracle read C)) -
        roundProduct (fun j : Fin width ↦ slotLift j (conjugatedTableOracle read C)) *
          labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ event x.2) true) *
      labelProjector (fun x : (Fin width → Cell × Value) × Register ↦ inputs x.2) true‖ ≤
      √(width * r) := by
  set U := roundProduct (fun j : Fin width ↦ slotLift j (conjugatedTableOracle read C))
  have hU : U = conjugatedBasisMatrix C (addReads read (fun _ _ ↦ true)) :=
    roundProduct_conjugatedTableOracle read hC
  have hcells : PreservesLabel (queriedCells (Register := Register)) U := by
    rw [hU]
    exact preservesLabel_conjugatedBasisMatrix_queriedCells read _
  have hE : ∀ c, PreservesLabel (fun x : (Fin width → Cell × Value) × Register ↦ cellEvent c x.2)
      (conjugatedBasisMatrix C (addReads read (fun i a ↦ decide ((a i).1 ≠ c)))) := fun c ↦
    preservesLabel_conjugatedBasisMatrix_addReads_ne read hC c (cellEvent c) (hpres c)
  have hUE : ∀ c (x x' : (Fin width → Cell × Value) × Register), (∀ k, (x.1 k).1 ≠ c) →
      U x' x = conjugatedBasisMatrix C (addReads read (fun i a ↦ decide ((a i).1 ≠ c))) x' x :=
    fun c x x' hx ↦ by
    rw [hU]
    refine entry_eq_of_mul_labelProjector_eq (conjugatedBasisMatrix_mul_labelProjector _ _
      (fun a ↦ decide (∀ k, (a k).1 ≠ c)) fun y hy ↦ ?_) (by simpa using hx)
    simp only [decide_eq_true_eq] at hy
    refine Prod.ext (funext fun i ↦ ?_) rfl
    simp [addReads, hy i]
  refine l2_opNorm_commutator_le_of_cover (CellIndex := Fin width × Cell) U (fun x ↦ event x.2)
    (fun x ↦ inputs x.2) (fun p x ↦ cellEvent p.2 x.2) (fun p x ↦ decide ((x.1 p.1).1 = p.2))
    (fun _ ↦ √r) (mul_nonneg (Nat.cast_nonneg width) hr) (fun p x h ↦ hsub p.2 x.2 h) ?_ ?_ ?_ ?_
  · intro p x x' h
    rw [show (x'.1 p.1).1 = (x.1 p.1).1 from congrFun (hcells x x' h) p.1]
  · intro x x' h hq
    have hcx : ∀ k, (x'.1 k).1 = (x.1 k).1 := fun k ↦ congrFun (hcells x x' h) k
    by_cases hq' : event x'.2 = true
    · obtain ⟨c, hc⟩ := hunion _ hq'
      by_cases hk : ∃ k, (x.1 k).1 = c
      · obtain ⟨k, hk⟩ := hk
        exact ⟨(k, c), Or.inl ⟨hc, by simp [hcx k, hk], hq'⟩⟩
      · have hk' : ∀ k, (x.1 k).1 ≠ c := fun k hk' ↦ hk ⟨k, hk'⟩
        have hE' : conjugatedBasisMatrix C (addReads read (fun i a ↦ decide ((a i).1 ≠ c)))
            x' x ≠ 0 := by
          rwa [hUE c x x' hk'] at h
        have hqx : event x.2 = true := hsub c x.2 ((hE c x x' hE').symm.trans hc)
        exact absurd (hqx.trans hq'.symm) hq
    · have hq'' : event x'.2 = false := by simpa using hq'
      have hqx : event x.2 = true := by
        by_contra h0
        exact hq ((Bool.eq_false_iff.mpr h0).trans hq''.symm)
      obtain ⟨c, hc⟩ := hunion _ hqx
      by_cases hk : ∃ k, (x.1 k).1 = c
      · obtain ⟨k, hk⟩ := hk
        exact ⟨(k, c), Or.inr ⟨hc, by simp [hk], hqx⟩⟩
      · have hk' : ∀ k, (x.1 k).1 ≠ c := fun k hk' ↦ hk ⟨k, hk'⟩
        have hE' : conjugatedBasisMatrix C (addReads read (fun i a ↦ decide ((a i).1 ≠ c)))
            x' x ≠ 0 := by
          rwa [hUE c x x' hk'] at h
        exact absurd (hsub c x'.2 ((hE c x x' hE').trans hc)) hq'
  · intro p
    exact l2_opNorm_commutator_cell_le read hC hCh (cellEvent p.2) inputs p.1 p.2 (hE p.2)
      (hcell p.2)
  · intro x
    refine le_of_eq ?_
    rw [Fintype.sum_prod_type]
    simp [Real.sq_sqrt hr]

end port

/-! ## Erasing the queried cell -/

section erase

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- The databases with the cell queried by `query` at `port` emptied. -/
def eraseCell : (port : SpongeKeyPort) → spongeKeyRegister Rate Capacity port →
    SpongeDatabaseRegister Rate Capacity → SpongeDatabaseRegister Rate Capacity
  | .capacityKeyIn, query, D => (Function.update D.1 (query : Rate × Capacity).1 none, D.2.1, D.2.2)
  | .capacityKeyOut, query, D =>
      (D.1, Function.update D.2.1 (query : Rate × Capacity).1 none, D.2.2)
  | .rateKey, query, D => (D.1, D.2.1, Function.update D.2.2 (query : Capacity × Rate).1 none)

variable {Cell Value : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value] [DecidableEq Value]
  [AddCommGroup Value]

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
/-- The compressed oracle keeps the query input. -/
theorem fst_eq_of_compressedOracle_apply_ne_zero {m m' : Cell × Value} {D D' : Database Cell Value}
    (h : compressedOracle Cell Value (m, D) (m', D') ≠ 0) : m.1 = m'.1 := by
  rw [compressedOracle_eq_controlled, controlled_mul_standardOracle_mul_controlled_apply] at h
  obtain ⟨D₁, -, hD₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hD₁ with hm
  · rw [hm, oracleEquiv_apply]
  · exact absurd rfl hD₁

variable [AddCommGroup Rate] [AddCommGroup Capacity]

/-- A nonzero entry of a compressed port keeps the erased databases and the queried cell. -/
theorem eraseCell_of_spongeCompressed_U_ne_zero (port : SpongeKeyPort)
    (query query' : spongeKeyRegister Rate Capacity port)
    (D D' : SpongeDatabaseRegister Rate Capacity)
    (h : (spongeCompressed Rate Capacity).U port (query', D') (query, D) ≠ 0) :
    eraseCell port query' = eraseCell port query ∧
      eraseCell port query D' = eraseCell port query D := by
  obtain ⟨dIn, dOut, dRate⟩ := D
  obtain ⟨dIn', dOut', dRate'⟩ := D'
  cases port
  · change onFactor (splitCapacityKeyIn (Rate × Capacity)) (compressedOracle Rate Capacity)
      (query', (dIn', dOut', dRate')) (query, (dIn, dOut, dRate)) ≠ 0 at h
    rw [onFactor_apply] at h
    split_ifs at h with hr
    swap
    · exact absurd rfl h
    have hs := eq_update_of_compressedOracle_apply_ne_zero h
    have hx := fst_eq_of_compressedOracle_apply_ne_zero h
    simp only [splitCapacityKeyIn, Equiv.prodAssoc_symm_apply, Prod.mk.injEq] at hr hs hx
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨funext fun D ↦ by simp [eraseCell, hx], ?_⟩
    simp only [eraseCell, Prod.mk.injEq, and_true]
    rw [hs, Function.update_idem]
  · change onFactor (splitCapacityKeyOut (Rate × Capacity)) (compressedOracle Rate Capacity)
      (query', (dIn', dOut', dRate')) (query, (dIn, dOut, dRate)) ≠ 0 at h
    rw [onFactor_apply] at h
    split_ifs at h with hr
    swap
    · exact absurd rfl h
    have hs := eq_update_of_compressedOracle_apply_ne_zero h
    have hx := fst_eq_of_compressedOracle_apply_ne_zero h
    simp only [splitCapacityKeyOut, Equiv.coe_fn_mk, Prod.mk.injEq] at hr hs hx
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨funext fun D ↦ by simp [eraseCell, hx], ?_⟩
    simp only [eraseCell, Prod.mk.injEq, true_and, and_true]
    rw [hs, Function.update_idem]
  · change onFactor (splitRateKey (Capacity × Rate)) (compressedOracle Capacity Rate)
      (query', (dIn', dOut', dRate')) (query, (dIn, dOut, dRate)) ≠ 0 at h
    rw [onFactor_apply] at h
    split_ifs at h with hr
    swap
    · exact absurd rfl h
    have hs := eq_update_of_compressedOracle_apply_ne_zero h
    have hx := fst_eq_of_compressedOracle_apply_ne_zero h
    simp only [splitRateKey, Equiv.coe_fn_mk, Prod.mk.injEq] at hr hs hx
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨funext fun D ↦ by simp [eraseCell, hx], ?_⟩
    simp only [eraseCell, Prod.mk.injEq, true_and]
    rw [hs, Function.update_idem]

/-- A nonzero entry of the hardwired shift keeps the query input. -/
theorem eraseCell_of_hardwiredShift_ne_zero (hardwired : HardwiredCells Rate Capacity)
    (port : SpongeKeyPort) (query query' : spongeKeyRegister Rate Capacity port)
    (h : hardwiredShift hardwired port query' query ≠ 0) :
    eraseCell port query' = eraseCell port query := by
  cases port <;>
  · simp only [hardwiredShift, labelProjector, diagonal_mul, oracleUnitary_apply] at h
    have h' := right_ne_zero_of_mul h
    split_ifs at h' with ha
    · funext D
      simp [eraseCell, ha]
    · exact absurd rfl h'

variable {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- **A nonzero entry of a key port of the hardwired runtime** keeps the classical data, the
erased databases and the queried cell. -/
theorem eraseCell_of_spongeHardwired_U_ne_zero (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort) (query query' : spongeKeyRegister Rate Capacity port)
    (s s' : HardwiredRegister Rate Capacity Memory)
    (h : (spongeHardwired Rate Capacity hardwired₀ memory₀).U port (query', s') (query, s) ≠ 0) :
    s'.2 = s.2 ∧ eraseCell port query' = eraseCell port query ∧
      eraseCell port query s'.1 = eraseCell port query s.1 := by
  rw [spongeHardwired_U] at h
  have key := eraseCell_of_spongeCompressed_U_ne_zero port query query' s.1 s'.1
  generalize (spongeCompressed Rate Capacity).U port = O at h key
  obtain ⟨D', b'⟩ := s'
  obtain ⟨D, b⟩ := s
  simp only [liftBlocks, submatrix_apply, hardwiredSplit, Equiv.prodAssoc_symm_apply,
    blockDiagonal_apply] at h
  split_ifs at h with hb
  · refine ⟨hb, ?_⟩
    rw [Matrix.add_apply, labelProjector, diagonal_mul, kroneckerMap_apply, Matrix.one_apply] at h
    by_cases hO : O (query', D') (query, D) = 0
    · rw [hO, mul_zero, zero_add] at h
      have h' := right_ne_zero_of_mul h
      split_ifs at h' with hD
      · have hD' : D' = D := hD
        subst hD'
        exact ⟨eraseCell_of_hardwiredShift_ne_zero b'.1 port query query' (left_ne_zero_of_mul h),
          rfl⟩
      · exact absurd rfl h'
    · exact key hO
  · exact absurd rfl h

end erase

/-! ## Rounds of the hardwired port `rateKey` -/

section hardwired

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory] [AddCommGroup Rate]
  [AddCommGroup Capacity]

variable (Rate Capacity Memory) in
/-- The value the hardwired port `rateKey` adds for the cell `capacity`: the hardwired value,
else the database content. -/
def rateKeyRead (s : HardwiredRegister Rate Capacity Memory) (capacity : Capacity) : Rate :=
  (s.2.1.2.2 capacity).getD (s.1.2.2.lookup capacity)

theorem spongeHardwired_U_rateKey_eq (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) :
    (spongeHardwired Rate Capacity hardwired₀ memory₀).U .rateKey =
      conjugatedTableOracle (rateKeyRead Rate Capacity Memory)
        (compressHardwiredRegister Rate Capacity Memory) :=
  rfl

omit [Fintype Memory] [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem one_kronecker_hardwiredProjector (event : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ event)] :
    (1 : Matrix (Capacity × Rate) (Capacity × Rate) ℂ) ⊗ₖ hardwiredProjector event =
      labelProjector
        (fun p : (Capacity × Rate) × HardwiredRegister Rate Capacity Memory ↦ decide (p.2 ∈ event))
        true := by
  rw [hardwiredProjector, one_kronecker_labelProjector]

omit [Fintype Memory] [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem diagonal_databaseGrade_eq (n : ℕ) :
    (diagonal fun q : (Capacity × Rate) × HardwiredRegister Rate Capacity Memory ↦
        if databaseGrade q.2.1 ≤ n then (1 : ℂ) else 0) =
      labelProjector (fun q : (Capacity × Rate) × HardwiredRegister Rate Capacity Memory ↦
        decide (databaseGrade q.2.1 ≤ n)) true := by
  simp [labelProjector]

/-- **The parallel transition lemma for the hardwired port `rateKey`.** Let the event `event` of
the hardwired register be the union of the cell events `cellEvent capacity`, each depending only
on the cell `capacity` of the `rateKey` database, on the two capacity-key databases and on the
classical data, upward closed with fresh bound `ε` below `n + 1` entries. Then a round of `width`
calls of `rateKey`, on grades at most `n`, has `‖[Q, U] P‖ ≤ √(width · 6 ε)`. -/
theorem l2_opNorm_commutator_rateKeyRound_le (event : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ event)]
    (cellEvent : Capacity → Set (HardwiredRegister Rate Capacity Memory))
    [∀ capacity, DecidablePred (· ∈ cellEvent capacity)]
    (hsub : ∀ capacity, cellEvent capacity ⊆ event)
    (hunion : ∀ s ∈ event, ∃ capacity, s ∈ cellEvent capacity)
    (hloc : ∀ capacity (s s' : HardwiredRegister Rate Capacity Memory),
      s'.1.2.2 capacity = s.1.2.2 capacity → s'.1.1 = s.1.1 → s'.1.2.1 = s.1.2.1 → s'.2 = s.2 →
      (s' ∈ cellEvent capacity ↔ s ∈ cellEvent capacity))
    (hup : ∀ capacity hardwired memory,
      UpwardClosed (eventSlice (cellEvent capacity) hardwired memory))
    {n : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ capacity hardwired memory,
      FreshCellBound (eventSlice (cellEvent capacity) hardwired memory) (n + 1) ε)
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) (width : ℕ) :
    ‖(labelProjector (fun x : (Fin width → Capacity × Rate) ×
            HardwiredRegister Rate Capacity Memory ↦ decide (x.2 ∈ event)) true *
          roundProduct (fun j : Fin width ↦ slotLift j
            (conjugatedTableOracle (rateKeyRead Rate Capacity Memory)
              (compressHardwiredRegister Rate Capacity Memory))) -
        roundProduct (fun j : Fin width ↦ slotLift j
            (conjugatedTableOracle (rateKeyRead Rate Capacity Memory)
              (compressHardwiredRegister Rate Capacity Memory))) *
          labelProjector (fun x : (Fin width → Capacity × Rate) ×
            HardwiredRegister Rate Capacity Memory ↦ decide (x.2 ∈ event)) true) *
      labelProjector (fun x : (Fin width → Capacity × Rate) ×
        HardwiredRegister Rate Capacity Memory ↦ decide (databaseGrade x.2.1 ≤ n)) true‖ ≤
      √(width * (6 * ε.toReal)) := by
  refine l2_opNorm_commutator_roundProduct_le (rateKeyRead Rate Capacity Memory)
    (compressHardwiredRegister_mul_self (Rate := Rate) (Capacity := Capacity) (Memory := Memory))
    conjTranspose_compressHardwiredRegister (fun s ↦ decide (s ∈ event))
    (fun s ↦ decide (databaseGrade s.1 ≤ n)) (fun capacity s ↦ decide (s ∈ cellEvent capacity))
    (by positivity) (fun capacity s h ↦ ?_) (fun s h ↦ ?_) (fun capacity p p' h hc ↦ ?_)
    (fun capacity ↦ ?_)
  · simp only [decide_eq_true_eq] at h ⊢
    exact hsub capacity h
  · simp only [decide_eq_true_eq] at h ⊢
    exact hunion s h
  · obtain ⟨h2, -, h3⟩ := eraseCell_of_spongeHardwired_U_ne_zero hardwired₀ memory₀ .rateKey p.1
      p'.1 p.2 p'.2 h
    simp only [eraseCell, Prod.mk.injEq] at h3
    have h1 : p'.2.1.2.2 capacity = p.2.1.2.2 capacity := by
      have := congrFun h3.2.2 capacity
      rwa [Function.update_of_ne (Ne.symm hc), Function.update_of_ne (Ne.symm hc)] at this
    exact decide_eq_decide.mpr (hloc capacity p.2 p'.2 h1 h3.1 h3.2.1 h2)
  · have cert := posSemidef_spongeHardwired_certificate (cellEvent capacity) (hup capacity) hεtop
      (hε capacity) hardwired₀ memory₀ .rateKey
    simp only at cert
    rw [one_kronecker_hardwiredProjector, diagonal_databaseGrade_eq] at cert
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      (l2_opNorm_sq_le_of_posSemidef (by positivity) cert)

end hardwired

end leanSphincs.Quantum.Parallel

end
