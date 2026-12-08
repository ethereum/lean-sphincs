module

public import leanSphincs.Quantum.ParallelTransition
public import leanSphincs.Quantum.ParallelSpec

@[expose] public section

/-!
# The event bound graded by rounds

Slice T4 of `quantum-security/qrpm-design.md`, §3.7. The parallel runtime of the hardwired
runtime answers a round of `width` calls of one key port by the product of the `width` calls on
its slots (`roundKraus_spongeHardwired`).

* **Rounds of `rateKey`** (`rpow_inv_two_potential_rateKeyRound_le`): by the parallel transition
  lemma, a round of width `width` raises the square root of the weight of a union of one-cell
  events by at most `√(6 ε · width · tr σ)`.
* **Programs with rounds** (`rpow_inv_two_tsum_potential_run_le_rounds`): a quantum port raising
  the event amplitude by `√(α · width · tr σ)` for a round of width `width`, in a program of at
  most `depth` rounds of total width `queries`, contributes `√(α · depth · queries)` in total.
  Over the rounds this is Cauchy-Schwarz: a round of width `w` with `depth - 1` rounds of total
  width `queries - w` left satisfies `√w + √((depth - 1)(queries - w)) ≤ √(depth · queries)`
  (`sqrt_round_le`).
* **The event bound** (`rpow_inv_two_eventWeight_spongeHardwiredRuntime_parallel_le`): for a
  union of one-cell events, a program of rounds of `rateKey` and single calls, with `queries` key
  calls in `depth` rounds, ends with `√w ≤ √(6 ε · depth · queries) + √(∑ cost)`, the classical
  costs as in the sequential bound of `Quantum/HardwiredEvent.lean`. The same for the hardwired
  runtime extended by classical ports (`rpow_inv_two_eventWeight_extend_parallel_le`).

The resources are those of the design note: `queries` counts the key calls, `depth`
(`attacker_depth`) the rounds.

**Status.** No security theorem of leanSphincs is proved yet. The rounds of the capacity keys
are bounded call by call in `Quantum/ParallelEventSplit.lean`.
-/

open Matrix IPFunctor
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace leanSphincs.Quantum.Parallel

open _root_.Quantum QuantumRuntime leanSphincs.Quantum leanSphincs.Quantum.Rounds

/-! ## Rounds as products of calls on slots -/

section slots

variable {Slot Register : Type} [Fintype Slot] [DecidableEq Slot] [Fintype Register]
  [DecidableEq Register]

/-- Conjugating by a bijection reindexes. -/
theorem basisMatrix_mul_mul_basisMatrix_symm {Index Index' : Type*} [Fintype Index]
    [Fintype Index'] [DecidableEq Index] [DecidableEq Index'] (equiv : Index ≃ Index')
    (X : Matrix Index Index ℂ) :
    basisMatrix equiv * X * basisMatrix equiv.symm = X.submatrix equiv.symm equiv.symm := by
  ext b a
  rw [mul_basisMatrix_apply, basisMatrix_equiv_mul_apply]
  rfl

/-- A round tensored with an identity and reindexed is the round of the reindexed calls. -/
theorem roundProduct_kronecker_submatrix {Index Index' Other : Type*} [Fintype Index]
    [Fintype Index'] [Fintype Other] [DecidableEq Index] [DecidableEq Index'] [DecidableEq Other]
    (equiv : Index' ≃ Index × Other) :
    ∀ {width : ℕ} (V : Fin width → Matrix Index Index ℂ),
      (roundProduct V ⊗ₖ (1 : Matrix Other Other ℂ)).submatrix equiv equiv =
        roundProduct (fun j ↦ (V j ⊗ₖ (1 : Matrix Other Other ℂ)).submatrix equiv equiv)
  | 0, _ => by
      rw [roundProduct_zero, roundProduct_zero, one_kronecker_one, submatrix_one_equiv]
  | _ + 1, V => by
      rw [roundProduct_succ, roundProduct_succ,
        ← roundProduct_kronecker_submatrix equiv (fun i ↦ V i.succ),
        submatrix_mul_equiv _ _ _ equiv, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype Slot] [DecidableEq Slot] in
theorem rest_succ_iff {width : ℕ} (j : Fin width) (a a' : Fin (width + 1) → Slot) :
    ((fun i : {i // i ≠ j.succ} ↦ a' i) = fun i : {i // i ≠ j.succ} ↦ a i) ↔
      ((fun i : {i // i ≠ j} ↦ Fin.tail a' i) = fun i : {i // i ≠ j} ↦ Fin.tail a i) ∧
        a' 0 = a 0 := by
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h ⟨i.1.succ, fun e ↦ i.2 (Fin.succ_injective _ e)⟩,
      congrFun h ⟨0, (Fin.succ_ne_zero j).symm⟩⟩
  · rintro ⟨h1, h2⟩
    funext ⟨i, hi⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact h2
    · exact congrFun h1 ⟨k, fun e ↦ hi (by rw [e])⟩

omit [Fintype Slot] [DecidableEq Slot] in
theorem rest_zero_iff {width : ℕ} (a a' : Fin (width + 1) → Slot) :
    ((fun i : {i // i ≠ (0 : Fin (width + 1))} ↦ a' i) = fun i : {i // i ≠ 0} ↦ a i) ↔
      Fin.tail a' = Fin.tail a := by
  constructor
  · intro h
    exact funext fun i ↦ congrFun h ⟨i.succ, Fin.succ_ne_zero i⟩
  · intro h
    funext ⟨i, hi⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact absurd rfl hi
    · exact congrFun h k

variable (Slot Register) in
/-- Putting the first slot back in front of the other slots. -/
def consSlotEquiv (width : ℕ) :
    ((Fin width → Slot) × Register) × Slot ≃ (Fin (width + 1) → Slot) × Register where
  toFun y := (Fin.cons y.2 y.1.1, y.1.2)
  invFun x := ((Fin.tail x.1, x.2), x.1 0)
  left_inv y := by simp
  right_inv x := by simp

variable (Slot Register) in
/-- Moving the first slot behind the other slots. -/
def swapSlotEquiv (width : ℕ) :
    (Slot × Register) × (Fin width → Slot) ≃ ((Fin width → Slot) × Register) × Slot where
  toFun y := ((y.2, y.1.2), y.1.1)
  invFun y := ((y.2, y.1.2), y.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype Slot] [Fintype Register] [DecidableEq Register] in
/-- The calls of the later slots of a round, after the first slot is split off. -/
theorem slotLift_kronecker_tail {width : ℕ} (j : Fin width)
    (M : Matrix (Slot × Register) (Slot × Register) ℂ) :
    (slotLift j M ⊗ₖ (1 : Matrix Slot Slot ℂ)).submatrix (consSlotEquiv Slot Register width).symm
      (consSlotEquiv Slot Register width).symm = slotLift j.succ M := by
  ext ⟨a', s'⟩ ⟨a, s⟩
  change (slotLift j M ⊗ₖ (1 : Matrix Slot Slot ℂ)) ((Fin.tail a', s'), a' 0)
    ((Fin.tail a, s), a 0) = _
  rw [kroneckerMap_apply, slotLift_apply, slotLift_apply, Matrix.one_apply]
  by_cases h : (fun i : {i // i ≠ j.succ} ↦ a' i) = fun i : {i // i ≠ j.succ} ↦ a i
  · obtain ⟨h1, h2⟩ := (rest_succ_iff j a a').1 h
    simp only [h1, h2, h, ↓reduceIte, mul_one]
    rfl
  · simp only [h, ↓reduceIte]
    split_ifs with h1 h2 <;>
      first | exact absurd ((rest_succ_iff j a a').2 ⟨h1, h2⟩) h | simp

omit [Fintype Slot] [Fintype Register] [DecidableEq Register] in
/-- The call of the first slot of a round. -/
theorem slotLift_kronecker_zero {width : ℕ} (M : Matrix (Slot × Register) (Slot × Register) ℂ) :
    (M ⊗ₖ (1 : Matrix (Fin width → Slot) (Fin width → Slot) ℂ)).submatrix
      ((swapSlotEquiv Slot Register width).trans (consSlotEquiv Slot Register width)).symm
      ((swapSlotEquiv Slot Register width).trans (consSlotEquiv Slot Register width)).symm =
      slotLift 0 M := by
  ext ⟨a', s'⟩ ⟨a, s⟩
  change (M ⊗ₖ (1 : Matrix (Fin width → Slot) (Fin width → Slot) ℂ)) ((a' 0, s'), Fin.tail a')
    ((a 0, s), Fin.tail a) = _
  rw [kroneckerMap_apply, slotLift_apply, Matrix.one_apply]
  simp only [rest_zero_iff]
  by_cases h : Fin.tail a' = Fin.tail a <;> simp [h]

/-- **A round of one port, one slot at a time**: the first slot, then the round of the other
slots, between the relabellings of the round step. -/
theorem roundProduct_succ_slotLift {width : ℕ} (U : Matrix (Slot × Register) (Slot × Register) ℂ) :
    basisMatrix (consSlotEquiv Slot Register width) *
        (roundProduct (fun j : Fin width ↦ slotLift j U) ⊗ₖ (1 : Matrix Slot Slot ℂ)) *
        basisMatrix (swapSlotEquiv Slot Register width) *
        (U ⊗ₖ (1 : Matrix (Fin width → Slot) (Fin width → Slot) ℂ)) *
        basisMatrix ((swapSlotEquiv Slot Register width).trans
          (consSlotEquiv Slot Register width)).symm =
      roundProduct (fun j : Fin (width + 1) ↦ slotLift j U) := by
  have hJ : basisMatrix (consSlotEquiv Slot Register width).symm *
      basisMatrix ((swapSlotEquiv Slot Register width).trans (consSlotEquiv Slot Register width)) =
        basisMatrix (swapSlotEquiv Slot Register width) := by
    rw [← basisMatrix_comp]
    congr 1
  have hT : roundProduct (fun j : Fin width ↦ slotLift j.succ U) =
      basisMatrix (consSlotEquiv Slot Register width) *
        (roundProduct (fun j : Fin width ↦ slotLift j U) ⊗ₖ (1 : Matrix Slot Slot ℂ)) *
        basisMatrix (consSlotEquiv Slot Register width).symm := by
    rw [basisMatrix_mul_mul_basisMatrix_symm, roundProduct_kronecker_submatrix]
    congr 1
    funext j
    exact (slotLift_kronecker_tail j U).symm
  have hZ : slotLift (0 : Fin (width + 1)) U =
      basisMatrix ((swapSlotEquiv Slot Register width).trans (consSlotEquiv Slot Register width)) *
        (U ⊗ₖ (1 : Matrix (Fin width → Slot) (Fin width → Slot) ℂ)) *
        basisMatrix ((swapSlotEquiv Slot Register width).trans
          (consSlotEquiv Slot Register width)).symm := by
    rw [basisMatrix_mul_mul_basisMatrix_symm]
    exact (slotLift_kronecker_zero U).symm
  rw [roundProduct_succ, hT, hZ, ← hJ]
  simp only [Matrix.mul_assoc]

end slots

/-! ## Cauchy-Schwarz over the rounds -/

section scalar

theorem sqrt_add_sqrt_mul_le {width total depth : ℝ} (hwidth : 0 ≤ width)
    (hle : width ≤ total) (hdepth : 1 ≤ depth) :
    √width + √((depth - 1) * (total - width)) ≤ √(depth * total) := by
  have hq : 0 ≤ total - width := by linarith
  have hd1 : 0 ≤ depth - 1 := by linarith
  have h1 := Real.sq_sqrt hwidth
  have h2 := Real.sq_sqrt (mul_nonneg hd1 hq)
  have h3 : √width * √((depth - 1) * (total - width)) ≤
      ((depth - 1) * width + (total - width)) / 2 := by
    rw [← Real.sqrt_mul hwidth, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ((depth - 1) * width - (total - width))]
  rw [Real.le_sqrt (by positivity) (by nlinarith)]
  nlinarith [Real.sqrt_nonneg width, Real.sqrt_nonneg ((depth - 1) * (total - width))]

/-- One round of width `width` and `depth - spent` rounds of total width `total - width`, against
`depth` rounds of total width `total`. -/
theorem sqrt_round_le {width total depth spent : ℕ} (hle : width ≤ total) (hspent : spent ≤ depth)
    (hzero : width = 0 ∨ 1 ≤ spent) :
    √(width : ℝ) + √(((depth - spent) * (total - width) : ℕ) : ℝ) ≤ √((depth * total : ℕ) : ℝ) := by
  rcases hzero with rfl | hspent1
  · rw [Nat.cast_zero, Real.sqrt_zero, zero_add, Nat.sub_zero]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.mul_le_mul_right total (Nat.sub_le depth spent)))
  · refine le_trans (add_le_add le_rfl (Real.sqrt_le_sqrt (Nat.cast_le.mpr
      (Nat.mul_le_mul_right (total - width) (Nat.sub_le_sub_left hspent1 depth))))) ?_
    have hdepth : 1 ≤ depth := hspent1.trans hspent
    have h := sqrt_add_sqrt_mul_le (width := (width : ℝ)) (total := (total : ℝ))
      (depth := (depth : ℝ)) (Nat.cast_nonneg width) (Nat.cast_le.mpr hle)
      (by exact_mod_cast hdepth)
    push_cast [Nat.cast_sub hdepth, Nat.cast_sub hle]
    exact h

theorem rpow_inv_two_round_le (α T : ℝ≥0∞) {x y z : ℕ} (h : √(x : ℝ) + √(y : ℝ) ≤ √(z : ℝ)) :
    (α * x * T) ^ (2⁻¹ : ℝ) + (α * y * T) ^ (2⁻¹ : ℝ) ≤ (α * z * T) ^ (2⁻¹ : ℝ) := by
  have e : ∀ n : ℕ, α * (n : ℝ≥0∞) * T = α * T * n := fun n ↦ by ring
  rw [e x, e y, e z, ENNReal.mul_rpow_of_nonneg (α * T) (x : ℝ≥0∞) (by norm_num),
    ENNReal.mul_rpow_of_nonneg (α * T) (y : ℝ≥0∞) (by norm_num),
    ENNReal.mul_rpow_of_nonneg (α * T) (z : ℝ≥0∞) (by norm_num), ← mul_add]
  gcongr
  rw [← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_natCast y, ← ENNReal.ofReal_natCast z,
    ENNReal.ofReal_rpow_inv_two, ENNReal.ofReal_rpow_inv_two, ENNReal.ofReal_rpow_inv_two,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

theorem rpow_two_mul_rpow_inv_two (x y : ℝ≥0∞) :
    (x ^ (2 : ℝ) * y) ^ (2⁻¹ : ℝ) = x * y ^ (2⁻¹ : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_rpow_inv two_ne_zero]

/-- `ℓ²` Minkowski for three series. -/
theorem rpow_inv_two_tsum_le_of_le_add_two {K : Type*} {t a c b : K → ℝ≥0∞}
    (h : ∀ k, t k ^ (2⁻¹ : ℝ) ≤ a k ^ (2⁻¹ : ℝ) + c k ^ (2⁻¹ : ℝ) + b k ^ (2⁻¹ : ℝ)) :
    (∑' k, t k) ^ (2⁻¹ : ℝ) ≤
      (∑' k, a k) ^ (2⁻¹ : ℝ) + (∑' k, c k) ^ (2⁻¹ : ℝ) + (∑' k, b k) ^ (2⁻¹ : ℝ) := by
  have hac : ∀ k, ((a k ^ (2⁻¹ : ℝ) + c k ^ (2⁻¹ : ℝ)) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) =
      a k ^ (2⁻¹ : ℝ) + c k ^ (2⁻¹ : ℝ) := fun k ↦ ENNReal.rpow_rpow_inv two_ne_zero _
  refine (rpow_inv_two_tsum_le_of_le_add (a := fun k ↦
    (a k ^ (2⁻¹ : ℝ) + c k ^ (2⁻¹ : ℝ)) ^ (2 : ℝ)) (b := b)
    fun k ↦ (h k).trans_eq (by rw [hac])).trans ?_
  exact add_le_add (rpow_inv_two_tsum_le_of_le_add fun k ↦ (hac k).le) le_rfl

/-- If `√a ≤ √b + s`, then `√(a + C) ≤ s + √(b + C)`. -/
theorem rpow_inv_two_add_le_of_le_two {a b C s : ℝ≥0∞}
    (h : a ^ (2⁻¹ : ℝ) ≤ b ^ (2⁻¹ : ℝ) + s) :
    (a + C) ^ (2⁻¹ : ℝ) ≤ s + (b + C) ^ (2⁻¹ : ℝ) := by
  have h' := rpow_inv_two_add_le_of_le (a := a) (b := b) (c := s ^ (2 : ℝ)) (C := C)
    (by rwa [ENNReal.rpow_rpow_inv two_ne_zero])
  rwa [ENNReal.rpow_rpow_inv two_ne_zero] at h'

end scalar

/-! ## The event bound for programs with rounds -/

section rounds

universe u v w u₁ v₁

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} (Q : Matrix R.D R.D ℂ) (isClassical : spec.Port → Bool)
  (grade : R.D → ℕ)

/-- One call of a port raising the grade by at most `gradeOf port`. -/
theorem querySupportedOn_queryStep_of_grade (port : spec.Port) (gradeOf : ℕ)
    (hR : ∀ r t (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2) (Set.Iic t) σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ grade m.2) (Set.Iic (t + gradeOf))
          ((R.step port).branch r σ))
    {A : QReg} {t : ℕ} (E : QReg) (ℓ : A ≃ spec.In port × E) (r : spec.Result port)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (h : QuerySupportedOn (fun m : A × R.D ↦ grade m.2) (Set.Iic t) ρ) :
    QuerySupportedOn (fun m : (spec.Out port × E) × R.D ↦ grade m.2) (Set.Iic (t + gradeOf))
      ((R.queryStep port E ℓ).branch r ρ) := by
  rw [QuantumRuntime.queryStep_branch_apply, DSubInstrument.branch_frame_apply]
  have h₁ := (h.branch_relabel (QuantumRuntime.queryEquivIn ℓ R.D)).imp
    (q' := fun m : (spec.In port × R.D) × E ↦ grade m.1.2) (S' := Set.Iic t) fun m hm ↦ by
      obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivIn ℓ R.D).surjective m
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm
  have h₂ := QuerySupportedOn.amplify_fst (q := fun m : spec.In port × R.D ↦ grade m.2)
    (q' := fun m : spec.Out port × R.D ↦ grade m.2) (fun σ hσ ↦ hR r t σ hσ) h₁
  refine (h₂.branch_relabel (QuantumRuntime.queryEquivOut _ R.D E)).imp fun m hm ↦ ?_
  obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivOut _ R.D E).surjective m
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm

/-- **The event bound with rounds, by induction on the program.** A quantum port
(`isClassical port = false`) raises the event amplitude by at most
`√(α · widthOf port · tr σ) + singlesOf port · √(β tr σ)` on inputs of grade at most `maxGrade`;
a classical port raises the weight by `classicalCost port σ`. Every port raises the grade by at
most `gradeOf port`. From a state of grade at most `t`, with budgets `widthLeft` for `widthOf`,
`depthLeft` for `depthOf` (at least one for every quantum call with `widthOf port > 0`),
`singlesLeft` for `singlesOf` and `gradeLeft` for `gradeOf`, `t + gradeLeft ≤ maxGrade`, the
summed potential of the leaves satisfies
`√w ≤ √(α · depthLeft · widthLeft · tr ρ) + singlesLeft · √(β tr ρ) + √(w ρ + ∑ cost)`. -/
theorem rpow_inv_two_tsum_potential_run_le_rounds
    (widthOf depthOf singlesOf gradeOf : spec.Port → ℕ)
    (hgrade : ∀ port r t (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2) (Set.Iic t) σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ grade m.2) (Set.Iic (t + gradeOf port))
          ((R.step port).branch r σ))
    (α β : ℝ≥0∞) (maxGrade : ℕ)
    (hdepth : ∀ port, isClassical port = false → widthOf port = 0 ∨ 1 ≤ depthOf port)
    (hquantum : ∀ port, isClassical port = false →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, σ.PosSemidef →
        QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2) (Set.Iic maxGrade) σ →
        (∑' r, potential Q ((R.step port).branch r σ)) ^ (2⁻¹ : ℝ) ≤
          potential Q σ ^ (2⁻¹ : ℝ) +
            (α * (widthOf port : ℝ≥0∞) * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ) +
            (singlesOf port : ℝ≥0∞) * (β * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ))
    (classicalCost : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hclassical : ∀ port, isClassical port = true →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, σ.PosSemidef →
        ∑' r, potential Q ((R.step port).branch r σ) ≤ potential Q σ + classicalCost port σ)
    {A : QReg} (x : QuantumComp L spec W A) (widthLeft depthLeft singlesLeft gradeLeft t : ℕ)
    (hxw : IFreeM.IsChargeBound x (portCharge widthOf) widthLeft)
    (hxd : IFreeM.IsChargeBound x (portCharge depthOf) depthLeft)
    (hxs : IFreeM.IsChargeBound x (portCharge singlesOf) singlesLeft)
    (hxg : IFreeM.IsChargeBound x (portCharge gradeOf) gradeLeft) (htG : t + gradeLeft ≤ maxGrade)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef)
    (hρg : QuerySupportedOn (fun m : A × R.D ↦ grade m.2) (Set.Iic t) ρ) :
    (∑' p, potential Q ((R.run I x).branch p ρ)) ^ (2⁻¹ : ℝ) ≤
      (α * ((depthLeft * widthLeft : ℕ) : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (singlesLeft : ℝ≥0∞) * (β * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (potential Q ρ + R.totalWeight I classicalCost x ρ) ^ (2⁻¹ : ℝ) := by
  classical
  induction x using QuantumComp.inductionOn generalizing widthLeft depthLeft singlesLeft gradeLeft
    t with
  | pure B y =>
    rw [run_pure, tsum_eq_single (⟨_, y⟩ : Σ u, W u) fun p hp ↦ by
        rw [DSubInstrument.branch_ret_of_ne _ hp, LinearMap.zero_apply]
        simp [potential],
      DSubInstrument.branch_ret_self, LinearMap.id_apply]
    exact le_add_left (ENNReal.rpow_le_rpow le_self_add (by norm_num))
  | primBind B o k ih =>
    have hρb := fun b ↦ ((I o).frame R.D).posSemidef_branch_apply b hρ
    have hL : ∀ p, potential Q ((R.run I (QuantumComp.primBind o k)).branch p ρ) =
        ∑' b, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)) :=
      fun p ↦ by
        rw [run_primBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum Q ((((I o).frame R.D).isCPTNIFamily.comp_eval
          (fun b ↦ (R.run I (k b)).isCPTNIFamily) p).summable_apply ρ)
          fun b ↦ (R.run I (k b)).posSemidef_branch_apply p (hρb b)
    simp only [hL]
    rw [tsum_comm]
    rw [isChargeBound_portCharge_primBind_iff] at hxw hxd hxs hxg
    refine (rpow_inv_two_tsum_le_of_le_add_two
      (t := fun b ↦ ∑' p, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)))
      (a := fun b ↦ α * ((depthLeft * widthLeft : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re)
      (c := fun b ↦ (singlesLeft : ℝ≥0∞) ^ (2 : ℝ) * (β *
        ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re))
      (b := fun b ↦ potential Q (((I o).frame R.D).branch b ρ) +
        R.totalWeight I classicalCost (k b) (((I o).frame R.D).branch b ρ))
      fun b ↦ (ih b widthLeft depthLeft singlesLeft gradeLeft t (hxw b) (hxd b) (hxs b) (hxg b)
        htG (hρb b) (hρg.amplify_snd _)).trans_eq (by rw [rpow_two_mul_rpow_inv_two])).trans ?_
    have htr := ((I o).frame R.D).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
    gcongr
    · rw [ENNReal.tsum_mul_left]
      gcongr
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, rpow_two_mul_rpow_inv_two]
      gcongr
    · rw [tsum_add, totalWeight_primBind]
      gcongr
      exact tsum_potential_frame_le Q (I o) hρ
  | queryBind B port E ℓ k ih =>
    have hρr := fun r ↦ (R.queryStep port E ℓ).posSemidef_branch_apply r hρ
    have hL : ∀ p, potential Q ((R.run I (QuantumComp.queryBind port E ℓ k)).branch p ρ) =
        ∑' r, potential Q ((R.run I (k r)).branch p ((R.queryStep port E ℓ).branch r ρ)) :=
      fun p ↦ by
        rw [run_queryBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum Q (((R.queryStep port E ℓ).isCPTNIFamily.comp_eval
          (fun r ↦ (R.run I (k r)).isCPTNIFamily) p).summable_apply ρ)
          fun r ↦ (R.run I (k r)).posSemidef_branch_apply p (hρr r)
    simp only [hL]
    rw [tsum_comm]
    rw [isChargeBound_portCharge_queryBind_iff] at hxw hxd hxs hxg
    have hσ := posSemidef_callInput ℓ hρ
    have hσg : QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2) (Set.Iic t)
        (callInput ℓ R.D ρ) := hρg.callInput ℓ
    have hρrg := fun r ↦ querySupportedOn_queryStep_of_grade R grade port (gradeOf port)
      (fun r t σ hσ ↦ hgrade port r t σ hσ) E ℓ r hρg
    have hpot : ∑' r, potential Q ((R.queryStep port E ℓ).branch r ρ) =
        ∑' r, potential Q ((R.step port).branch r (callInput ℓ R.D ρ)) :=
      tsum_congr fun r ↦ potential_queryStep R Q port E ℓ r ρ
    have htr : ∑' r, ENNReal.ofReal ((R.queryStep port E ℓ).branch r ρ).trace.re ≤
        ENNReal.ofReal ρ.trace.re :=
      (R.queryStep port E ℓ).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
    have hk := fun r ↦ ih r (widthLeft - widthOf port) (depthLeft - depthOf port)
      (singlesLeft - singlesOf port) (gradeLeft - gradeOf port) (t + gradeOf port)
      (hxw.2 r) (hxd.2 r) (hxs.2 r) (hxg.2 r) (by omega) (hρr r) (hρrg r)
    refine (rpow_inv_two_tsum_le_of_le_add_two
      (t := fun r ↦ ∑' p, potential Q ((R.run I (k r)).branch p
        ((R.queryStep port E ℓ).branch r ρ)))
      (a := fun r ↦ α * (((depthLeft - depthOf port) * (widthLeft - widthOf port) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((R.queryStep port E ℓ).branch r ρ).trace.re)
      (c := fun r ↦ ((singlesLeft - singlesOf port : ℕ) : ℝ≥0∞) ^ (2 : ℝ) * (β *
        ENNReal.ofReal ((R.queryStep port E ℓ).branch r ρ).trace.re))
      (b := fun r ↦ potential Q ((R.queryStep port E ℓ).branch r ρ) +
        R.totalWeight I classicalCost (k r) ((R.queryStep port E ℓ).branch r ρ))
      fun r ↦ (hk r).trans_eq (by rw [rpow_two_mul_rpow_inv_two])).trans ?_
    have ha : (∑' r, α * (((depthLeft - depthOf port) * (widthLeft - widthOf port) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((R.queryStep port E ℓ).branch r ρ).trace.re) ≤
          α * (((depthLeft - depthOf port) * (widthLeft - widthOf port) : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal ρ.trace.re := by
      rw [ENNReal.tsum_mul_left]
      gcongr
    have hb : (∑' r, ((singlesLeft - singlesOf port : ℕ) : ℝ≥0∞) ^ (2 : ℝ) * (β *
        ENNReal.ofReal ((R.queryStep port E ℓ).branch r ρ).trace.re)) ^ (2⁻¹ : ℝ) ≤
          ((singlesLeft - singlesOf port : ℕ) : ℝ≥0∞) *
            (β * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, rpow_two_mul_rpow_inv_two]
      gcongr
    rw [totalWeight_queryBind, tsum_add]
    cases hport : isClassical port
    · -- A quantum call.
      have hq0 := hquantum port hport _ hσ (hσg.mono (Set.Iic_subset_Iic.mpr (by omega)))
      rw [potential_callInput, trace_callInput, ← hpot, add_assoc] at hq0
      have h2 := rpow_inv_two_add_le_of_le_two (C := ∑' r, R.totalWeight I classicalCost (k r)
        ((R.queryStep port E ℓ).branch r ρ)) hq0
      have hs := rpow_inv_two_round_le α (ENNReal.ofReal ρ.trace.re)
        (sqrt_round_le (width := widthOf port) (total := widthLeft) (depth := depthLeft)
          (spent := depthOf port) hxw.1 hxd.1 (hdepth port hport))
      have hr : ((singlesLeft - singlesOf port : ℕ) : ℝ≥0∞) + singlesOf port = singlesLeft := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hxs.1]
      calc _ ≤ (α * (((depthLeft - depthOf port) * (widthLeft - widthOf port) : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
            ((singlesLeft - singlesOf port : ℕ) : ℝ≥0∞) *
              (β * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
            ((α * (widthOf port : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
              (singlesOf port : ℝ≥0∞) * (β * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
              (potential Q ρ + ∑' r, R.totalWeight I classicalCost (k r)
                ((R.queryStep port E ℓ).branch r ρ)) ^ (2⁻¹ : ℝ)) :=
            add_le_add (add_le_add (ENNReal.rpow_le_rpow ha (by norm_num)) hb) h2
        _ = ((α * (widthOf port : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
              (α * (((depthLeft - depthOf port) * (widthLeft - widthOf port) : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ)) +
              (((singlesLeft - singlesOf port : ℕ) : ℝ≥0∞) + singlesOf port) *
                (β * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
              (potential Q ρ + ∑' r, R.totalWeight I classicalCost (k r)
                  ((R.queryStep port E ℓ).branch r ρ)) ^ (2⁻¹ : ℝ) := by ring
        _ ≤ _ := by
            rw [hr]
            gcongr
            exact le_add_self
    · -- A classical call.
      have hc0 := hclassical port hport _ hσ
      rw [potential_callInput, ← hpot] at hc0
      refine add_le_add (add_le_add (ENNReal.rpow_le_rpow (ha.trans ?_) (by norm_num))
        (hb.trans ?_)) (ENNReal.rpow_le_rpow ?_ (by norm_num))
      · gcongr <;> omega
      · gcongr
        omega
      · rw [← add_assoc]
        gcongr

end rounds

/-! ## The rounds of the hardwired runtime -/

section hardwired

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory] [AddCommGroup Rate]
  [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

variable (Rate Capacity) in
/-- The Kraus operators of the steps of the hardwired runtime. -/
noncomputable def hardwiredKraus (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      (hardwiredSpec Rate Capacity Memory).Result port →
      Matrix ((hardwiredSpec Rate Capacity Memory).Out port ×
          HardwiredRegister Rate Capacity Memory)
        ((hardwiredSpec Rate Capacity Memory).In port × HardwiredRegister Rate Capacity Memory) ℂ
  | .inl (.inl port), _ => (spongeHardwired Rate Capacity hardwired₀ memory₀).U port
  | .inl (.inr port), r => readPortKraus port r
  | .inr port, r => programPortKraus port r

theorem spongeHardwiredRuntime_step_branch (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step port).branch r =
      MatrixMap.conj (hardwiredKraus Rate Capacity hardwired₀ memory₀ port r) := by
  rcases port with (p | c) | c
  · exact spongeHardwiredRuntime_step_sponge hardwired₀ memory₀ p r
  · exact spongeHardwiredRuntime_step_read hardwired₀ memory₀ c r
  · exact spongeHardwiredRuntime_step_program hardwired₀ memory₀ c r

/-- **A round of one key port is the product of its calls on the slots.** -/
theorem roundKraus_spongeHardwired (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : SpongeKeyPort) :
    ∀ {width : ℕ} (results : RoundResult (hardwiredSpec Rate Capacity Memory)
      (fun _ : Fin width ↦ (.inl (.inl port) : (hardwiredSpec Rate Capacity Memory).Port))),
      (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).roundKraus
          (hardwiredKraus Rate Capacity hardwired₀ memory₀)
          (fun _ : Fin width ↦ (.inl (.inl port) : (hardwiredSpec Rate Capacity Memory).Port))
          results =
        roundProduct (fun j : Fin width ↦
          slotLift (Slot := spongeKeyRegister Rate Capacity port)
            (Register := HardwiredRegister Rate Capacity Memory) j
            ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port))
  | 0, results => by
      simp only [QuantumRuntime.roundKraus]
      rw [roundProduct_zero]
      refine (congrArg basisMatrix (funext fun y ↦ ?_)).trans basisMatrix_id
      exact Prod.ext (funext fun i ↦ i.elim0) rfl
  | width + 1, results => by
      simp only [QuantumRuntime.roundKraus]
      rw [roundKraus_spongeHardwired hardwired₀ memory₀ port (Fin.tail results)]
      exact roundProduct_succ_slotLift _

/-- A round of unitary calls is unitary. -/
theorem roundProduct_mem_unitaryGroup {Index : Type*} [Fintype Index] [DecidableEq Index] :
    ∀ {width : ℕ} {V : Fin width → Matrix Index Index ℂ}, (∀ j, V j ∈ unitaryGroup Index ℂ) →
      roundProduct V ∈ unitaryGroup Index ℂ
  | 0, _, _ => by rw [roundProduct_zero]; exact one_mem _
  | _ + 1, _, hV => mul_mem (roundProduct_mem_unitaryGroup fun j ↦ hV j.succ) (hV 0)

variable (Rate Capacity Memory) in
/-- The rounds of the port `rateKey` as a product of slot calls. -/
noncomputable abbrev rateKeyRound (width : ℕ) :
    Matrix ((Fin width → Capacity × Rate) × HardwiredRegister Rate Capacity Memory)
      ((Fin width → Capacity × Rate) × HardwiredRegister Rate Capacity Memory) ℂ :=
  roundProduct (fun j : Fin width ↦ slotLift j
    (conjugatedTableOracle (rateKeyRead Rate Capacity Memory)
      (compressHardwiredRegister Rate Capacity Memory)))

theorem rateKeyRound_mem_unitaryGroup (width : ℕ) (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) : rateKeyRound Rate Capacity Memory width ∈ unitaryGroup _ ℂ :=
  roundProduct_mem_unitaryGroup fun _ ↦ onFactor_mem_unitaryGroup _
    ((spongeHardwired Rate Capacity hardwired₀ memory₀).unitary SpongeKeyPort.rateKey)

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] [Fintype Memory]
  [DecidableEq Memory] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] in
/-- A round of calls raising a grade by at most one raises it by at most its width. -/
theorem roundProduct_grade_le {Index : Type*} [Fintype Index] [DecidableEq Index]
    (grade : Index → ℕ) :
    ∀ {width : ℕ} (V : Fin width → Matrix Index Index ℂ),
      (∀ j x x', V j x' x ≠ 0 → grade x' ≤ grade x + 1) →
      ∀ x x', roundProduct V x' x ≠ 0 → grade x' ≤ grade x + width
  | 0, _, _, x, x', h => by
      have he : x' = x := preservesLabel_one (fun x : Index ↦ x) x x' h
      rw [he]
      exact Nat.le_add_right _ _
  | width + 1, V, hV, x, x', h => by
      rw [roundProduct_succ, Matrix.mul_apply] at h
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := roundProduct_grade_le grade (fun j ↦ V j.succ) (fun j ↦ hV j.succ) y x'
        (left_ne_zero_of_mul hy)
      have h2 := hV 0 x y (right_ne_zero_of_mul hy)
      omega

/-- A round of the port `rateKey` raises the grade by at most its width. -/
theorem databaseGrade_le_of_rateKeyRound_ne_zero (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {width : ℕ}
    (x x' : (Fin width → Capacity × Rate) × HardwiredRegister Rate Capacity Memory)
    (h : rateKeyRound Rate Capacity Memory width x' x ≠ 0) :
    databaseGrade x'.2.1 ≤ databaseGrade x.2.1 + width :=
  roundProduct_grade_le
    (fun x : (Fin width → Capacity × Rate) × HardwiredRegister Rate Capacity Memory ↦
      databaseGrade x.2.1) _
    (fun j x x' hx ↦ by
      rw [slotLift_apply] at hx
      split_ifs at hx
      · exact databaseGrade_le_of_spongeHardwired_U_ne_zero hardwired₀ memory₀ .rateKey (x.1 j)
          (x'.1 j) x.2 x'.2 hx
      · exact absurd rfl hx) x x' h

end hardwired

/-! ## The event bound of the parallel hardwired runtime -/

section parallel

universe u v w

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory] [AddCommGroup Rate]
  [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

variable (Rate Capacity Memory) in
/-- The rounds of the parallel hardwired runtime are rounds of the port `rateKey`. -/
abbrev rateKeyPort : Unit → (hardwiredSpec Rate Capacity Memory).Port :=
  fun _ ↦ .inl (.inl .rateKey)

section charges

variable {spec : QuantumOracleSpec.{0, 0}} {PortName : Type} (portOf : PortName → spec.Port)
  (isClassical : spec.Port → Bool)

/-- The classical ports of the parallel signature: the classical single ports. -/
def parallelIsClassical : (parallelSpec spec portOf).Port → Bool
  | .inl port => isClassical port
  | .inr _ => false

/-- The quantum calls of a command: one for a single quantum call, the width for a round. -/
def spongeWidth : (parallelSpec spec portOf).Port → ℕ :=
  widthCharge portOf fun port ↦ if isClassical port then 0 else 1

/-- The classical calls of a command. -/
def classicalCount : (parallelSpec spec portOf).Port → ℕ :=
  widthCharge portOf fun port ↦ if isClassical port then 1 else 0

/-- Whether a command is a single quantum call or a round with a quantum call. -/
def spongeRounds : (parallelSpec spec portOf).Port → ℕ :=
  roundCharge portOf fun port ↦ if isClassical port then 0 else 1

variable {portOf isClassical}

theorem spongeWidth_round (hportOf : ∀ name, isClassical (portOf name) = false) (width : ℕ)
    (calls : Fin width → PortName) :
    spongeWidth portOf isClassical (.inr (.round width calls)) = width := by
  simp [spongeWidth, widthCharge, hportOf]

theorem classicalCount_round (hportOf : ∀ name, isClassical (portOf name) = false) (width : ℕ)
    (calls : Fin width → PortName) :
    classicalCount portOf isClassical (.inr (.round width calls)) = 0 := by
  simp [classicalCount, widthCharge, hportOf]

theorem spongeWidth_add_classicalCount_inl (port : spec.Port) :
    spongeWidth portOf isClassical (.inl port) + classicalCount portOf isClassical (.inl port) =
      1 := by
  simp only [spongeWidth, classicalCount, widthCharge]
  cases isClassical port <;> rfl

theorem spongeWidth_eq_zero_or (command : (parallelSpec spec portOf).Port) :
    spongeWidth portOf isClassical command = 0 ∨ 1 ≤ spongeRounds portOf isClassical command := by
  unfold spongeRounds roundCharge
  by_cases h : widthCharge portOf (fun port ↦ if isClassical port then 0 else 1) command = 0
  · exact Or.inl h
  · right
    simp [h]

end charges

/-- Charges add up. -/
theorem isChargeBound_portCharge_add {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{0, 0}}
    {W : QReg → Type w} (c₁ c₂ : spec.Port → ℕ) {A : QReg} (x : QuantumComp L spec W A)
    {n₁ n₂ : ℕ} (h₁ : IFreeM.IsChargeBound x (portCharge c₁) n₁)
    (h₂ : IFreeM.IsChargeBound x (portCharge c₂) n₂) :
    IFreeM.IsChargeBound x (portCharge fun port ↦ c₁ port + c₂ port) (n₁ + n₂) := by
  induction x using QuantumComp.inductionOn generalizing n₁ n₂ with
  | pure B y => trivial
  | primBind B o k ih =>
    rw [isChargeBound_portCharge_primBind_iff] at h₁ h₂ ⊢
    exact fun b ↦ ih b (h₁ b) (h₂ b)
  | queryBind B port E ℓ k ih =>
    rw [isChargeBound_portCharge_queryBind_iff] at h₁ h₂ ⊢
    refine ⟨by omega, fun r ↦ ?_⟩
    have h := ih r (h₁.2 r) (h₂.2 r)
    rwa [show n₁ - c₁ port + (n₂ - c₂ port) = n₁ + n₂ - (c₁ port + c₂ port) by omega] at h

/-- The step of a round of the parallel hardwired runtime. -/
theorem parallel_step_round_branch (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (width : ℕ) (calls : Fin width → Unit)
    (results : RoundResult (hardwiredSpec Rate Capacity Memory)
      fun i ↦ rateKeyPort Rate Capacity Memory (calls i)) :
    (((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).parallel
        (rateKeyPort Rate Capacity Memory)).step (.inr (.round width calls))).branch results =
      MatrixMap.conj (rateKeyRound Rate Capacity Memory width) := by
  have h := (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).branch_roundStep_of_conj
    (hardwiredKraus Rate Capacity hardwired₀ memory₀)
    (spongeHardwiredRuntime_step_branch hardwired₀ memory₀)
    (fun _ : Fin width ↦ (.inl (.inl .rateKey) : (hardwiredSpec Rate Capacity Memory).Port))
    results
  rw [roundKraus_spongeHardwired] at h
  exact h

/-- **One round of `rateKey`.** On inputs of grade at most `n`, with the event a union of cell
events with fresh bound `ε` below `n + 1`, a round of width `width` raises the square root of the
event weight by at most `√(6 ε · width · tr σ)`. -/
theorem rpow_inv_two_potential_rateKeyRound_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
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
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) (width : ℕ)
    {σ : Matrix ((Fin width → Capacity × Rate) × HardwiredRegister Rate Capacity Memory)
      ((Fin width → Capacity × Rate) × HardwiredRegister Rate Capacity Memory) ℂ}
    (hσ : σ.PosSemidef)
    (hσg : QuerySupportedOn (fun q : (Fin width → Capacity × Rate) ×
      HardwiredRegister Rate Capacity Memory ↦ databaseGrade q.2.1) (Set.Iic n) σ) :
    potential (hardwiredProjector event)
        (MatrixMap.conj (rateKeyRound Rate Capacity Memory width) σ) ^ (2⁻¹ : ℝ) ≤
      potential (hardwiredProjector event) σ ^ (2⁻¹ : ℝ) +
        (6 * ε * width * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ) := by
  set U := rateKeyRound Rate Capacity Memory width
  set Q := (1 : Matrix (Fin width → Capacity × Rate) (Fin width → Capacity × Rate) ℂ) ⊗ₖ
    hardwiredProjector event
  have hQ : Q = labelProjector (fun x : (Fin width → Capacity × Rate) ×
      HardwiredRegister Rate Capacity Memory ↦ decide (x.2 ∈ event)) true := by
    simp only [Q, hardwiredProjector, one_kronecker_labelProjector]
  have hpot : ∀ τ : Matrix ((Fin width → Capacity × Rate) × HardwiredRegister Rate Capacity Memory)
      ((Fin width → Capacity × Rate) × HardwiredRegister Rate Capacity Memory) ℂ,
      potential (hardwiredProjector event) τ = ENNReal.ofReal (MatrixMap.conj Q τ).trace.re :=
    fun τ ↦ by rw [potential, MatrixMap.amplifyLeft_conj]
  rw [hpot, hpot, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    show Q * U = U * Q + (Q * U - U * Q) by abel]
  refine (MatrixMap.ofReal_trace_conj_add_rpow_le hσ _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [MatrixMap.conj_mul, LinearMap.comp_apply,
      trace_conj_of_mem_unitaryGroup (rateKeyRound_mem_unitaryGroup width hardwired₀ memory₀)]
  · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hr0 : (0 : ℝ) ≤ width * (6 * ε.toReal) := by positivity
    have hn := l2_opNorm_commutator_rateKeyRound_le event cellEvent hsub hunion hloc hup hεtop hε
      hardwired₀ memory₀ width
    rw [← hQ] at hn
    have hcert := MatrixMap.posSemidef_scalar_sub_gram_of_norm_sq_le _
      ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hr0))
    refine (ofReal_trace_conj_le_of_certificate _ _ hr0 hcert hσ
      (hσg.conj_diagonal_eq_self fun q hq ↦ by simp [Set.mem_Iic.mp hq])).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal hεtop, ENNReal.ofReal_natCast]
    norm_num
    ring

/-- Every program is within the zero charge. -/
theorem isChargeBound_zero_portCharge {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{0, 0}}
    {W : QReg → Type w} {A : QReg} (x : QuantumComp L spec W A) :
    IFreeM.IsChargeBound x (portCharge fun _ ↦ 0) 0 := by
  induction x using QuantumComp.inductionOn with
  | pure B y => trivial
  | primBind B o k ih => exact (isChargeBound_portCharge_primBind_iff _ o k 0).2 ih
  | queryBind B port E ℓ k ih =>
    exact (isChargeBound_portCharge_queryBind_iff _ port E ℓ k 0).2 ⟨le_rfl, ih⟩

/-- The charge of `Quantum/MixedEventBound.lean` is the charge of `Quantum/Rounds.lean`. -/
theorem portCharge_eq_callCharge {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{0, 0}}
    (c : spec.Port → ℕ) : portCharge (L := L) c = Rounds.callCharge c := by
  funext A cmd
  cases cmd <;> rfl

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

omit [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity] in
/-- The event has no weight at the start. -/
theorem potential_hardwiredStart_eq_zero (event : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ event)] (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (hempty : hardwiredStart hardwired₀ memory₀ ∉ event) (ρ : SubState A) :
    potential (hardwiredProjector event)
      (ρ.matrix ⊗ₖ (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix) = 0 := by
  have hz : hardwiredProjector event *
      (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix = 0 := by
    rw [hardwiredProjector, labelProjector, SubState.matrix_basis]
    ext a b
    rw [diagonal_mul, Matrix.single_apply, Matrix.zero_apply]
    by_cases h : hardwiredStart hardwired₀ memory₀ = a ∧ hardwiredStart hardwired₀ memory₀ = b
    · rcases h with ⟨rfl, rfl⟩
      simp [hempty]
    · simp [h]
  rw [potential, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply,
    ← mul_kronecker_mul, hz, kronecker_zero, Matrix.zero_mul, Matrix.trace_zero,
    Complex.zero_re, ENNReal.ofReal_zero]

omit [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity] in
/-- The databases are empty at the start. -/
theorem querySupportedOn_hardwiredStart (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (ρ : SubState A) :
    QuerySupportedOn (fun m : A × HardwiredRegister Rate Capacity Memory ↦ databaseGrade m.2.1)
      (Set.Iic 0) (ρ.matrix ⊗ₖ (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix) := by
  intro m m' hm
  rw [SubState.matrix_basis, kroneckerMap_apply] at hm
  have h := right_ne_zero_of_mul hm
  rw [Matrix.single_apply] at h
  split_ifs at h with he
  · constructor <;> simp [← he.1, ← he.2, databaseGrade, Database.size_empty]
  · exact False.elim (h rfl)

/-- The end of the event bound with rounds: no weight at the start, trace at most one. -/
theorem rpow_inv_two_rounds_finish {T P W τ ε : ℝ≥0∞} {depth queries : ℕ} (hP : P = 0)
    (hτ : τ ≤ 1)
    (h : T ^ (2⁻¹ : ℝ) ≤ (6 * ε * ((depth * queries : ℕ) : ℝ≥0∞) * τ) ^ (2⁻¹ : ℝ) +
      ((0 : ℕ) : ℝ≥0∞) * (0 * τ) ^ (2⁻¹ : ℝ) + (P + W) ^ (2⁻¹ : ℝ)) :
    T ^ (2⁻¹ : ℝ) ≤ (6 * ε * depth * queries) ^ (2⁻¹ : ℝ) + W ^ (2⁻¹ : ℝ) := by
  refine h.trans ?_
  rw [hP, zero_add, Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul, ← mul_assoc]
  refine add_le_add (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl
  calc 6 * ε * depth * queries * τ ≤ 6 * ε * depth * queries * 1 := by gcongr
    _ = 6 * ε * depth * queries := mul_one _

/-- **The event bound of the parallel hardwired runtime.** Let `event` be a union of cell events
`cellEvent capacity` (each depending on its cell `capacity` of the `rateKey` database, on the
capacity-key databases and on the classical data), with upward closed slices, without the start,
and with fresh bound `ε` below `queries + classicalCalls + 1` entries for `event` and for every
`cellEvent capacity`. A program of rounds of `rateKey` and single calls, with at most `queries`
key calls in total, `depth` rounds and single key calls, and `classicalCalls` classical calls,
ends with `√w ≤ √(6 ε · depth · queries) + √(∑ cost)`, where `∑ cost` sums the costs of the
classical calls along the run. -/
theorem rpow_inv_two_eventWeight_spongeHardwiredRuntime_parallel_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (cellEvent : Capacity → Set (HardwiredRegister Rate Capacity Memory))
    [∀ capacity, DecidablePred (· ∈ cellEvent capacity)]
    (hsub : ∀ capacity, cellEvent capacity ⊆ event)
    (hunion : ∀ s ∈ event, ∃ capacity, s ∈ cellEvent capacity)
    (hloc : ∀ capacity (s s' : HardwiredRegister Rate Capacity Memory),
      s'.1.2.2 capacity = s.1.2.2 capacity → s'.1.1 = s.1.1 → s'.1.2.1 = s.1.2.1 → s'.2 = s.2 →
      (s' ∈ cellEvent capacity ↔ s ∈ cellEvent capacity))
    (hupc : ∀ capacity hardwired memory,
      UpwardClosed (eventSlice (cellEvent capacity) hardwired memory))
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory))
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (hempty : hardwiredStart hardwired₀ memory₀ ∉ event) {queries depth classicalCalls : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hεc : ∀ capacity hardwired memory, FreshCellBound
      (eventSlice (cellEvent capacity) hardwired memory) (queries + classicalCalls + 1) ε)
    (hε : ∀ hardwired memory,
      FreshCellBound (eventSlice event hardwired memory) (queries + classicalCalls + 1) ε)
    (readCost : ReadPort Rate Capacity Memory →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (programCost : ProgramPort Rate Capacity →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (hread : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (readPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + readCost port σ)
    (hprogram : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (programPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + programCost port σ)
    (I : L.Interp)
    (x : QuantumComp L (parallelSpec (hardwiredSpec Rate Capacity Memory)
      (rateKeyPort Rate Capacity Memory)) W A)
    (hxq : IFreeM.IsChargeBound x
      (portCharge (spongeWidth (rateKeyPort Rate Capacity Memory) hardwiredIsClassical)) queries)
    (hxd : IFreeM.IsChargeBound x
      (portCharge (spongeRounds (rateKeyPort Rate Capacity Memory) hardwiredIsClassical)) depth)
    (hxK : IFreeM.IsChargeBound x
      (portCharge (classicalCount (rateKeyPort Rate Capacity Memory) hardwiredIsClassical))
      classicalCalls)
    (ρ : SubState A) :
    ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).parallel
        (rateKeyPort Rate Capacity Memory)).eventWeight I (hardwiredProjector event) x
        (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ^
          (2⁻¹ : ℝ) ≤
      (6 * ε * depth * queries) ^ (2⁻¹ : ℝ) +
        ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).parallel
          (rateKeyPort Rate Capacity Memory)).totalWeight I
          (parallelWeight (rateKeyPort Rate Capacity Memory) (hardwiredCost readCost programCost))
          x (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ^
            (2⁻¹ : ℝ) := by
  set R := spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀
  have hρ0 : (ρ.matrix ⊗ₖ R.init.matrix).PosSemidef := (ρ.prod R.init).posSemidef
  have htr : ENNReal.ofReal (ρ.matrix ⊗ₖ R.init.matrix).trace.re ≤ 1 := by
    rw [← SubState.matrix_prod]
    exact ENNReal.ofReal_le_one.mpr (ρ.prod R.init).trace_re_le_one
  have h := rpow_inv_two_tsum_potential_run_le_rounds
    (R.parallel (rateKeyPort Rate Capacity Memory)) I (hardwiredProjector event)
    (parallelIsClassical (rateKeyPort Rate Capacity Memory) hardwiredIsClassical)
    (fun s : HardwiredRegister Rate Capacity Memory ↦ databaseGrade s.1)
    (spongeWidth (rateKeyPort Rate Capacity Memory) hardwiredIsClassical)
    (spongeRounds (rateKeyPort Rate Capacity Memory) hardwiredIsClassical) (fun _ ↦ 0)
    (fun command ↦ spongeWidth (rateKeyPort Rate Capacity Memory) hardwiredIsClassical command +
      classicalCount (rateKeyPort Rate Capacity Memory) hardwiredIsClassical command)
    ?_ (6 * ε) 0 (queries + classicalCalls) (fun command _ ↦ spongeWidth_eq_zero_or command) ?_
    (parallelWeight (rateKeyPort Rate Capacity Memory) (hardwiredCost readCost programCost)) ?_ x
    queries depth 0 (queries + classicalCalls) 0 hxq hxd (isChargeBound_zero_portCharge x)
    (isChargeBound_portCharge_add _ _ x hxq hxK) (by omega) hρ0
    (querySupportedOn_hardwiredStart hardwired₀ memory₀ ρ)
  · exact (le_of_eq (congrArg (· ^ (2⁻¹ : ℝ)) (eventWeight_eq_tsum_potential
      (R.parallel (rateKeyPort Rate Capacity Memory)) I (hardwiredProjector event) x
      (ρ.matrix ⊗ₖ R.init.matrix)))).trans
      (rpow_inv_two_rounds_finish
        (potential_hardwiredStart_eq_zero event hardwired₀ memory₀ hempty ρ) htr h)
  · -- Grades: a single call raises the grade by one, a round by its width.
    intro command r t σ hσ
    rcases command with port | ⟨width, calls⟩
    · have he := spongeWidth_add_classicalCount_inl (portOf := rateKeyPort Rate Capacity Memory)
        (isClassical := hardwiredIsClassical) port
      exact (querySupportedOn_spongeHardwiredRuntime_step hardwired₀ memory₀ port r t σ hσ).mono
        (Set.Iic_subset_Iic.mpr (by omega))
    · have hb := LinearMap.congr_fun (parallel_step_round_branch hardwired₀ memory₀ width calls r)
        σ
      refine (congrArg (QuerySupportedOn _ _) hb).mpr ?_
      have hw := spongeWidth_round (portOf := rateKeyPort Rate Capacity Memory)
        (isClassical := hardwiredIsClassical) (fun _ ↦ rfl) width calls
      have hc := classicalCount_round (portOf := rateKeyPort Rate Capacity Memory)
        (isClassical := hardwiredIsClassical) (fun _ ↦ rfl) width calls
      exact QuerySupportedOn.conj hσ fun y' y hK hy ↦ by
        have := databaseGrade_le_of_rateKeyRound_ne_zero hardwired₀ memory₀ y y' hK
        simp only [Set.mem_Iic] at hy ⊢
        omega
  · -- Quantum calls: single key calls and rounds of `rateKey`.
    intro command hcommand σ hσ hσg
    rcases command with ((port | c) | c) | ⟨width, calls⟩
    · have hs : ∑' r : Unit, potential (hardwiredProjector event)
          ((R.step (.inl (.inl port))).branch r σ) =
          potential (hardwiredProjector event)
            (MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port) σ) := by
        rw [tsum_fintype, Fintype.sum_unique, spongeHardwiredRuntime_step_sponge]
        rfl
      have h1 : (spongeWidth (rateKeyPort Rate Capacity Memory) hardwiredIsClassical
          (.inl (.inl (.inl port))) : ℝ≥0∞) = 1 := by
        simp [spongeWidth, widthCharge, hardwiredIsClassical]
      refine (congrArg (· ^ (2⁻¹ : ℝ)) hs).trans_le
        ((rpow_inv_two_potential_spongeHardwired_le event hup hεtop hε hardwired₀ memory₀ port hσ
          hσg).trans ?_)
      rw [h1, mul_one, Nat.cast_zero, zero_mul, add_zero]
      exact le_rfl
    · exact absurd hcommand (by simp [parallelIsClassical, hardwiredIsClassical])
    · exact absurd hcommand (by simp [parallelIsClassical, hardwiredIsClassical])
    · have hs : ∑' r : Fin width → Unit, potential (hardwiredProjector event)
          (((R.parallel (rateKeyPort Rate Capacity Memory)).step
            (.inr (.round width calls))).branch r σ) =
          potential (hardwiredProjector event)
            (MatrixMap.conj (rateKeyRound Rate Capacity Memory width) σ) := by
        rw [tsum_fintype, Fintype.sum_unique]
        exact congrArg _
          (LinearMap.congr_fun (parallel_step_round_branch hardwired₀ memory₀ width calls _) σ)
      refine (congrArg (· ^ (2⁻¹ : ℝ)) hs).trans_le
        ((rpow_inv_two_potential_rateKeyRound_le event cellEvent hsub hunion hloc hupc hεtop hεc
          hardwired₀ memory₀ width hσ hσg).trans ?_)
      rw [spongeWidth_round (portOf := rateKeyPort Rate Capacity Memory)
        (isClassical := hardwiredIsClassical) (fun _ ↦ rfl), Nat.cast_zero, zero_mul, add_zero]
      exact le_rfl
  · -- Classical calls: the read and program ports.
    intro command hcommand σ hσ
    rcases command with ((port | c) | c) | ⟨width, calls⟩
    · exact absurd hcommand (by simp [parallelIsClassical, hardwiredIsClassical])
    · have hs : ∑' r : c.Result, potential (hardwiredProjector event)
          ((R.step (.inl (.inr c))).branch r σ) =
          ∑' r : c.Result, potential (hardwiredProjector event)
            (MatrixMap.conj (readPortKraus c r) σ) :=
        tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_read]; rfl
      exact hs.trans_le (hread c σ hσ)
    · have hs : ∑' r : c.Result, potential (hardwiredProjector event)
          ((R.step (.inr c)).branch r σ) =
          ∑' r : c.Result, potential (hardwiredProjector event)
            (MatrixMap.conj (programPortKraus c r) σ) :=
        tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_program]; rfl
      exact hs.trans_le (hprogram c σ hσ)
    · exact absurd hcommand (by simp [parallelIsClassical])

/-- **The event bound of the parallel hardwired runtime**, squared:
`w ≤ (√(6 ε · depth · queries) + √(∑ cost))²`. -/
theorem eventWeight_spongeHardwiredRuntime_parallel_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (cellEvent : Capacity → Set (HardwiredRegister Rate Capacity Memory))
    [∀ capacity, DecidablePred (· ∈ cellEvent capacity)]
    (hsub : ∀ capacity, cellEvent capacity ⊆ event)
    (hunion : ∀ s ∈ event, ∃ capacity, s ∈ cellEvent capacity)
    (hloc : ∀ capacity (s s' : HardwiredRegister Rate Capacity Memory),
      s'.1.2.2 capacity = s.1.2.2 capacity → s'.1.1 = s.1.1 → s'.1.2.1 = s.1.2.1 → s'.2 = s.2 →
      (s' ∈ cellEvent capacity ↔ s ∈ cellEvent capacity))
    (hupc : ∀ capacity hardwired memory,
      UpwardClosed (eventSlice (cellEvent capacity) hardwired memory))
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory))
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (hempty : hardwiredStart hardwired₀ memory₀ ∉ event) {queries depth classicalCalls : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hεc : ∀ capacity hardwired memory, FreshCellBound
      (eventSlice (cellEvent capacity) hardwired memory) (queries + classicalCalls + 1) ε)
    (hε : ∀ hardwired memory,
      FreshCellBound (eventSlice event hardwired memory) (queries + classicalCalls + 1) ε)
    (readCost : ReadPort Rate Capacity Memory →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (programCost : ProgramPort Rate Capacity →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (hread : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (readPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + readCost port σ)
    (hprogram : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (programPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + programCost port σ)
    (I : L.Interp)
    (x : QuantumComp L (parallelSpec (hardwiredSpec Rate Capacity Memory)
      (rateKeyPort Rate Capacity Memory)) W A)
    (hxq : IFreeM.IsChargeBound x
      (portCharge (spongeWidth (rateKeyPort Rate Capacity Memory) hardwiredIsClassical)) queries)
    (hxd : IFreeM.IsChargeBound x
      (portCharge (spongeRounds (rateKeyPort Rate Capacity Memory) hardwiredIsClassical)) depth)
    (hxK : IFreeM.IsChargeBound x
      (portCharge (classicalCount (rateKeyPort Rate Capacity Memory) hardwiredIsClassical))
      classicalCalls)
    (ρ : SubState A) :
    ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).parallel
        (rateKeyPort Rate Capacity Memory)).eventWeight I (hardwiredProjector event) x
        (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ≤
      ((6 * ε * depth * queries) ^ (2⁻¹ : ℝ) +
        ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).parallel
          (rateKeyPort Rate Capacity Memory)).totalWeight I
          (parallelWeight (rateKeyPort Rate Capacity Memory) (hardwiredCost readCost programCost))
          x (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ^
            (2⁻¹ : ℝ)) ^ 2 := by
  have h := ENNReal.rpow_le_rpow (rpow_inv_two_eventWeight_spongeHardwiredRuntime_parallel_le
    event cellEvent hsub hunion hloc hupc hup hardwired₀ memory₀ hempty hεtop hεc hε readCost
    programCost hread hprogram I x hxq hxd hxK ρ) (by norm_num : (0 : ℝ) ≤ 2)
  rwa [rpow_inv_two_rpow_two, ENNReal.rpow_two] at h

/-! ## The parallel hardwired runtime extended by classical ports -/

section extended

open _root_.Quantum.SubInstrument in
private theorem branch_relabel_bind_pure_of_ne' {S' T : Type*} [Fintype S'] [Fintype T]
    [DecidableEq S'] [DecidableEq T] {α : Type*} (e : S' ≃ T) {a b : α} (h : a ≠ b) :
    ((relabel e).bind fun _ ↦ SubInstrument.pure b).branch a = 0 := by
  rw [DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_of_ne h, LinearMap.zero_comp]

open _root_.Quantum.SubInstrument in
/-- **A round of Kraus steps is a Kraus map**, with Kraus operators needed only at the ports of
the round. -/
theorem branch_roundStep_of_conj_on {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec)
    (kraus : ∀ port, spec.Result port → Matrix (spec.Out port × R.D) (spec.In port × R.D) ℂ) :
    ∀ {width : ℕ} (calls : Fin width → spec.Port),
      (∀ i r, (R.step (calls i)).branch r = MatrixMap.conj (kraus (calls i) r)) →
      ∀ results : RoundResult spec calls,
        (R.roundStep calls).branch results = MatrixMap.conj (R.roundKraus kraus calls results)
  | 0, calls, _, results => by
    obtain rfl : results = finZeroElim := funext fun i ↦ i.elim0
    rw [roundStep_zero, SubInstrument.map_eq_bind_pure, DSubInstrument.branch_bind_unit,
      SubInstrument.branch_pure_self, LinearMap.id_comp, branch_relabel]
    rfl
  | width + 1, calls, hkraus, results => by
    have hz : ∀ r results', (r ≠ results 0 ∨ results' ≠ Fin.tail results) →
        ((relabel (R.roundJoin calls)).bind fun _ ↦
          SubInstrument.pure (Fin.cons (α := fun i ↦ spec.Result (calls i)) r results')).branch
            results = 0 := by
      intro r results' h
      refine branch_relabel_bind_pure_of_ne' _ fun he ↦ ?_
      rcases h with h | h
      · exact h ((Fin.cons_zero _ _).symm.trans (congrFun he 0).symm)
      · exact h ((Fin.tail_cons _ _).symm.trans (congrArg Fin.tail he).symm)
    refine LinearMap.ext fun ρ ↦ ?_
    rw [roundStep_succ, DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
      DSubInstrument.branch_bind_apply, tsum_eq_single (results 0) fun r hr ↦ ?_]
    · rw [DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
        DSubInstrument.branch_bind_apply, tsum_eq_single (Fin.tail results) fun results' h ↦ ?_]
      · rw [Fin.cons_self_tail, DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self,
          LinearMap.id_comp, DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply,
          hkraus 0 (results 0), branch_roundStep_of_conj_on R kraus (fun i ↦ calls i.succ)
            (fun i r ↦ hkraus i.succ r), MatrixMap.amplify_conj, MatrixMap.amplify_conj,
          branch_relabel, branch_relabel, branch_relabel, roundKraus]
        simp only [MatrixMap.conj_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      · rw [hz _ _ (.inr h), LinearMap.zero_apply]
    · simp only [DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
        DSubInstrument.branch_bind_apply, fun results' ↦ hz r results' (.inl hr),
        LinearMap.zero_apply, tsum_zero]

variable {extra : QuantumOracleSpec.{0, 0}}

variable (Rate Capacity Memory extra) in
/-- The rounds of the extended runtime are rounds of the port `rateKey`. -/
abbrev extendedRateKeyPort : Unit → ((hardwiredSpec Rate Capacity Memory).sum extra).Port :=
  fun _ ↦ .inl (.inl (.inl .rateKey))

variable (Rate Capacity Memory extra) in
/-- The classical ports of the extended signature: those of `hardwiredSpec` and the added
ones. -/
def hardwiredExtendedIsClassical : ((hardwiredSpec Rate Capacity Memory).sum extra).Port → Bool
  | .inl port => hardwiredIsClassical port
  | .inr _ => true

/-- The classical costs on the ports of the extended runtime. -/
def hardwiredExtendedCost {D : Type} [Fintype D]
    (readCost : ReadPort Rate Capacity Memory → Matrix (Unit × D) (Unit × D) ℂ → ℝ≥0∞)
    (programCost : ProgramPort Rate Capacity → Matrix (Unit × D) (Unit × D) ℂ → ℝ≥0∞)
    (extraCost : ∀ port : extra.Port, Matrix (extra.In port × D) (extra.In port × D) ℂ → ℝ≥0∞) :
    ∀ port, Matrix (((hardwiredSpec Rate Capacity Memory).sum extra).In port × D)
      (((hardwiredSpec Rate Capacity Memory).sum extra).In port × D) ℂ → ℝ≥0∞
  | .inl port => hardwiredCost readCost programCost port
  | .inr port => extraCost port

variable (Rate Capacity) in
/-- Kraus operators of the hardwired ports of the extended runtime (`0` on the added ports). -/
noncomputable def hardwiredExtendedKraus (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) :
    ∀ port : ((hardwiredSpec Rate Capacity Memory).sum extra).Port,
      ((hardwiredSpec Rate Capacity Memory).sum extra).Result port →
      Matrix (((hardwiredSpec Rate Capacity Memory).sum extra).Out port ×
          HardwiredRegister Rate Capacity Memory)
        (((hardwiredSpec Rate Capacity Memory).sum extra).In port ×
          HardwiredRegister Rate Capacity Memory) ℂ
  | .inl port, r => hardwiredKraus Rate Capacity hardwired₀ memory₀ port r
  | .inr _, _ => 0

/-- A round of one key port of the extended runtime is the product of its calls on the
slots. -/
theorem roundKraus_extend (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (extraStep : ∀ port : extra.Port,
      SubInstrument (extra.In port × QReg.of (HardwiredRegister Rate Capacity Memory))
        (extra.Out port × QReg.of (HardwiredRegister Rate Capacity Memory)) (extra.Result port))
    (port : SpongeKeyPort) :
    ∀ {width : ℕ} (results : RoundResult ((hardwiredSpec Rate Capacity Memory).sum extra)
      (fun _ : Fin width ↦
        (.inl (.inl (.inl port)) : ((hardwiredSpec Rate Capacity Memory).sum extra).Port))),
      ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).extend extraStep).roundKraus
          (hardwiredExtendedKraus Rate Capacity hardwired₀ memory₀)
          (fun _ : Fin width ↦
            (.inl (.inl (.inl port)) : ((hardwiredSpec Rate Capacity Memory).sum extra).Port))
          results =
        roundProduct (fun j : Fin width ↦
          slotLift (Slot := spongeKeyRegister Rate Capacity port)
            (Register := HardwiredRegister Rate Capacity Memory) j
            ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port))
  | 0, results => by
      simp only [QuantumRuntime.roundKraus]
      rw [roundProduct_zero]
      refine (congrArg basisMatrix (funext fun y ↦ ?_)).trans basisMatrix_id
      exact Prod.ext (funext fun i ↦ i.elim0) rfl
  | width + 1, results => by
      simp only [QuantumRuntime.roundKraus]
      rw [roundKraus_extend hardwired₀ memory₀ extraStep port (Fin.tail results)]
      exact roundProduct_succ_slotLift _

/-- The step of a round of the extended parallel runtime. -/
theorem parallel_extend_step_round_branch (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory)
    (extraStep : ∀ port : extra.Port,
      SubInstrument (extra.In port × QReg.of (HardwiredRegister Rate Capacity Memory))
        (extra.Out port × QReg.of (HardwiredRegister Rate Capacity Memory)) (extra.Result port))
    (width : ℕ) (calls : Fin width → Unit)
    (results : RoundResult ((hardwiredSpec Rate Capacity Memory).sum extra)
      fun i ↦ extendedRateKeyPort Rate Capacity Memory extra (calls i)) :
    ((((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).extend extraStep).parallel
        (extendedRateKeyPort Rate Capacity Memory extra)).step
          (.inr (.round width calls))).branch results =
      MatrixMap.conj (rateKeyRound Rate Capacity Memory width) := by
  have h := branch_roundStep_of_conj_on
    ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).extend extraStep)
    (hardwiredExtendedKraus Rate Capacity hardwired₀ memory₀)
    (fun _ : Fin width ↦
      (.inl (.inl (.inl .rateKey)) : ((hardwiredSpec Rate Capacity Memory).sum extra).Port))
    (fun _ r ↦ spongeHardwiredRuntime_step_branch hardwired₀ memory₀ (.inl (.inl .rateKey)) r)
    results
  rw [roundKraus_extend] at h
  exact h

/-- **The event bound of the parallel hardwired runtime extended by classical ports.** As
`rpow_inv_two_eventWeight_spongeHardwiredRuntime_parallel_le`, for the hardwired runtime (written
with its initial state `init₀` and steps `step₀`) extended by the ports `extra`, which are
classical calls raising the grade by at most one (`hgrade`) at costs `extraCost` (`hextra`);
`classicalCalls` counts them with the read and program calls. -/
theorem rpow_inv_two_eventWeight_extend_parallel_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (cellEvent : Capacity → Set (HardwiredRegister Rate Capacity Memory))
    [∀ capacity, DecidablePred (· ∈ cellEvent capacity)]
    (hsub : ∀ capacity, cellEvent capacity ⊆ event)
    (hunion : ∀ s ∈ event, ∃ capacity, s ∈ cellEvent capacity)
    (hloc : ∀ capacity (s s' : HardwiredRegister Rate Capacity Memory),
      s'.1.2.2 capacity = s.1.2.2 capacity → s'.1.1 = s.1.1 → s'.1.2.1 = s.1.2.1 → s'.2 = s.2 →
      (s' ∈ cellEvent capacity ↔ s ∈ cellEvent capacity))
    (hupc : ∀ capacity hardwired memory,
      UpwardClosed (eventSlice (cellEvent capacity) hardwired memory))
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory))
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (hempty : hardwiredStart hardwired₀ memory₀ ∉ event) {queries depth classicalCalls : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hεc : ∀ capacity hardwired memory, FreshCellBound
      (eventSlice (cellEvent capacity) hardwired memory) (queries + classicalCalls + 1) ε)
    (hε : ∀ hardwired memory,
      FreshCellBound (eventSlice event hardwired memory) (queries + classicalCalls + 1) ε)
    (readCost : ReadPort Rate Capacity Memory →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (programCost : ProgramPort Rate Capacity →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (hread : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (readPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + readCost port σ)
    (hprogram : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (programPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + programCost port σ)
    (init₀ : SubState (QReg.of (HardwiredRegister Rate Capacity Memory)))
    (step₀ : ∀ port, SubInstrument
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).Out port ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).Result port))
    (hinit₀ : init₀ = (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init)
    (hstep₀ : step₀ = (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step)
    (extraStep : ∀ port : extra.Port,
      SubInstrument (extra.In port × QReg.of (HardwiredRegister Rate Capacity Memory))
        (extra.Out port × QReg.of (HardwiredRegister Rate Capacity Memory)) (extra.Result port))
    (extraCost : ∀ port : extra.Port,
      Matrix (extra.In port × QReg.of (HardwiredRegister Rate Capacity Memory))
        (extra.In port × QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ → ℝ≥0∞)
    (hgrade : ∀ port r n
      (σ : Matrix (extra.In port × QReg.of (HardwiredRegister Rate Capacity Memory))
        (extra.In port × QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ),
      QuerySupportedOn (fun q : extra.In port × QReg.of (HardwiredRegister Rate Capacity Memory) ↦
        databaseGrade q.2.1) (Set.Iic n) σ →
      QuerySupportedOn (fun q : extra.Out port × QReg.of (HardwiredRegister Rate Capacity Memory) ↦
        databaseGrade q.2.1) (Set.Iic (n + 1)) ((extraStep port).branch r σ))
    (hextra : ∀ port σ, σ.PosSemidef →
      ∑' r, potential (hardwiredProjector event) ((extraStep port).branch r σ) ≤
        potential (hardwiredProjector event) σ + extraCost port σ)
    (I : L.Interp)
    (x : QuantumComp L (parallelSpec ((hardwiredSpec Rate Capacity Memory).sum extra)
      (extendedRateKeyPort Rate Capacity Memory extra)) W A)
    (hxq : IFreeM.IsChargeBound x (portCharge (spongeWidth
      (extendedRateKeyPort Rate Capacity Memory extra)
      (hardwiredExtendedIsClassical Rate Capacity Memory extra))) queries)
    (hxd : IFreeM.IsChargeBound x (portCharge (spongeRounds
      (extendedRateKeyPort Rate Capacity Memory extra)
      (hardwiredExtendedIsClassical Rate Capacity Memory extra))) depth)
    (hxK : IFreeM.IsChargeBound x (portCharge (classicalCount
      (extendedRateKeyPort Rate Capacity Memory extra)
      (hardwiredExtendedIsClassical Rate Capacity Memory extra))) classicalCalls)
    (ρ : SubState A) :
    (((QuantumRuntime.mk _ init₀ step₀).extend extraStep).parallel
        (extendedRateKeyPort Rate Capacity Memory extra)).eventWeight I
        (hardwiredProjector event) x (ρ.matrix ⊗ₖ init₀.matrix) ^ (2⁻¹ : ℝ) ≤
      (6 * ε * depth * queries) ^ (2⁻¹ : ℝ) +
        (((QuantumRuntime.mk _ init₀ step₀).extend extraStep).parallel
          (extendedRateKeyPort Rate Capacity Memory extra)).totalWeight I
          (parallelWeight (extendedRateKeyPort Rate Capacity Memory extra)
            (hardwiredExtendedCost readCost programCost extraCost)) x
          (ρ.matrix ⊗ₖ init₀.matrix) ^ (2⁻¹ : ℝ) := by
  subst hinit₀ hstep₀
  set R := spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀
  have hρ0 : (ρ.matrix ⊗ₖ R.init.matrix).PosSemidef := (ρ.prod R.init).posSemidef
  have htr : ENNReal.ofReal (ρ.matrix ⊗ₖ R.init.matrix).trace.re ≤ 1 := by
    rw [← SubState.matrix_prod]
    exact ENNReal.ofReal_le_one.mpr (ρ.prod R.init).trace_re_le_one
  have h := rpow_inv_two_tsum_potential_run_le_rounds
    ((R.extend extraStep).parallel (extendedRateKeyPort Rate Capacity Memory extra)) I
    (hardwiredProjector event)
    (parallelIsClassical (extendedRateKeyPort Rate Capacity Memory extra)
      (hardwiredExtendedIsClassical Rate Capacity Memory extra))
    (fun s : HardwiredRegister Rate Capacity Memory ↦ databaseGrade s.1)
    (spongeWidth (extendedRateKeyPort Rate Capacity Memory extra)
      (hardwiredExtendedIsClassical Rate Capacity Memory extra))
    (spongeRounds (extendedRateKeyPort Rate Capacity Memory extra)
      (hardwiredExtendedIsClassical Rate Capacity Memory extra)) (fun _ ↦ 0)
    (fun command ↦ spongeWidth (extendedRateKeyPort Rate Capacity Memory extra)
      (hardwiredExtendedIsClassical Rate Capacity Memory extra) command +
      classicalCount (extendedRateKeyPort Rate Capacity Memory extra)
        (hardwiredExtendedIsClassical Rate Capacity Memory extra) command)
    ?_ (6 * ε) 0 (queries + classicalCalls) (fun command _ ↦ spongeWidth_eq_zero_or command) ?_
    (parallelWeight (extendedRateKeyPort Rate Capacity Memory extra)
      (hardwiredExtendedCost readCost programCost extraCost)) ?_ x
    queries depth 0 (queries + classicalCalls) 0 hxq hxd (isChargeBound_zero_portCharge x)
    (isChargeBound_portCharge_add _ _ x hxq hxK) (by omega) hρ0
    (querySupportedOn_hardwiredStart hardwired₀ memory₀ ρ)
  · exact (le_of_eq (congrArg (· ^ (2⁻¹ : ℝ)) (eventWeight_eq_tsum_potential
      ((R.extend extraStep).parallel (extendedRateKeyPort Rate Capacity Memory extra)) I
      (hardwiredProjector event) x (ρ.matrix ⊗ₖ R.init.matrix)))).trans
      (rpow_inv_two_rounds_finish
        (potential_hardwiredStart_eq_zero event hardwired₀ memory₀ hempty ρ) htr h)
  · -- Grades: a single call raises the grade by one, a round by its width.
    intro command r n σ hσ
    rcases command with command | ⟨width, calls⟩
    · have he := spongeWidth_add_classicalCount_inl
        (portOf := extendedRateKeyPort Rate Capacity Memory extra)
        (isClassical := hardwiredExtendedIsClassical Rate Capacity Memory extra) command
      rcases command with port | port
      · exact (querySupportedOn_spongeHardwiredRuntime_step hardwired₀ memory₀ port r n σ hσ).mono
          (Set.Iic_subset_Iic.mpr (by omega))
      · exact (hgrade port r n σ hσ).mono (Set.Iic_subset_Iic.mpr (by omega))
    · have hb := LinearMap.congr_fun
        (parallel_extend_step_round_branch hardwired₀ memory₀ extraStep width calls r) σ
      refine (congrArg (QuerySupportedOn _ _) hb).mpr ?_
      have hw := spongeWidth_round (portOf := extendedRateKeyPort Rate Capacity Memory extra)
        (isClassical := hardwiredExtendedIsClassical Rate Capacity Memory extra) (fun _ ↦ rfl)
        width calls
      have hc := classicalCount_round (portOf := extendedRateKeyPort Rate Capacity Memory extra)
        (isClassical := hardwiredExtendedIsClassical Rate Capacity Memory extra) (fun _ ↦ rfl)
        width calls
      exact QuerySupportedOn.conj hσ fun y' y hK hy ↦ by
        have := databaseGrade_le_of_rateKeyRound_ne_zero hardwired₀ memory₀ y y' hK
        simp only [Set.mem_Iic] at hy ⊢
        omega
  · -- Quantum calls: single key calls and rounds of `rateKey`.
    intro command hcommand σ hσ hσg
    rcases command with (((port | c) | c) | port) | ⟨width, calls⟩
    · have hs : ∑' r : Unit, potential (hardwiredProjector event)
          ((R.step (.inl (.inl port))).branch r σ) =
          potential (hardwiredProjector event)
            (MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port) σ) := by
        rw [tsum_fintype, Fintype.sum_unique, spongeHardwiredRuntime_step_sponge]
        rfl
      have h1 : (spongeWidth (extendedRateKeyPort Rate Capacity Memory extra)
          (hardwiredExtendedIsClassical Rate Capacity Memory extra)
          (.inl (.inl (.inl (.inl port)))) : ℝ≥0∞) = 1 := by
        simp [spongeWidth, widthCharge, hardwiredExtendedIsClassical, hardwiredIsClassical]
      refine (congrArg (· ^ (2⁻¹ : ℝ)) hs).trans_le
        ((rpow_inv_two_potential_spongeHardwired_le event hup hεtop hε hardwired₀ memory₀ port hσ
          hσg).trans ?_)
      rw [h1, mul_one, Nat.cast_zero, zero_mul, add_zero]
      exact le_rfl
    · exact absurd hcommand
        (by simp [parallelIsClassical, hardwiredExtendedIsClassical, hardwiredIsClassical])
    · exact absurd hcommand
        (by simp [parallelIsClassical, hardwiredExtendedIsClassical, hardwiredIsClassical])
    · exact absurd hcommand (by simp [parallelIsClassical, hardwiredExtendedIsClassical])
    · have hs : ∑' r : Fin width → Unit, potential (hardwiredProjector event)
          ((((R.extend extraStep).parallel (extendedRateKeyPort Rate Capacity Memory extra)).step
            (.inr (.round width calls))).branch r σ) =
          potential (hardwiredProjector event)
            (MatrixMap.conj (rateKeyRound Rate Capacity Memory width) σ) := by
        rw [tsum_fintype, Fintype.sum_unique]
        exact congrArg _ (LinearMap.congr_fun
          (parallel_extend_step_round_branch hardwired₀ memory₀ extraStep width calls _) σ)
      refine (congrArg (· ^ (2⁻¹ : ℝ)) hs).trans_le
        ((rpow_inv_two_potential_rateKeyRound_le event cellEvent hsub hunion hloc hupc hεtop hεc
          hardwired₀ memory₀ width hσ hσg).trans ?_)
      rw [spongeWidth_round (portOf := extendedRateKeyPort Rate Capacity Memory extra)
        (isClassical := hardwiredExtendedIsClassical Rate Capacity Memory extra) (fun _ ↦ rfl),
        Nat.cast_zero, zero_mul, add_zero]
      exact le_rfl
  · -- Classical calls: the read, program and added ports.
    intro command hcommand σ hσ
    rcases command with (((port | c) | c) | port) | ⟨width, calls⟩
    · exact absurd hcommand
        (by simp [parallelIsClassical, hardwiredExtendedIsClassical, hardwiredIsClassical])
    · have hs : ∑' r : c.Result, potential (hardwiredProjector event)
          ((R.step (.inl (.inr c))).branch r σ) =
          ∑' r : c.Result, potential (hardwiredProjector event)
            (MatrixMap.conj (readPortKraus c r) σ) :=
        tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_read]; rfl
      exact hs.trans_le (hread c σ hσ)
    · have hs : ∑' r : c.Result, potential (hardwiredProjector event)
          ((R.step (.inr c)).branch r σ) =
          ∑' r : c.Result, potential (hardwiredProjector event)
            (MatrixMap.conj (programPortKraus c r) σ) :=
        tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_program]; rfl
      exact hs.trans_le (hprogram c σ hσ)
    · exact hextra port σ hσ
    · exact absurd hcommand (by simp [parallelIsClassical])

end extended

end parallel

end leanSphincs.Quantum.Parallel

end
