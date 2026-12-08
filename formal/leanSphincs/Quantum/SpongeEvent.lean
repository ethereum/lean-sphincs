module

public import leanSphincs.Quantum.SpongeCompressed
public import VCVio.Quantum.VC.Proof.Offline
public import VCVio.Quantum.Oracle.Compressed.BinaryPartition
public import VCVio.Quantum.Oracle.Compressed.ProjectorEvent
public import VCVio.Quantum.Comp.Potential
public import VCVio.Quantum.Comp.GradedRuntime

@[expose] public section

/-!
# An upward-closed database event against the three compressed oracles

Slice T3 of `quantum-security/qrpm-design.md` (§3.3, G3), the one-cell transition bound. The
transition-capacity bound of Chung, Fehr, Huang and Liao (*On the compressed-oracle technique,
and post-quantum security of proofs of sequential work*, Eurocrypt 2021) for one event, on the
three compressed oracles of `spongeCompressedRuntime`. Let `event` be a set of database triples
that is upward closed (`UpwardClosed`: filling an empty cell never leaves `event`) and does not
contain the empty triple. If, for every call `n < queries`, filling one empty cell of one
database of a triple outside `event` whose databases have at most `n` entries lands in `event`
for at most a fraction `ε n` of the answers (`FreshCellBound event (n + 1) (ε n)`), then a
program making at most `queries` calls in total ends with the database register in `event` with
weight at most `(∑_{n < queries} √(6 ε n))²`
(`rpow_inv_two_eventWeight_spongeCompressedRuntime_le`); with one `ε` for all calls, at most
`6 queries² ε` (`eventWeight_spongeCompressedRuntime_le`).
The constant `6` is the one that appears in the design note's round bound `√(6 · width · ε)`.

The proof: the square root of the final event weight is at most the sum, over the calls, of the
square roots of the weights of the commutators `[1 ⊗ Q_event, U_port]` at the actual call inputs
(`Quantum.QuantumRuntime.rpow_inv_two_eventWeight_le_commutators`). At the `n`-th call every
database has at most `n` entries. A port acts block-diagonally on the other two databases; on
each block it is VCVio's compressed oracle, and `Q_event` restricted to the block is the projector
of a set of databases of that port, whose instability at `n + 1` is at most `ε n` by upward
closure. VCVio's commutator bound `‖[P, O^(t)]‖² ≤ 6 I(t)`
(`Quantum.l2_opNorm_labelProjector_commutator_truncatedOracle_sq_le_six_mul`) bounds each block.

Nothing in this file depends on the scheme.
-/

open Matrix OracleSpec
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Local bounds on one compressed oracle -/

section oneOracle

variable {Cell Value : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value] [DecidableEq Value]
  [AddCommGroup Value]

/-- The commutator of the compressed oracle with a label projector, on databases with at most
`n` entries, has squared norm at most `6` times the instability at `n + 1`. -/
theorem commutator_compressedOracle_sizeProjector_sq_le [UniformAnswerMeasure (Cell →ₒ Value)]
    (label : Database Cell Value → Bool) (n : ℕ) :
    ‖(labelProjector (fun m : (Cell × Value) × Database Cell Value ↦ label m.2) true *
          compressedOracle Cell Value -
        compressedOracle Cell Value *
          labelProjector (fun m : (Cell × Value) × Database Cell Value ↦ label m.2) true) *
        sizeProjector Cell Value n‖ ^ 2 ≤ 6 * (Database.instability label (n + 1)).toReal := by
  let Q := labelProjector (fun m : (Cell × Value) × Database Cell Value ↦ label m.2) true (α := ℂ)
  have he : (Q * compressedOracle Cell Value - compressedOracle Cell Value * Q) *
      sizeProjector Cell Value n =
      (Q * truncatedOracle Cell Value (n + 1) - truncatedOracle Cell Value (n + 1) * Q) *
        sizeProjector Cell Value n := by
    ext a b
    simp only [Q, labelProjector, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      sizeProjector, truncatedOracle]
    by_cases hb : b.2.size ≤ n
    · by_cases hz : compressedOracle Cell Value a b = 0
      · simp [hz]
      · have ha := (size_le_of_compressedOracle_apply_ne_zero hz).trans
          (Nat.add_le_add_right hb 1)
        simp [hb, ha, Nat.le_succ_of_le hb]
    · simp [hb]
  have hp := l2_opNorm_sizeProjector_le_one (X := Cell) (Y := Value) n
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp)) 2).trans
      (l2_opNorm_labelProjector_commutator_truncatedOracle_sq_le_six_mul label (n + 1) true)

omit [DecidableEq Value] [AddCommGroup Value] in
/-- For a labelling whose `true` class is closed under filling a cell, the instability counts only
the fillings that enter the `true` class. -/
theorem instability_le_of_fresh [UniformAnswerMeasure (Cell →ₒ Value)]
    (label : Database Cell Value → Bool) (t : ℕ) (ε : ℝ≥0∞)
    (hup : ∀ d, label d = true → ∀ a u, d a = none →
      label (Function.update d a (some u)) = true)
    (hfresh : ∀ d, label d = false → d.size < t → ∀ a, d a = none →
      ((Finset.univ.filter fun u : Value ↦
          label (Function.update d a (some u)) = true).card : ℝ≥0∞) / Fintype.card Value ≤ ε) :
    Database.instability label t ≤ ε := by
  rw [Database.instability_eq_iSup]
  refine iSup_le fun i ↦ iSup_le fun d ↦ iSup_le fun hi ↦ iSup_le fun hd ↦ iSup_le fun a ↦
    iSup_le fun ha ↦ ?_
  cases i
  · refine le_trans (le_of_eq ?_) (hfresh d hi hd a ha)
    simp only [ne_eq, Bool.not_eq_false]
  · have h : (Finset.univ.filter fun u : Value ↦
        label (Function.update d a (some u)) ≠ true) = ∅ := by
      ext u
      simp [hup d hi a u ha]
    rw [h]
    simp

/-- **One port on a block-split register.** Let a port act as the compressed oracle on its
query register and the database `d` of the split `e`, and as the identity on the rest `b`. If the
event `label`, restricted to each rest `b` whose grades are admissible (`ok b`), has instability
at `n + 1` at most `r / 6`, then the commutator of the port with the event, on grades at most
`n`, has squared norm at most `r`. -/
theorem posSemidef_port_certificate {Block Register : Type} [Fintype Block] [DecidableEq Block]
    [Fintype Register] [DecidableEq Register] [UniformAnswerMeasure (Cell →ₒ Value)]
    (e : (Cell × Value) × Register ≃ ((Cell × Value) × Database Cell Value) × Block)
    (assemble : Database Cell Value → Block → Register)
    (he : ∀ m d b, e.symm ((m, d), b) = (m, assemble d b)) (label : Register → Bool)
    (grade : Register → ℕ) (ok : Block → Prop) [DecidablePred ok] (n : ℕ)
    (hgrade : ∀ d b, grade (assemble d b) ≤ n ↔ d.size ≤ n ∧ ok b) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ b, ok b →
      6 * (Database.instability (fun d ↦ label (assemble d b)) (n + 1)).toReal ≤ r) :
    let U := onFactor e (compressedOracle Cell Value)
    let Q := (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ labelProjector label true
    let P : Matrix ((Cell × Value) × Register) ((Cell × Value) × Register) ℂ :=
      diagonal fun m ↦ if grade m.2 ≤ n then (1 : ℂ) else 0
    (r • (1 : Matrix ((Cell × Value) × Register) ((Cell × Value) × Register) ℂ) -
      ((Q * U - U * Q) * P)ᴴ * ((Q * U - U * Q) * P)).PosSemidef := by
  intro U Q P
  let Qb (b : Block) :=
    labelProjector (fun m : (Cell × Value) × Database Cell Value ↦ label (assemble m.2 b)) true
      (α := ℂ)
  let Pb (b : Block) :
      Matrix ((Cell × Value) × Database Cell Value) ((Cell × Value) × Database Cell Value) ℂ :=
    if ok b then sizeProjector Cell Value n else 0
  let Ub (_ : Block) := compressedOracle Cell Value
  have hq : Q = liftBlocks e Qb := by
    simp only [Q, labelProjector]
    rw [← diagonal_one, diagonal_kronecker_diagonal, ← liftBlocks_diagonal e]
    congr 1
    funext b
    simp only [Qb, labelProjector]
    congr 1
    funext ⟨m, d⟩
    rw [he]
    simp
  have hp : P = liftBlocks e Pb := by
    simp only [P]
    rw [← liftBlocks_diagonal e]
    congr 1
    funext b
    simp only [Pb]
    split_ifs with hb
    · rw [sizeProjector]
      congr 1
      funext ⟨m, d⟩
      rw [he]
      simp [hgrade, hb]
    · refine diagonal_eq_zero.mpr (funext fun m ↦ ?_)
      obtain ⟨m, d⟩ := m
      simp [he, hgrade, hb]
  have hu : U = liftBlocks e Ub := (liftBlocks_const e _).symm
  have hb (b : Block) :
      (r • (1 : Matrix ((Cell × Value) × Database Cell Value)
          ((Cell × Value) × Database Cell Value) ℂ) -
        ((Qb b * Ub b - Ub b * Qb b) * Pb b)ᴴ *
          ((Qb b * Ub b - Ub b * Qb b) * Pb b)).PosSemidef := by
    apply MatrixMap.posSemidef_scalar_sub_gram_of_norm_sq_le
    by_cases hb : ok b
    · have hP : Pb b = sizeProjector Cell Value n := by simp only [Pb, hb, ↓reduceIte]
      have h := commutator_compressedOracle_sizeProjector_sq_le (Cell := Cell) (Value := Value)
        (fun d ↦ label (assemble d b)) n
      rw [hP]
      exact h.trans (hr b hb)
    · have hP : Pb b = 0 := by simp only [Pb, hb, ↓reduceIte]
      rw [hP, Matrix.mul_zero, norm_zero, zero_pow two_ne_zero]
      exact hr0
  have hh := posSemidef_liftBlocks e hb
  change (liftBlocks e (r • 1 -
    (fun b ↦ (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ) * ((Qb * Ub - Ub * Qb) * Pb))).PosSemidef at hh
  rw [liftBlocks_sub, liftBlocks_smul, liftBlocks_one] at hh
  change (_ - liftBlocks e ((fun b ↦ (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ) *
    ((Qb * Ub - Ub * Qb) * Pb))).PosSemidef at hh
  rw [liftBlocks_mul, liftBlocks_adjoint, liftBlocks_mul, liftBlocks_sub,
    liftBlocks_mul, liftBlocks_mul, ← hq, ← hp, ← hu] at hh
  exact hh

end oneOracle

/-- A Gram bound on the support of `σ` bounds the weight of `C σ Cᴴ` by `r tr σ`. -/
theorem ofReal_trace_conj_le_of_certificate {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℂ) (d : n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hcert : (r • (1 : Matrix n n ℂ) - (C * diagonal d)ᴴ * (C * diagonal d)).PosSemidef)
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (hsupp : MatrixMap.conj (diagonal d) σ = σ) :
    ENNReal.ofReal (MatrixMap.conj C σ).trace.re ≤
      ENNReal.ofReal r * ENNReal.ofReal σ.trace.re := by
  have hc : MatrixMap.conj C σ = MatrixMap.conj (C * diagonal d) σ := by
    rw [MatrixMap.conj_mul, LinearMap.comp_apply, hsupp]
  rw [hc, ← ENNReal.ofReal_mul hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hcert.trace_mul_re_nonneg hσ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h
  rw [MatrixMap.trace_conj_apply]
  linarith

/-! ## Upward-closed events and fresh-cell bounds -/

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- `event` is upward closed: filling an empty cell of any of the three databases of a triple in
`event` gives a triple in `event`. -/
structure UpwardClosed (event : Set (SpongeDatabases Rate Capacity)) : Prop where
  /-- Filling a cell of `capacityKeyIn`. -/
  capacityKeyIn : ∀ databases ∈ event, ∀ block value, databases.capacityKeyIn block = none →
    databases.setCapacityKeyIn block value ∈ event
  /-- Filling a cell of `capacityKeyOut`. -/
  capacityKeyOut : ∀ databases ∈ event, ∀ rateMid value,
    databases.capacityKeyOut rateMid = none → databases.setCapacityKeyOut rateMid value ∈ event
  /-- Filling a cell of `rateKey`. -/
  rateKey : ∀ databases ∈ event, ∀ capacity value, databases.rateKey capacity = none →
    databases.setRateKey capacity value ∈ event

/-- `FreshCellBound event t ε`: for every triple `databases ∉ event` whose three databases have
fewer than `t` entries, and every empty cell of one of them, at most a fraction `ε` of the answers
put the filled triple in `event`. -/
structure FreshCellBound (event : Set (SpongeDatabases Rate Capacity)) [DecidablePred (· ∈ event)]
    (t : ℕ) (ε : ℝ≥0∞) : Prop where
  /-- Filling a cell of `capacityKeyIn` with a uniform value. -/
  capacityKeyIn : ∀ databases ∉ event, databases.capacityKeyIn.size < t →
    databases.capacityKeyOut.size < t → databases.rateKey.size < t →
    ∀ block, databases.capacityKeyIn block = none →
    ((Finset.univ.filter fun value : Capacity ↦
        databases.setCapacityKeyIn block value ∈ event).card : ℝ≥0∞) / Fintype.card Capacity ≤ ε
  /-- Filling a cell of `capacityKeyOut` with a uniform value. -/
  capacityKeyOut : ∀ databases ∉ event, databases.capacityKeyIn.size < t →
    databases.capacityKeyOut.size < t → databases.rateKey.size < t →
    ∀ rateMid, databases.capacityKeyOut rateMid = none →
    ((Finset.univ.filter fun value : Capacity ↦
        databases.setCapacityKeyOut rateMid value ∈ event).card : ℝ≥0∞) /
      Fintype.card Capacity ≤ ε
  /-- Filling a cell of `rateKey` with a uniform value. -/
  rateKey : ∀ databases ∉ event, databases.capacityKeyIn.size < t →
    databases.capacityKeyOut.size < t → databases.rateKey.size < t →
    ∀ capacity, databases.rateKey capacity = none →
    ((Finset.univ.filter fun value : Rate ↦
        databases.setRateKey capacity value ∈ event).card : ℝ≥0∞) / Fintype.card Rate ≤ ε

/-- A fresh-cell bound for databases below `t` holds below any `t' ≤ t`. -/
theorem FreshCellBound.mono {event : Set (SpongeDatabases Rate Capacity)}
    [DecidablePred (· ∈ event)] {t t' : ℕ} {ε : ℝ≥0∞} (h : FreshCellBound event t ε)
    (ht : t' ≤ t) : FreshCellBound event t' ε where
  capacityKeyIn databases hd h₁ h₂ h₃ :=
    h.capacityKeyIn databases hd (h₁.trans_le ht) (h₂.trans_le ht) (h₃.trans_le ht)
  capacityKeyOut databases hd h₁ h₂ h₃ :=
    h.capacityKeyOut databases hd (h₁.trans_le ht) (h₂.trans_le ht) (h₃.trans_le ht)
  rateKey databases hd h₁ h₂ h₃ :=
    h.rateKey databases hd (h₁.trans_le ht) (h₂.trans_le ht) (h₃.trans_le ht)

/-- The projector of the database register onto the triples in `event`; its weight on the final
state of a run is the probability that measuring the three databases gives a triple in
`event`. -/
noncomputable def databasesProjector (event : Set (SpongeDatabases Rate Capacity))
    [DecidablePred (· ∈ event)] :
    Matrix (SpongeDatabaseRegister Rate Capacity) (SpongeDatabaseRegister Rate Capacity) ℂ :=
  labelProjector
    (fun register : SpongeDatabaseRegister Rate Capacity ↦
      decide (register.toSpongeDatabases ∈ event)) true

/-- The grade of a triple: the largest number of entries of its databases. -/
def databaseGrade (register : SpongeDatabaseRegister Rate Capacity) : ℕ :=
  max register.1.size (max register.2.1.size register.2.2.size)

/-! ## The event bound -/

variable [AddCommGroup Rate] [AddCommGroup Capacity]

/-- Every port raises the grade by at most one. -/
theorem databaseGrade_le_of_spongeCompressed_U_ne_zero (port : SpongeKeyPort)
    (a a' : spongeKeyRegister Rate Capacity port) (d d' : SpongeDatabaseRegister Rate Capacity)
    (h : (spongeCompressed Rate Capacity).U port (a', d') (a, d) ≠ 0) :
    databaseGrade d' ≤ databaseGrade d + 1 := by
  obtain ⟨dIn, dOut, dRate⟩ := d
  obtain ⟨dIn', dOut', dRate'⟩ := d'
  cases port
  · change onFactor (splitCapacityKeyIn (Rate × Capacity)) (compressedOracle Rate Capacity)
      (a', (dIn', dOut', dRate')) (a, (dIn, dOut, dRate)) ≠ 0 at h
    rw [onFactor_apply] at h
    split_ifs at h with hr
    swap
    · exact absurd rfl h
    have hs := size_le_of_compressedOracle_apply_ne_zero h
    simp only [splitCapacityKeyIn, Equiv.prodAssoc_symm_apply, Prod.mk.injEq] at hr hs
    obtain ⟨rfl, rfl⟩ := hr
    simp only [databaseGrade]
    omega
  · change onFactor (splitCapacityKeyOut (Rate × Capacity)) (compressedOracle Rate Capacity)
      (a', (dIn', dOut', dRate')) (a, (dIn, dOut, dRate)) ≠ 0 at h
    rw [onFactor_apply] at h
    split_ifs at h with hr
    swap
    · exact absurd rfl h
    have hs := size_le_of_compressedOracle_apply_ne_zero h
    simp only [splitCapacityKeyOut, Equiv.coe_fn_mk, Prod.mk.injEq] at hr hs
    obtain ⟨rfl, rfl⟩ := hr
    simp only [databaseGrade]
    omega
  · change onFactor (splitRateKey (Capacity × Rate)) (compressedOracle Capacity Rate)
      (a', (dIn', dOut', dRate')) (a, (dIn, dOut, dRate)) ≠ 0 at h
    rw [onFactor_apply] at h
    split_ifs at h with hr
    swap
    · exact absurd rfl h
    have hs := size_le_of_compressedOracle_apply_ne_zero h
    simp only [splitRateKey, Equiv.coe_fn_mk, Prod.mk.injEq] at hr hs
    obtain ⟨rfl, rfl⟩ := hr
    simp only [databaseGrade]
    omega

/-- The per-port certificate at the `n`-th call, with rate `6 ε`. -/
theorem posSemidef_spongeCompressed_certificate (event : Set (SpongeDatabases Rate Capacity))
    [DecidablePred (· ∈ event)] (hup : UpwardClosed event) {n : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : FreshCellBound event (n + 1) ε) (port : SpongeKeyPort) :
    let U := (spongeCompressed Rate Capacity).U port
    let Q := (1 : Matrix (spongeKeyRegister Rate Capacity port)
      (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ databasesProjector event
    let P : Matrix (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity)
      (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity) ℂ :=
      diagonal fun m ↦ if databaseGrade m.2 ≤ n then (1 : ℂ) else 0
    ((6 * ε.toReal) •
      (1 : Matrix (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity)
        (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity) ℂ) -
      ((Q * U - U * Q) * P)ᴴ * ((Q * U - U * Q) * P)).PosSemidef := by
  have hr0 : 0 ≤ 6 * ε.toReal := by positivity
  cases port
  · let _ : UniformAnswerMeasure (Rate →ₒ Capacity) := UniformAnswerMeasure.ofFiniteNonempty _
    refine posSemidef_port_certificate (splitCapacityKeyIn (Rate × Capacity))
      (fun d b ↦ (d, b.1, b.2)) (fun _ _ _ ↦ rfl)
      (fun register : SpongeDatabaseRegister Rate Capacity ↦
        decide (register.toSpongeDatabases ∈ event))
      databaseGrade (fun b ↦ b.1.size ≤ n ∧ b.2.size ≤ n) n
      (fun d b ↦ by simp only [databaseGrade, max_le_iff]) hr0 fun b hb ↦ ?_
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hεtop
      (instability_le_of_fresh _ _ _ (fun d hd block value hblock ↦ ?_)
        fun d hd hsize block hblock ↦ ?_))
      (by norm_num)
    · simp only [decide_eq_true_eq] at hd ⊢
      exact hup.capacityKeyIn _ hd block value hblock
    · simp only [decide_eq_true_eq]
      exact hε.capacityKeyIn ⟨d, b.1, b.2⟩
        (fun h ↦ by simp [SpongeDatabaseRegister.toSpongeDatabases, h] at hd) hsize
        (Nat.lt_succ_of_le hb.1) (Nat.lt_succ_of_le hb.2) block hblock
  · let _ : UniformAnswerMeasure (Rate →ₒ Capacity) := UniformAnswerMeasure.ofFiniteNonempty _
    refine posSemidef_port_certificate (splitCapacityKeyOut (Rate × Capacity))
      (fun d b ↦ (b.1, d, b.2)) (fun _ _ _ ↦ rfl)
      (fun register : SpongeDatabaseRegister Rate Capacity ↦
        decide (register.toSpongeDatabases ∈ event))
      databaseGrade (fun b ↦ b.1.size ≤ n ∧ b.2.size ≤ n) n
      (fun d b ↦ by simp only [databaseGrade, max_le_iff]; tauto) hr0 fun b hb ↦ ?_
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hεtop
      (instability_le_of_fresh _ _ _ (fun d hd rateMid value hrateMid ↦ ?_)
        fun d hd hsize rateMid hrateMid ↦ ?_))
      (by norm_num)
    · simp only [decide_eq_true_eq] at hd ⊢
      exact hup.capacityKeyOut _ hd rateMid value hrateMid
    · simp only [decide_eq_true_eq]
      exact hε.capacityKeyOut ⟨b.1, d, b.2⟩
        (fun h ↦ by simp [SpongeDatabaseRegister.toSpongeDatabases, h] at hd)
        (Nat.lt_succ_of_le hb.1) hsize (Nat.lt_succ_of_le hb.2) rateMid hrateMid
  · let _ : UniformAnswerMeasure (Capacity →ₒ Rate) := UniformAnswerMeasure.ofFiniteNonempty _
    refine posSemidef_port_certificate (splitRateKey (Capacity × Rate))
      (fun d b ↦ (b.1, b.2, d)) (fun _ _ _ ↦ rfl)
      (fun register : SpongeDatabaseRegister Rate Capacity ↦
        decide (register.toSpongeDatabases ∈ event))
      databaseGrade (fun b ↦ b.1.size ≤ n ∧ b.2.size ≤ n) n
      (fun d b ↦ by simp only [databaseGrade, max_le_iff]; tauto) hr0 fun b hb ↦ ?_
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hεtop
      (instability_le_of_fresh _ _ _ (fun d hd capacity value hcapacity ↦ ?_)
        fun d hd hsize capacity hcapacity ↦ ?_))
      (by norm_num)
    · simp only [decide_eq_true_eq] at hd ⊢
      exact hup.rateKey _ hd capacity value hcapacity
    · simp only [decide_eq_true_eq]
      exact hε.rateKey ⟨b.1, b.2, d⟩
        (fun h ↦ by simp [SpongeDatabaseRegister.toSpongeDatabases, h] at hd)
        (Nat.lt_succ_of_le hb.1) (Nat.lt_succ_of_le hb.2) hsize capacity hcapacity

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- The empty triple, as a value of `SpongeDatabases`. -/
abbrev emptyDatabases (Rate Capacity : Type) : SpongeDatabases Rate Capacity :=
  ⟨Database.empty, Database.empty, Database.empty⟩

/-- **The event bound, per call.** For an upward-closed set `event` of database triples without
the empty triple, and a program over `spongeKeySpec` making at most `queries` calls in total, if
at the `n`-th call (`n < queries`) a fresh cell enters `event` with probability at most `ε n`
(`FreshCellBound event (n + 1) (ε n)`), the weight of the final database register on `event`
satisfies `√w ≤ ∑_{n < queries} √(6 ε n)`. -/
theorem rpow_inv_two_eventWeight_spongeCompressedRuntime_le
    (event : Set (SpongeDatabases Rate Capacity)) [DecidablePred (· ∈ event)]
    (hup : UpwardClosed event) (hempty : emptyDatabases Rate Capacity ∉ event) {queries : ℕ}
    (ε : ℕ → ℝ≥0∞) (hε : ∀ n < queries, FreshCellBound event (n + 1) (ε n)) (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (hx : x.IsTotalQueryBound queries)
    (ρ : SubState A) :
    (spongeCompressedRuntime Rate Capacity).eventWeight I (databasesProjector event) x
        (ρ.matrix ⊗ₖ (spongeCompressedRuntime Rate Capacity).init.matrix) ^ (2⁻¹ : ℝ) ≤
      ∑ n ∈ Finset.range queries, (6 * ε n) ^ (2⁻¹ : ℝ) := by
  have hq := isStarProjection_labelProjector (α := ℂ)
    (fun register : SpongeDatabaseRegister Rate Capacity ↦
      decide (register.toSpongeDatabases ∈ event)) true
  have hρ0 : (ρ.matrix ⊗ₖ (spongeCompressed Rate Capacity).init.matrix).PosSemidef :=
    (ρ.prod (spongeCompressed Rate Capacity).init).posSemidef
  have hzero : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ databasesProjector event)
      (ρ.matrix ⊗ₖ (SubState.basis ((Database.empty : Database Rate Capacity),
        (Database.empty : Database Rate Capacity),
        (Database.empty : Database Capacity Rate))).matrix) = 0 := by
    have hz : databasesProjector event * (SubState.basis ((Database.empty : Database Rate Capacity),
        (Database.empty : Database Rate Capacity),
        (Database.empty : Database Capacity Rate))).matrix = 0 := by
      rw [databasesProjector, labelProjector, SubState.matrix_basis]
      ext a b
      rw [diagonal_mul, Matrix.single_apply]
      by_cases h : ((Database.empty : Database Rate Capacity),
          (Database.empty : Database Rate Capacity),
          (Database.empty : Database Capacity Rate)) = a ∧
          ((Database.empty : Database Rate Capacity), (Database.empty : Database Rate Capacity),
          (Database.empty : Database Capacity Rate)) = b
      · rcases h with ⟨rfl, rfl⟩
        simp [SpongeDatabaseRegister.toSpongeDatabases, hempty]
      · simp [h]
    rw [MatrixMap.conj_apply, ← mul_kronecker_mul, hz, kronecker_zero, Matrix.zero_mul]
  have hgrade : QuerySupportedOn
      (fun m : A × SpongeDatabaseRegister Rate Capacity ↦ databaseGrade m.2) (Set.Iic 0)
      (ρ.matrix ⊗ₖ (SubState.basis ((Database.empty : Database Rate Capacity),
        (Database.empty : Database Rate Capacity),
        (Database.empty : Database Capacity Rate))).matrix) := by
    intro m m' hm
    rw [SubState.matrix_basis, kroneckerMap_apply] at hm
    have h := right_ne_zero_of_mul hm
    rw [Matrix.single_apply] at h
    split_ifs at h with he
    · constructor <;> simp [← he.1, ← he.2, databaseGrade, Database.size_empty]
    · exact False.elim (h rfl)
  have hhyb := QuantumRuntime.rpow_inv_two_eventWeight_le_commutators I
    (spongeCompressed Rate Capacity).toRuntime_step_branch (Q := databasesProjector event)
    (by exact hq.isSelfAdjoint) (by exact hq.isIdempotentElem)
    (spongeCompressed Rate Capacity).init x hρ0 (by exact hzero)
  refine hhyb.trans ?_
  rw [tsum_eq_sum (s := Finset.range queries) fun j hj ↦ by
    rw [QuantumRuntime.queryWeight_eq_zero_of_isTotalQueryBound _ I hx (by simpa using hj),
      ENNReal.zero_rpow_of_pos (by norm_num)]]
  refine Finset.sum_le_sum fun j hj ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hjT := Finset.mem_range.mp hj
  by_cases htop : ε j = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hr0 : (0 : ℝ) ≤ 6 * (ε j).toReal := by positivity
  refine (QuantumRuntime.queryWeight_mono_of_grade _ I databaseGrade
    (w' := fun _ σ ↦ ENNReal.ofReal (6 * (ε j).toReal) * ENNReal.ofReal σ.trace.re)
    (by
      exact (spongeCompressed Rate Capacity).querySupportedOn_toRuntime_step databaseGrade
        databaseGrade_le_of_spongeCompressed_U_ne_zero)
    x hρ0 0 j (by exact hgrade) fun port σ hσ hsupp ↦ ?_).trans ?_
  · rw [QuantumRuntime.krausWeight, tsum_fintype, Fintype.sum_unique]
    refine ofReal_trace_conj_le_of_certificate _ _ hr0
      (by exact posSemidef_spongeCompressed_certificate event hup htop (hε j hjT) port) hσ ?_
    refine hsupp.conj_diagonal_eq_self fun m hm ↦ ?_
    rw [zero_add] at hm
    simp [Set.mem_Iic.mp hm]
  · rw [QuantumRuntime.queryWeight_const_mul]
    calc ENNReal.ofReal (6 * (ε j).toReal) * _
        ≤ ENNReal.ofReal (6 * (ε j).toReal) *
            ENNReal.ofReal (ρ.matrix ⊗ₖ (spongeCompressed Rate Capacity).init.matrix).trace.re := by
          gcongr
          exact QuantumRuntime.queryWeight_le_ofReal_trace _ I (fun _ _ _ ↦ le_rfl) x hρ0 j
      _ ≤ ENNReal.ofReal (6 * (ε j).toReal) * 1 := by
          gcongr
          rw [← SubState.matrix_prod]
          exact ENNReal.ofReal_le_one.mpr
            (ρ.prod (spongeCompressed Rate Capacity).init).trace_re_le_one
      _ = 6 * ε j := by
          rw [mul_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal htop]
          norm_num

/-- **The event bound.** For an upward-closed set `event` of database triples without the empty
triple, and a program over `spongeKeySpec` making at most `queries` calls in total, if filling a
fresh cell of a triple outside `event` with databases below `queries` entries enters `event`
with probability at most `ε`, the final database register lies in `event` with weight at most
`6 queries² ε`. -/
theorem eventWeight_spongeCompressedRuntime_le (event : Set (SpongeDatabases Rate Capacity))
    [DecidablePred (· ∈ event)] (hup : UpwardClosed event)
    (hempty : emptyDatabases Rate Capacity ∉ event) {queries : ℕ} {ε : ℝ≥0∞}
    (hε : FreshCellBound event queries ε) (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (hx : x.IsTotalQueryBound queries)
    (ρ : SubState A) :
    (spongeCompressedRuntime Rate Capacity).eventWeight I (databasesProjector event) x
        (ρ.matrix ⊗ₖ (spongeCompressedRuntime Rate Capacity).init.matrix) ≤
      6 * queries ^ 2 * ε := by
  have h := rpow_inv_two_eventWeight_spongeCompressedRuntime_le event hup hempty (fun _ ↦ ε)
    (fun n hn ↦ hε.mono (Nat.succ_le_of_lt hn)) I x hx ρ
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [rpow_inv_two_rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    rpow_inv_two_rpow_two, ENNReal.rpow_two] at h2
  calc _ ≤ (queries : ℝ≥0∞) ^ 2 * (6 * ε) := h2
    _ = 6 * queries ^ 2 * ε := by ring

end leanSphincs.Quantum

end
