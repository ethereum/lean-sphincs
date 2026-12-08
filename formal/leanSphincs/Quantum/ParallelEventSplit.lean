module

public import leanSphincs.Quantum.ParallelEventBound
public import QuantumFoundations.Pure.Vector

@[expose] public section

/-!
# The event bound with rounds of every key port, split by port

Slice T4 of `quantum-security/qrpm-design.md`, §3.7. `Quantum/ParallelEventBound.lean` bounds
programs whose rounds call `rateKey` only. Here a round may call any one key port, and the three
ports are charged differently: rounds of `rateKey` by depth, at the rate `εRateKey` of the
one-cell events; calls of the capacity keys one by one, at the rate `εCapacityKey` of the event
itself, whether single or in a round. Rounds mixing ports are excluded.

* **One port's fields** (`UpwardClosedAt`, `FreshCellBoundAt`): the certificate of a key port
  needs only the fields of `UpwardClosed` and `FreshCellBound` of that port
  (`posSemidef_spongeCompressed_certificate_at`, `posSemidef_spongeHardwired_certificate_at`,
  `l2_opNorm_commutator_spongeHardwired_le`, `l2_opNorm_commutator_rateKeyRound_le_at`). The
  `rateKey` field of the event follows from the `rateKey` fields of its one-cell events
  (`freshCellBoundAt_rateKey_of_cells`).
* **Rounds slot by slot** (`l2_opNorm_commutator_roundProduct_slotwise_le`): the commutator of a
  round with the event, on grades at most `n`, is at most the sum of the commutators of its slots,
  slot `j` on grades at most `n + j`. A round of `width` calls of a capacity key raises the
  square root of the event weight by at most `width · √(6 ε tr σ)`
  (`rpow_inv_two_potential_keyPortRound_le`), the sequential bound.
* **The event bound** (`rpow_inv_two_eventWeight_extend_split_le`): with `rateKeyQueries` calls
  of `rateKey` in `rateKeyDepth` rounds (a single call is a round of width one),
  `capacityKeyQueries` calls of the capacity keys and `classicalCalls` classical calls,
  `√w ≤ √(6 εRateKey · rateKeyDepth · rateKeyQueries) + capacityKeyQueries · √(6 εCapacityKey)
  + √(∑ cost)`.

The resources are those of the design note: `queries` is `rateKeyQueries + capacityKeyQueries`,
`attacker_depth` is `rateKeyDepth`.

**Status.** No security theorem of leanSphincs is proved yet. This module ends the toolkit of
slice T4; the security statements of later slices apply it to the events of
`Quantum/CapacityEvents.lean`.
-/

open Matrix IPFunctor OracleSpec
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## One port's fields of upward closure and of the fresh-cell bound -/

section port

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- The field of `UpwardClosed event` of one key port: filling an empty cell of its database
stays in `event`. -/
def UpwardClosedAt (event : Set (SpongeDatabases Rate Capacity)) : SpongeKeyPort → Prop
  | .capacityKeyIn => ∀ databases ∈ event, ∀ block value, databases.capacityKeyIn block = none →
      databases.setCapacityKeyIn block value ∈ event
  | .capacityKeyOut => ∀ databases ∈ event, ∀ rateMid value,
      databases.capacityKeyOut rateMid = none → databases.setCapacityKeyOut rateMid value ∈ event
  | .rateKey => ∀ databases ∈ event, ∀ capacity value, databases.rateKey capacity = none →
      databases.setRateKey capacity value ∈ event

/-- The field of `FreshCellBound event t ε` of one key port. -/
def FreshCellBoundAt (event : Set (SpongeDatabases Rate Capacity)) [DecidablePred (· ∈ event)]
    (t : ℕ) (ε : ℝ≥0∞) : SpongeKeyPort → Prop
  | .capacityKeyIn => ∀ databases ∉ event, databases.capacityKeyIn.size < t →
      databases.capacityKeyOut.size < t → databases.rateKey.size < t →
      ∀ block, databases.capacityKeyIn block = none →
      ((Finset.univ.filter fun value : Capacity ↦
          databases.setCapacityKeyIn block value ∈ event).card : ℝ≥0∞) / Fintype.card Capacity ≤ ε
  | .capacityKeyOut => ∀ databases ∉ event, databases.capacityKeyIn.size < t →
      databases.capacityKeyOut.size < t → databases.rateKey.size < t →
      ∀ rateMid, databases.capacityKeyOut rateMid = none →
      ((Finset.univ.filter fun value : Capacity ↦
          databases.setCapacityKeyOut rateMid value ∈ event).card : ℝ≥0∞) /
        Fintype.card Capacity ≤ ε
  | .rateKey => ∀ databases ∉ event, databases.capacityKeyIn.size < t →
      databases.capacityKeyOut.size < t → databases.rateKey.size < t →
      ∀ capacity, databases.rateKey capacity = none →
      ((Finset.univ.filter fun value : Rate ↦
          databases.setRateKey capacity value ∈ event).card : ℝ≥0∞) / Fintype.card Rate ≤ ε

variable {event : Set (SpongeDatabases Rate Capacity)}

omit [Fintype Rate] [Fintype Capacity] in
theorem UpwardClosed.port (h : UpwardClosed event) : ∀ port, UpwardClosedAt event port
  | .capacityKeyIn => h.capacityKeyIn
  | .capacityKeyOut => h.capacityKeyOut
  | .rateKey => h.rateKey

variable [DecidablePred (· ∈ event)] {t : ℕ} {ε : ℝ≥0∞}

theorem FreshCellBound.port (h : FreshCellBound event t ε) :
    ∀ port, FreshCellBoundAt event t ε port
  | .capacityKeyIn => h.capacityKeyIn
  | .capacityKeyOut => h.capacityKeyOut
  | .rateKey => h.rateKey

/-- A port's fresh-cell bound below `t` holds below any `t' ≤ t`. -/
theorem FreshCellBoundAt.mono {t' : ℕ} (ht : t' ≤ t) :
    ∀ {port : SpongeKeyPort}, FreshCellBoundAt event t ε port → FreshCellBoundAt event t' ε port
  | .capacityKeyIn, h => fun databases hd h₁ h₂ h₃ ↦
      h databases hd (h₁.trans_le ht) (h₂.trans_le ht) (h₃.trans_le ht)
  | .capacityKeyOut, h => fun databases hd h₁ h₂ h₃ ↦
      h databases hd (h₁.trans_le ht) (h₂.trans_le ht) (h₃.trans_le ht)
  | .rateKey, h => fun databases hd h₁ h₂ h₃ ↦
      h databases hd (h₁.trans_le ht) (h₂.trans_le ht) (h₃.trans_le ht)

end port

/-! ## The certificate of one port from its own fields -/

section cert

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] {Memory : Type}
  [Fintype Memory] [DecidableEq Memory]

/-- The certificate of one key port at the `n`-th call
(`posSemidef_spongeCompressed_certificate`) from the fields of that port only. -/
theorem posSemidef_spongeCompressed_certificate_at (event : Set (SpongeDatabases Rate Capacity))
    [DecidablePred (· ∈ event)] (port : SpongeKeyPort) (hup : UpwardClosedAt event port) {n : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤) (hε : FreshCellBoundAt event (n + 1) ε port) :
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
      exact hup _ hd block value hblock
    · simp only [decide_eq_true_eq]
      exact hε ⟨d, b.1, b.2⟩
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
      exact hup _ hd rateMid value hrateMid
    · simp only [decide_eq_true_eq]
      exact hε ⟨b.1, d, b.2⟩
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
      exact hup _ hd capacity value hcapacity
    · simp only [decide_eq_true_eq]
      exact hε ⟨b.1, b.2, d⟩
        (fun h ↦ by simp [SpongeDatabaseRegister.toSpongeDatabases, h] at hd)
        (Nat.lt_succ_of_le hb.1) (Nat.lt_succ_of_le hb.2) hsize capacity hcapacity

/-- **The certificate of one key port of the hardwired runtime**
(`posSemidef_spongeHardwired_certificate`) from the fields of that port of every slice only. -/
theorem posSemidef_spongeHardwired_certificate_at
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (port : SpongeKeyPort)
    (hup : ∀ hardwired memory, UpwardClosedAt (eventSlice event hardwired memory) port) {n : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ hardwired memory, FreshCellBoundAt (eventSlice event hardwired memory) (n + 1) ε port)
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    let U := (spongeHardwired Rate Capacity hardwired₀ memory₀).U port
    let Q := (1 : Matrix (spongeKeyRegister Rate Capacity port)
      (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ hardwiredProjector event
    let P : Matrix (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory)
      (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory) ℂ :=
      diagonal fun q ↦ if databaseGrade q.2.1 ≤ n then (1 : ℂ) else 0
    ((6 * ε.toReal) •
        (1 : Matrix (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory)
          (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory) ℂ) -
      ((Q * U - U * Q) * P)ᴴ * ((Q * U - U * Q) * P)).PosSemidef := by
  intro U Q P
  let e := hardwiredSplit Rate Capacity Memory (spongeKeyRegister Rate Capacity port)
  let Ub : HardwiredCells Rate Capacity × Memory →
      Matrix (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity)
        (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity) ℂ :=
    fun b ↦
      labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
        SpongeDatabaseRegister Rate Capacity ↦ hardwiredMask b.1 port q.1) false *
          (spongeCompressed Rate Capacity).U port +
        hardwiredShift b.1 port ⊗ₖ
          (1 : Matrix (SpongeDatabaseRegister Rate Capacity)
            (SpongeDatabaseRegister Rate Capacity) ℂ)
  let Qb : HardwiredCells Rate Capacity × Memory →
      Matrix (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity)
        (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity) ℂ :=
    fun b ↦ (1 : Matrix (spongeKeyRegister Rate Capacity port)
      (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ databasesProjector (eventSlice event b.1 b.2)
  let Pb : HardwiredCells Rate Capacity × Memory →
      Matrix (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity)
        (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity) ℂ :=
    fun _ ↦ diagonal fun q : spongeKeyRegister Rate Capacity port ×
      SpongeDatabaseRegister Rate Capacity ↦ if databaseGrade q.2 ≤ n then (1 : ℂ) else 0
  have hu : U = liftBlocks e Ub := spongeHardwired_U hardwired₀ memory₀ port
  have hq : Q = liftBlocks e Qb := one_kronecker_hardwiredProjector_eq_liftBlocks event _
  have hp : P = liftBlocks e Pb := (liftBlocks_diagonal e _).symm
  have hb (b : HardwiredCells Rate Capacity × Memory) :
      ((6 * ε.toReal) •
        (1 : Matrix (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity)
          (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity) ℂ) -
        (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ * (((Qb * Ub - Ub * Qb) * Pb) b)).PosSemidef := by
    have hQL : Qb b * labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
        SpongeDatabaseRegister Rate Capacity ↦ hardwiredMask b.1 port q.1) false =
        labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
          SpongeDatabaseRegister Rate Capacity ↦ hardwiredMask b.1 port q.1) false * Qb b := by
      simp only [Qb, databasesProjector, one_kronecker_labelProjector]
      exact labelProjector_mul_comm _ _ _ _
    have hQN : Qb b * (hardwiredShift b.1 port ⊗ₖ
        (1 : Matrix (SpongeDatabaseRegister Rate Capacity)
          (SpongeDatabaseRegister Rate Capacity) ℂ)) =
        (hardwiredShift b.1 port ⊗ₖ
          (1 : Matrix (SpongeDatabaseRegister Rate Capacity)
            (SpongeDatabaseRegister Rate Capacity) ℂ)) * Qb b := by
      simp only [Qb, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact posSemidef_masked_certificate
      (fun q : spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity ↦
        hardwiredMask b.1 port q.1)
      ((spongeCompressed Rate Capacity).U port) _ (Qb b) (Pb b) hQL hQN
      (posSemidef_spongeCompressed_certificate_at (eventSlice event b.1 b.2) port (hup b.1 b.2)
        hεtop (hε b.1 b.2))
  have hh := posSemidef_liftBlocks e hb
  change (liftBlocks e ((6 * ε.toReal) • 1 -
    (fun b ↦ (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ) * ((Qb * Ub - Ub * Qb) * Pb))).PosSemidef at hh
  rw [liftBlocks_sub, liftBlocks_smul, liftBlocks_one] at hh
  change (_ - liftBlocks e ((fun b ↦ (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ) *
    ((Qb * Ub - Ub * Qb) * Pb))).PosSemidef at hh
  rw [liftBlocks_mul, liftBlocks_adjoint, liftBlocks_mul, liftBlocks_sub, liftBlocks_mul,
    liftBlocks_mul, ← hq, ← hp, ← hu] at hh
  exact hh

/-- **One call of a key port**: the commutator with the event, on grades at most `n`, has norm at
most `√(6 ε)`, from the fields of that port of every slice. -/
theorem l2_opNorm_commutator_spongeHardwired_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (port : SpongeKeyPort)
    (hup : ∀ hardwired memory, UpwardClosedAt (eventSlice event hardwired memory) port) {n : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ hardwired memory, FreshCellBoundAt (eventSlice event hardwired memory) (n + 1) ε port)
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    ‖(labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
            HardwiredRegister Rate Capacity Memory ↦ decide (q.2 ∈ event)) true *
          (spongeHardwired Rate Capacity hardwired₀ memory₀).U port -
        (spongeHardwired Rate Capacity hardwired₀ memory₀).U port *
          labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
            HardwiredRegister Rate Capacity Memory ↦ decide (q.2 ∈ event)) true) *
      labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
        HardwiredRegister Rate Capacity Memory ↦ decide (databaseGrade q.2.1 ≤ n)) true‖ ≤
      √(6 * ε.toReal) := by
  have cert := posSemidef_spongeHardwired_certificate_at event port hup hεtop hε hardwired₀ memory₀
  have hQ : (1 : Matrix (spongeKeyRegister Rate Capacity port)
      (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ hardwiredProjector event =
      labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
        HardwiredRegister Rate Capacity Memory ↦ decide (q.2 ∈ event)) true := by
    rw [hardwiredProjector, one_kronecker_labelProjector]
  have hP : (diagonal fun q : spongeKeyRegister Rate Capacity port ×
      HardwiredRegister Rate Capacity Memory ↦ if databaseGrade q.2.1 ≤ n then (1 : ℂ) else 0) =
      labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
        HardwiredRegister Rate Capacity Memory ↦ decide (databaseGrade q.2.1 ≤ n)) true := by
    simp [labelProjector]
  simp only [hQ, hP] at cert
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    (Parallel.l2_opNorm_sq_le_of_posSemidef (by positivity) cert)

end cert

end leanSphincs.Quantum

namespace leanSphincs.Quantum.Parallel

open _root_.Quantum QuantumRuntime leanSphincs.Quantum leanSphincs.Quantum.Rounds

/-! ## Rounds slot by slot -/

section slotwise

variable {Index : Type*} [Fintype Index] [DecidableEq Index]

/-- A matrix raising a grade by at most one maps grades at most `n` to grades at most `n + 1`. -/
theorem mul_labelProjector_grade (grade : Index → ℕ) (V : Matrix Index Index ℂ)
    (hV : ∀ x x', V x' x ≠ 0 → grade x' ≤ grade x + 1) (n : ℕ) :
    V * labelProjector (fun x ↦ decide (grade x ≤ n)) true =
      labelProjector (fun x ↦ decide (grade x ≤ n + 1)) true * V *
        labelProjector (fun x ↦ decide (grade x ≤ n)) true := by
  ext y x
  simp only [labelProjector, mul_diagonal, diagonal_mul]
  by_cases hx : grade x ≤ n
  · by_cases hV0 : V y x = 0
    · simp [hV0]
    · have := hV x y hV0
      simp [hx, show grade y ≤ n + 1 by omega]
  · simp [hx]

omit [Fintype Index] [DecidableEq Index] in
/-- The ring identity of one more slot. -/
theorem commutator_mul_mul_eq {R : Type*} [Ring R] {Q T V P P' : R} (h : V * P = P' * V * P) :
    (Q * (T * V) - T * V * Q) * P =
      (Q * T - T * Q) * P' * (V * P) + T * ((Q * V - V * Q) * P) := by
  rw [show (Q * T - T * Q) * P' * (V * P) = (Q * T - T * Q) * (P' * V * P) by
    simp only [mul_assoc], ← h]
  noncomm_ring

/-- **A round, slot by slot**: the commutator of a round of contractions raising a grade by at
most one with a label projector, on grades at most `n`, is at most the sum of the commutators of
its slots, each on grades below `n + width`. -/
theorem l2_opNorm_commutator_roundProduct_slotwise_le (event : Index → Bool) (grade : Index → ℕ)
    {r : ℝ} :
    ∀ {width : ℕ} (V : Fin width → Matrix Index Index ℂ) (n : ℕ), (∀ j, ‖V j‖ ≤ 1) →
      (∀ j x x', V j x' x ≠ 0 → grade x' ≤ grade x + 1) →
      (∀ j n', n' < n + width →
        ‖(labelProjector event true * V j - V j * labelProjector event true) *
          labelProjector (fun x ↦ decide (grade x ≤ n')) true‖ ≤ r) →
      ‖(labelProjector event true * roundProduct V - roundProduct V * labelProjector event true) *
        labelProjector (fun x ↦ decide (grade x ≤ n)) true‖ ≤ width * r
  | 0, V, n, _, _, _ => by
      rw [roundProduct_zero, Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.zero_mul, norm_zero,
        Nat.cast_zero, zero_mul]
  | width + 1, V, n, hV1, hVg, hr => by
      have ih := l2_opNorm_commutator_roundProduct_slotwise_le event grade (fun j ↦ V j.succ)
        (n + 1) (fun j ↦ hV1 j.succ) (fun j ↦ hVg j.succ) fun j n' hn' ↦ hr j.succ n' (by omega)
      have h0 := hr 0 n (by omega)
      have hT := l2_opNorm_roundProduct_le_one fun j ↦ hV1 j.succ
      rw [roundProduct_succ, commutator_mul_mul_eq (mul_labelProjector_grade grade (V 0) (hVg 0) n)]
      refine (norm_add_le _ _).trans ?_
      have h1 := (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        ((l2_opNorm_mul _ _).trans ((mul_le_mul (hV1 0)
          (l2_opNorm_labelProjector_le_one (𝕜 := ℂ) (fun x ↦ decide (grade x ≤ n)) true)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))).trans ih)
      have h2 := (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans h0)
      calc _ ≤ width * r + r := add_le_add h1 h2
        _ = ((width + 1 : ℕ) : ℝ) * r := by push_cast; ring

end slotwise

/-! ## Calls and rounds of one key port -/

section hardwired

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory] [AddCommGroup Rate]
  [AddCommGroup Capacity]

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- **The potential after a unitary** whose commutator with the event, on grades at most `n`, has
norm at most `√c`: the square root of the event weight rises by at most `√(c tr σ)`. -/
theorem rpow_inv_two_potential_conj_le_of_norm {Query : Type} [Fintype Query] [DecidableEq Query]
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    {U : Matrix (Query × HardwiredRegister Rate Capacity Memory)
      (Query × HardwiredRegister Rate Capacity Memory) ℂ}
    (hU : U ∈ unitaryGroup (Query × HardwiredRegister Rate Capacity Memory) ℂ) {n : ℕ} {c : ℝ}
    (hc : 0 ≤ c)
    (hn : ‖(labelProjector (fun x : Query × HardwiredRegister Rate Capacity Memory ↦
            decide (x.2 ∈ event)) true * U -
          U * labelProjector (fun x : Query × HardwiredRegister Rate Capacity Memory ↦
            decide (x.2 ∈ event)) true) *
        labelProjector (fun x : Query × HardwiredRegister Rate Capacity Memory ↦
          decide (databaseGrade x.2.1 ≤ n)) true‖ ≤ √c)
    {σ : Matrix (Query × HardwiredRegister Rate Capacity Memory)
      (Query × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef)
    (hσg : QuerySupportedOn (fun x : Query × HardwiredRegister Rate Capacity Memory ↦
      databaseGrade x.2.1) (Set.Iic n) σ) :
    potential (hardwiredProjector event) (MatrixMap.conj U σ) ^ (2⁻¹ : ℝ) ≤
      potential (hardwiredProjector event) σ ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal c * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ) := by
  set Q := (1 : Matrix Query Query ℂ) ⊗ₖ hardwiredProjector event
  have hQ : Q = labelProjector (fun x : Query × HardwiredRegister Rate Capacity Memory ↦
      decide (x.2 ∈ event)) true := by
    simp only [Q, hardwiredProjector, one_kronecker_labelProjector]
  have hpot : ∀ τ : Matrix (Query × HardwiredRegister Rate Capacity Memory)
      (Query × HardwiredRegister Rate Capacity Memory) ℂ,
      potential (hardwiredProjector event) τ = ENNReal.ofReal (MatrixMap.conj Q τ).trace.re :=
    fun τ ↦ by rw [potential, MatrixMap.amplifyLeft_conj]
  rw [hpot, hpot, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    show Q * U = U * Q + (Q * U - U * Q) by abel]
  refine (MatrixMap.ofReal_trace_conj_add_rpow_le hσ _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [MatrixMap.conj_mul, LinearMap.comp_apply, trace_conj_of_mem_unitaryGroup hU]
  · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [← hQ] at hn
    have hcert := MatrixMap.posSemidef_scalar_sub_gram_of_norm_sq_le _
      ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hc))
    exact ofReal_trace_conj_le_of_certificate _ _ hc hcert hσ
      (hσg.conj_diagonal_eq_self fun q hq ↦ by simp [Set.mem_Iic.mp hq])

/-- **One call of a key port** on grades at most `n`, from the fields of that port: the square
root of the event weight rises by at most `√(6 ε tr σ)`. -/
theorem rpow_inv_two_potential_keyPort_le (event : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ event)] (port : SpongeKeyPort)
    (hup : ∀ hardwired memory, UpwardClosedAt (eventSlice event hardwired memory) port) {n : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ hardwired memory, FreshCellBoundAt (eventSlice event hardwired memory) (n + 1) ε port)
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {σ : Matrix (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory)
      (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory) ℂ}
    (hσ : σ.PosSemidef)
    (hσg : QuerySupportedOn (fun x : spongeKeyRegister Rate Capacity port ×
      HardwiredRegister Rate Capacity Memory ↦ databaseGrade x.2.1) (Set.Iic n) σ) :
    potential (hardwiredProjector event)
        (MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port) σ) ^
        (2⁻¹ : ℝ) ≤
      potential (hardwiredProjector event) σ ^ (2⁻¹ : ℝ) +
        (6 * ε * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ) :=
  (rpow_inv_two_potential_conj_le_of_norm event
    ((spongeHardwired Rate Capacity hardwired₀ memory₀).unitary port) (by positivity)
    (l2_opNorm_commutator_spongeHardwired_le event port hup hεtop hε hardwired₀ memory₀) hσ
    hσg).trans_eq
    (by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hεtop]; norm_num)

/-- A round of one key port raises the grade by at most its width. -/
theorem databaseGrade_le_of_keyPortRound_ne_zero (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort) {width : ℕ}
    (x x' : (Fin width → spongeKeyRegister Rate Capacity port) ×
      HardwiredRegister Rate Capacity Memory)
    (h : roundProduct (fun j : Fin width ↦
      slotLift j ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port)) x' x ≠ 0) :
    databaseGrade x'.2.1 ≤ databaseGrade x.2.1 + width :=
  roundProduct_grade_le
    (fun x : (Fin width → spongeKeyRegister Rate Capacity port) ×
      HardwiredRegister Rate Capacity Memory ↦ databaseGrade x.2.1) _
    (fun j x x' hx ↦ by
      rw [slotLift_apply] at hx
      split_ifs at hx
      · exact databaseGrade_le_of_spongeHardwired_U_ne_zero hardwired₀ memory₀ port (x.1 j)
          (x'.1 j) x.2 x'.2 hx
      · exact absurd rfl hx) x x' h

/-- **A round of `width` calls of one key port, slot by slot**: on grades at most `n`, with the
fields of that port below `n + width`, the square root of the event weight rises by at most
`width · √(6 ε tr σ)`. -/
theorem rpow_inv_two_potential_keyPortRound_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (port : SpongeKeyPort)
    (hup : ∀ hardwired memory, UpwardClosedAt (eventSlice event hardwired memory) port)
    {n width : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ hardwired memory,
      FreshCellBoundAt (eventSlice event hardwired memory) (n + width) ε port)
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {σ : Matrix ((Fin width → spongeKeyRegister Rate Capacity port) ×
        HardwiredRegister Rate Capacity Memory)
      ((Fin width → spongeKeyRegister Rate Capacity port) ×
        HardwiredRegister Rate Capacity Memory) ℂ}
    (hσ : σ.PosSemidef)
    (hσg : QuerySupportedOn (fun x : (Fin width → spongeKeyRegister Rate Capacity port) ×
      HardwiredRegister Rate Capacity Memory ↦ databaseGrade x.2.1) (Set.Iic n) σ) :
    potential (hardwiredProjector event) (MatrixMap.conj (roundProduct fun j : Fin width ↦
        slotLift j ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port)) σ) ^
        (2⁻¹ : ℝ) ≤
      potential (hardwiredProjector event) σ ^ (2⁻¹ : ℝ) +
        width * (6 * ε * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ) := by
  have hr := l2_opNorm_commutator_roundProduct_slotwise_le
    (fun x : (Fin width → spongeKeyRegister Rate Capacity port) ×
      HardwiredRegister Rate Capacity Memory ↦ decide (x.2 ∈ event))
    (fun x : (Fin width → spongeKeyRegister Rate Capacity port) ×
      HardwiredRegister Rate Capacity Memory ↦ databaseGrade x.2.1) (r := √(6 * ε.toReal))
    (fun j : Fin width ↦ slotLift j ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port)) n
    (fun j ↦ (l2_opNorm_slotLift_le _ _).trans
      (l2_opNorm_le_one_of_mem_unitaryGroup
        ((spongeHardwired Rate Capacity hardwired₀ memory₀).unitary port)))
    (fun j x x' hx ↦ by
      rw [slotLift_apply] at hx
      split_ifs at hx
      · exact databaseGrade_le_of_spongeHardwired_U_ne_zero hardwired₀ memory₀ port (x.1 j)
          (x'.1 j) x.2 x'.2 hx
      · exact absurd rfl hx)
    fun j n' hn' ↦ by
      have hQ : labelProjector (fun x : (Fin width → spongeKeyRegister Rate Capacity port) ×
          HardwiredRegister Rate Capacity Memory ↦ decide (x.2 ∈ event)) true =
          slotLift j (labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
            HardwiredRegister Rate Capacity Memory ↦ decide (q.2 ∈ event)) true) :=
        (slotLift_labelProjector j
          (fun s : HardwiredRegister Rate Capacity Memory ↦ decide (s ∈ event)) true).symm
      have hP : labelProjector (fun x : (Fin width → spongeKeyRegister Rate Capacity port) ×
          HardwiredRegister Rate Capacity Memory ↦ decide (databaseGrade x.2.1 ≤ n')) true =
          slotLift j (labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
            HardwiredRegister Rate Capacity Memory ↦ decide (databaseGrade q.2.1 ≤ n')) true) :=
        (slotLift_labelProjector j
          (fun s : HardwiredRegister Rate Capacity Memory ↦ decide (databaseGrade s.1 ≤ n'))
          true).symm
      rw [hQ, hP, ← slotLift_mul, ← slotLift_mul, ← slotLift_sub, ← slotLift_mul]
      exact (l2_opNorm_slotLift_le _ _).trans (l2_opNorm_commutator_spongeHardwired_le event port
        hup hεtop (fun hardwired memory ↦ (hε hardwired memory).mono (by omega)) hardwired₀
        memory₀)
  have hc : (width : ℝ) * √(6 * ε.toReal) = √((width : ℝ) ^ 2 * (6 * ε.toReal)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  refine (rpow_inv_two_potential_conj_le_of_norm event (roundProduct_mem_unitaryGroup fun _ ↦
    onFactor_mem_unitaryGroup _ ((spongeHardwired Rate Capacity hardwired₀ memory₀).unitary port))
    (by positivity) (hr.trans_eq hc) hσ hσg).trans_eq ?_
  congr 1
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hεtop,
    mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- **The parallel transition lemma for the port `rateKey`**
(`l2_opNorm_commutator_rateKeyRound_le`) from the `rateKey` fields of the one-cell events
only. -/
theorem l2_opNorm_commutator_rateKeyRound_le_at
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (cellEvent : Capacity → Set (HardwiredRegister Rate Capacity Memory))
    [∀ capacity, DecidablePred (· ∈ cellEvent capacity)]
    (hsub : ∀ capacity, cellEvent capacity ⊆ event)
    (hunion : ∀ s ∈ event, ∃ capacity, s ∈ cellEvent capacity)
    (hloc : ∀ capacity (s s' : HardwiredRegister Rate Capacity Memory),
      s'.1.2.2 capacity = s.1.2.2 capacity → s'.1.1 = s.1.1 → s'.1.2.1 = s.1.2.1 → s'.2 = s.2 →
      (s' ∈ cellEvent capacity ↔ s ∈ cellEvent capacity))
    (hup : ∀ capacity hardwired memory,
      UpwardClosedAt (eventSlice (cellEvent capacity) hardwired memory) .rateKey)
    {n : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ capacity hardwired memory,
      FreshCellBoundAt (eventSlice (cellEvent capacity) hardwired memory) (n + 1) ε .rateKey)
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) (width : ℕ) :
    ‖(labelProjector (fun x : (Fin width → Capacity × Rate) ×
            HardwiredRegister Rate Capacity Memory ↦ decide (x.2 ∈ event)) true *
          rateKeyRound Rate Capacity Memory width -
        rateKeyRound Rate Capacity Memory width *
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
  · have cert := posSemidef_spongeHardwired_certificate_at (cellEvent capacity) .rateKey
      (hup capacity) hεtop (hε capacity) hardwired₀ memory₀
    simp only at cert
    rw [one_kronecker_hardwiredProjector, diagonal_databaseGrade_eq] at cert
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      (l2_opNorm_sq_le_of_posSemidef (by positivity) cert)

/-- **One round of `rateKey`** (`rpow_inv_two_potential_rateKeyRound_le`) from the `rateKey`
fields of the one-cell events only: the square root of the event weight rises by at most
`√(6 ε · width · tr σ)`. -/
theorem rpow_inv_two_potential_rateKeyRound_le_at
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (cellEvent : Capacity → Set (HardwiredRegister Rate Capacity Memory))
    [∀ capacity, DecidablePred (· ∈ cellEvent capacity)]
    (hsub : ∀ capacity, cellEvent capacity ⊆ event)
    (hunion : ∀ s ∈ event, ∃ capacity, s ∈ cellEvent capacity)
    (hloc : ∀ capacity (s s' : HardwiredRegister Rate Capacity Memory),
      s'.1.2.2 capacity = s.1.2.2 capacity → s'.1.1 = s.1.1 → s'.1.2.1 = s.1.2.1 → s'.2 = s.2 →
      (s' ∈ cellEvent capacity ↔ s ∈ cellEvent capacity))
    (hup : ∀ capacity hardwired memory,
      UpwardClosedAt (eventSlice (cellEvent capacity) hardwired memory) .rateKey)
    {n : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ capacity hardwired memory,
      FreshCellBoundAt (eventSlice (cellEvent capacity) hardwired memory) (n + 1) ε .rateKey)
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
  refine (rpow_inv_two_potential_conj_le_of_norm event
    (rateKeyRound_mem_unitaryGroup width hardwired₀ memory₀) (by positivity)
    (l2_opNorm_commutator_rateKeyRound_le_at event cellEvent hsub hunion hloc hup hεtop hε
      hardwired₀ memory₀ width) hσ hσg).trans_eq ?_
  congr 1
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_toReal hεtop, ENNReal.ofReal_natCast]
  norm_num
  ring_nf

omit [Fintype Memory] [DecidableEq Memory] [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- The `rateKey` field of the event from those of its one-cell events: filling the cell
`capacity` of `rateKey` moves the state only in and out of the one-cell event of `capacity`. -/
theorem freshCellBoundAt_rateKey_of_cells (event : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ event)]
    (cellEvent : Capacity → Set (HardwiredRegister Rate Capacity Memory))
    [∀ capacity, DecidablePred (· ∈ cellEvent capacity)]
    (hsub : ∀ capacity, cellEvent capacity ⊆ event)
    (hunion : ∀ s ∈ event, ∃ capacity, s ∈ cellEvent capacity)
    (hloc : ∀ capacity (s s' : HardwiredRegister Rate Capacity Memory),
      s'.1.2.2 capacity = s.1.2.2 capacity → s'.1.1 = s.1.1 → s'.1.2.1 = s.1.2.1 → s'.2 = s.2 →
      (s' ∈ cellEvent capacity ↔ s ∈ cellEvent capacity)) {t : ℕ} {ε : ℝ≥0∞}
    (hε : ∀ capacity hardwired memory,
      FreshCellBoundAt (eventSlice (cellEvent capacity) hardwired memory) t ε .rateKey)
    (hardwired : HardwiredCells Rate Capacity) (memory : Memory) :
    FreshCellBoundAt (eventSlice event hardwired memory) t ε .rateKey := by
  intro databases hD h₁ h₂ h₃ capacity hcapacity
  refine le_trans (ENNReal.div_le_div_right
    (Nat.cast_le.2 (Finset.card_le_card fun value hvalue ↦ ?_)) _)
    (hε capacity hardwired memory databases (fun h ↦ hD (hsub capacity h)) h₁ h₂ h₃ capacity
      hcapacity)
  have hvalue' : ((databases.capacityKeyIn, databases.capacityKeyOut,
      Function.update databases.rateKey capacity (some value)), hardwired, memory) ∈ event :=
    (Finset.mem_filter.1 hvalue).2
  obtain ⟨capacity', hcapacity'⟩ := hunion _ hvalue'
  by_cases hcc : capacity' = capacity
  · subst hcc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hcapacity'⟩
  · exact absurd (hsub capacity' ((hloc capacity'
      ((databases.capacityKeyIn, databases.capacityKeyOut,
        Function.update databases.rateKey capacity (some value)), hardwired, memory)
      ((databases.capacityKeyIn, databases.capacityKeyOut, databases.rateKey), hardwired, memory)
      (Function.update_of_ne hcc _ _).symm rfl rfl rfl).2 hcapacity')) hD

end hardwired

/-! ## The charges of the rounds of every key port -/

section charges

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} {extra : QuantumOracleSpec.{0, 0}}

variable (Rate Capacity Memory extra) in
/-- The port map of the rounds: a round of the key port `port` is a round of the port `port` of
the hardwired runtime. -/
abbrev hardwiredPortMap : SpongeKeyPort → ((hardwiredSpec Rate Capacity Memory).sum extra).Port :=
  fun port ↦ .inl (.inl (.inl port))

variable (portOf : SpongeKeyPort → ((hardwiredSpec Rate Capacity Memory).sum extra).Port)

/-- The calls of the key port `keyPort` in a command: one for a single call of `keyPort`, the
width for a round of `keyPort` alone, zero otherwise. -/
def portWidth (keyPort : SpongeKeyPort) :
    (parallelSpec ((hardwiredSpec Rate Capacity Memory).sum extra) portOf).Port → ℕ
  | .inl (.inl (.inl (.inl port))) => if port = keyPort then 1 else 0
  | .inl _ => 0
  | .inr (.round width calls) => if ∀ j, calls j = keyPort then width else 0

/-- Whether a command calls `keyPort`: the depth charge of `keyPort`. -/
def portDepth (keyPort : SpongeKeyPort)
    (command : (parallelSpec ((hardwiredSpec Rate Capacity Memory).sum extra) portOf).Port) : ℕ :=
  if portWidth portOf keyPort command = 0 then 0 else 1

/-- The calls of `capacityKeyIn` and `capacityKeyOut` in a command. -/
def capacityWidth
    (command : (parallelSpec ((hardwiredSpec Rate Capacity Memory).sum extra) portOf).Port) : ℕ :=
  portWidth portOf .capacityKeyIn command + portWidth portOf .capacityKeyOut command

/-- The rounds mixing key ports. -/
def mixedRounds : (parallelSpec ((hardwiredSpec Rate Capacity Memory).sum extra) portOf).Port → ℕ
  | .inl _ => 0
  | .inr (.round _ calls) =>
    if (∀ j, calls j = .rateKey) ∨ (∀ j, calls j = .capacityKeyIn) ∨
      (∀ j, calls j = .capacityKeyOut) then 0 else 1

theorem portWidth_single (port keyPort : SpongeKeyPort) :
    portWidth portOf keyPort (.inl (.inl (.inl (.inl port)))) = if port = keyPort then 1 else 0 :=
  rfl

theorem portWidth_round_const (port keyPort : SpongeKeyPort) (width : ℕ) :
    portWidth portOf keyPort (.inr (.round width fun _ ↦ port)) =
      if port = keyPort then width else 0 := by
  show (if ∀ _ : Fin width, port = keyPort then width else 0) = if port = keyPort then width else 0
  split_ifs with h1 h2 h2
  · rfl
  · rcases Nat.eq_zero_or_pos width with rfl | hw
    · rfl
    · exact absurd (h1 ⟨0, hw⟩) h2
  · exact absurd (fun _ ↦ h2) h1
  · rfl

theorem portWidth_round_self (keyPort : SpongeKeyPort) (width : ℕ) :
    portWidth portOf keyPort (.inr (.round width fun _ ↦ keyPort)) = width := by
  rw [portWidth_round_const, ite_eq_left rfl]

theorem portWidth_round_ne {port keyPort : SpongeKeyPort} (h : port ≠ keyPort) (width : ℕ) :
    portWidth portOf keyPort (.inr (.round width fun _ ↦ port)) = 0 := by
  rw [portWidth_round_const, ite_eq_right h]

/-- A round that does not mix ports is a round of one port. -/
theorem exists_eq_const_of_mixedRounds {width : ℕ} {calls : Fin width → SpongeKeyPort}
    (h : mixedRounds portOf (.inr (.round width calls)) = 0) : ∃ port, calls = fun _ ↦ port := by
  have h' : (∀ j, calls j = .rateKey) ∨ (∀ j, calls j = .capacityKeyIn) ∨
      (∀ j, calls j = .capacityKeyOut) := by
    change (if (∀ j, calls j = .rateKey) ∨ (∀ j, calls j = .capacityKeyIn) ∨
      (∀ j, calls j = .capacityKeyOut) then 0 else 1) = 0 at h
    split_ifs at h with h0
    exact h0
  rcases h' with h' | h' | h' <;> exact ⟨_, funext h'⟩

end charges

/-! ## The event bound with rounds of every key port -/

section split

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory] [AddCommGroup Rate]
  [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity] {extra : QuantumOracleSpec.{0, 0}}

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- A round of one key port of the extended runtime, through the port map. -/
theorem parallel_extend_step_keyPortRound_branch (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory)
    (extraStep : ∀ port : extra.Port,
      SubInstrument (extra.In port × QReg.of (HardwiredRegister Rate Capacity Memory))
        (extra.Out port × QReg.of (HardwiredRegister Rate Capacity Memory)) (extra.Result port))
    (port : SpongeKeyPort) (width : ℕ)
    (results : RoundResult ((hardwiredSpec Rate Capacity Memory).sum extra)
      fun _ : Fin width ↦ hardwiredPortMap Rate Capacity Memory extra port) :
    ((((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).extend extraStep).parallel
        (hardwiredPortMap Rate Capacity Memory extra)).step
          (.inr (.round width fun _ ↦ port))).branch results =
      MatrixMap.conj (roundProduct fun j : Fin width ↦
        slotLift (Slot := spongeKeyRegister Rate Capacity port)
          (Register := HardwiredRegister Rate Capacity Memory) j
          ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port)) := by
  have h := branch_roundStep_of_conj_on
    ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).extend extraStep)
    (hardwiredExtendedKraus Rate Capacity hardwired₀ memory₀)
    (fun _ : Fin width ↦
      (.inl (.inl (.inl port)) : ((hardwiredSpec Rate Capacity Memory).sum extra).Port))
    (fun _ r ↦ spongeHardwiredRuntime_step_branch hardwired₀ memory₀ (.inl (.inl port)) r) results
  rw [roundKraus_extend] at h
  exact h

/-- **The event bound with rounds, from budgets with slack.** As
`rpow_inv_two_tsum_potential_run_le_rounds`, with two changes: a port with `forbiddenOf port > 0`
never occurs (budget `0`), and the bound of a quantum port is needed only on inputs of grade `n`
with `n + gradeOf port ≤ maxGrade`, so that a round may use fresh-cell bounds up to its last
slot. -/
theorem rpow_inv_two_tsum_potential_run_le_slack {spec : QuantumOracleSpec.{u₁, v₁}}
    (R : QuantumRuntime spec) (I : L.Interp) (Q : Matrix R.D R.D ℂ) (isClassical : spec.Port → Bool)
    (grade : R.D → ℕ) (widthOf depthOf singlesOf gradeOf forbiddenOf : spec.Port → ℕ)
    (hgrade : ∀ port, forbiddenOf port = 0 →
      ∀ r t (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2) (Set.Iic t) σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ grade m.2) (Set.Iic (t + gradeOf port))
          ((R.step port).branch r σ))
    (α β : ℝ≥0∞) (maxGrade : ℕ)
    (hdepth : ∀ port, isClassical port = false → widthOf port = 0 ∨ 1 ≤ depthOf port)
    (hquantum : ∀ port, isClassical port = false → forbiddenOf port = 0 →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, σ.PosSemidef →
        ∀ n, n + gradeOf port ≤ maxGrade →
        QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2) (Set.Iic n) σ →
        (∑' r, potential Q ((R.step port).branch r σ)) ^ (2⁻¹ : ℝ) ≤
          potential Q σ ^ (2⁻¹ : ℝ) +
            (α * (widthOf port : ℝ≥0∞) * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ) +
            (singlesOf port : ℝ≥0∞) * (β * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ))
    (classicalCost : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hclassical : ∀ port, isClassical port = true → forbiddenOf port = 0 →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, σ.PosSemidef →
        ∑' r, potential Q ((R.step port).branch r σ) ≤ potential Q σ + classicalCost port σ)
    (x : QuantumComp L spec W A) (widthLeft depthLeft singlesLeft gradeLeft t : ℕ)
    (hxw : IFreeM.IsChargeBound x (portCharge widthOf) widthLeft)
    (hxd : IFreeM.IsChargeBound x (portCharge depthOf) depthLeft)
    (hxs : IFreeM.IsChargeBound x (portCharge singlesOf) singlesLeft)
    (hxg : IFreeM.IsChargeBound x (portCharge gradeOf) gradeLeft)
    (hxf : IFreeM.IsChargeBound x (portCharge forbiddenOf) 0) (htG : t + gradeLeft ≤ maxGrade)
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
    rw [isChargeBound_portCharge_primBind_iff] at hxw hxd hxs hxg hxf
    refine (rpow_inv_two_tsum_le_of_le_add_two
      (t := fun b ↦ ∑' p, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)))
      (a := fun b ↦ α * ((depthLeft * widthLeft : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re)
      (c := fun b ↦ (singlesLeft : ℝ≥0∞) ^ (2 : ℝ) * (β *
        ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re))
      (b := fun b ↦ potential Q (((I o).frame R.D).branch b ρ) +
        R.totalWeight I classicalCost (k b) (((I o).frame R.D).branch b ρ))
      fun b ↦ (ih b widthLeft depthLeft singlesLeft gradeLeft t (hxw b) (hxd b) (hxs b) (hxg b)
        (hxf b) htG (hρb b) (hρg.amplify_snd _)).trans_eq
          (by rw [rpow_two_mul_rpow_inv_two])).trans ?_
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
    rw [isChargeBound_portCharge_queryBind_iff] at hxw hxd hxs hxg hxf
    have hf0 : forbiddenOf port = 0 := Nat.le_zero.mp hxf.1
    have hxf' : ∀ r, IFreeM.IsChargeBound (k r) (portCharge forbiddenOf) 0 :=
      fun r ↦ (Nat.zero_sub (forbiddenOf port)) ▸ hxf.2 r
    have hT1 : gradeOf port ≤ gradeLeft := hxg.1
    have hσ := posSemidef_callInput ℓ hρ
    have hσg : QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2) (Set.Iic t)
        (callInput ℓ R.D ρ) := hρg.callInput ℓ
    have hρrg := fun r ↦ querySupportedOn_queryStep_of_grade R grade port (gradeOf port)
      (fun r t σ hσ ↦ hgrade port hf0 r t σ hσ) E ℓ r hρg
    have hpot : ∑' r, potential Q ((R.queryStep port E ℓ).branch r ρ) =
        ∑' r, potential Q ((R.step port).branch r (callInput ℓ R.D ρ)) :=
      tsum_congr fun r ↦ potential_queryStep R Q port E ℓ r ρ
    have htr : ∑' r, ENNReal.ofReal ((R.queryStep port E ℓ).branch r ρ).trace.re ≤
        ENNReal.ofReal ρ.trace.re :=
      (R.queryStep port E ℓ).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
    have hk := fun r ↦ ih r (widthLeft - widthOf port) (depthLeft - depthOf port)
      (singlesLeft - singlesOf port) (gradeLeft - gradeOf port) (t + gradeOf port)
      (hxw.2 r) (hxd.2 r) (hxs.2 r) (hxg.2 r) (hxf' r) (by omega) (hρr r) (hρrg r)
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
      have hq0 := hquantum port hport hf0 _ hσ t (by omega) hσg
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
      have hc0 := hclassical port hport hf0 _ hσ
      rw [potential_callInput, ← hpot] at hc0
      refine add_le_add (add_le_add (ENNReal.rpow_le_rpow (ha.trans ?_) (by norm_num))
        (hb.trans ?_)) (ENNReal.rpow_le_rpow ?_ (by norm_num))
      · gcongr <;> omega
      · gcongr
        omega
      · rw [← add_assoc]
        gcongr

/-- The end of the split event bound: no weight at the start, trace at most one. -/
theorem rpow_inv_two_split_finish {T P W τ εRateKey εCapacityKey : ℝ≥0∞}
    {rateKeyDepth rateKeyQueries capacityKeyQueries : ℕ} (hP : P = 0) (hτ : τ ≤ 1)
    (h : T ^ (2⁻¹ : ℝ) ≤
      (6 * εRateKey * ((rateKeyDepth * rateKeyQueries : ℕ) : ℝ≥0∞) * τ) ^ (2⁻¹ : ℝ) +
        (capacityKeyQueries : ℝ≥0∞) * (6 * εCapacityKey * τ) ^ (2⁻¹ : ℝ) +
        (P + W) ^ (2⁻¹ : ℝ)) :
    T ^ (2⁻¹ : ℝ) ≤ (6 * εRateKey * rateKeyDepth * rateKeyQueries) ^ (2⁻¹ : ℝ) +
      capacityKeyQueries * (6 * εCapacityKey) ^ (2⁻¹ : ℝ) + W ^ (2⁻¹ : ℝ) := by
  refine h.trans ?_
  rw [hP, zero_add, Nat.cast_mul, ← mul_assoc]
  have h1 : 6 * εRateKey * rateKeyDepth * rateKeyQueries * τ ≤
      6 * εRateKey * rateKeyDepth * rateKeyQueries :=
    (by gcongr : 6 * εRateKey * rateKeyDepth * rateKeyQueries * τ ≤
      6 * εRateKey * rateKeyDepth * rateKeyQueries * 1).trans_eq (mul_one _)
  have h2 : 6 * εCapacityKey * τ ≤ 6 * εCapacityKey :=
    (by gcongr : 6 * εCapacityKey * τ ≤ 6 * εCapacityKey * 1).trans_eq (mul_one _)
  gcongr

/-- **The event bound with rounds of every key port, split by port.** Let `event` be a union of
one-cell events `cellEvent capacity` as in `rpow_inv_two_eventWeight_extend_parallel_le`, with
the `rateKey` fields of the one-cell events at the rate `εRateKey` and the capacity-key fields of
`event` at the rate `εCapacityKey`, below
`rateKeyQueries + capacityKeyQueries + classicalCalls + 1` entries. A program over the extended
runtime with rounds of one key port each, through the port map
`portOf port = .inl (.inl (.inl port))`, with `rateKeyQueries` calls of `rateKey` in
`rateKeyDepth` rounds (a single call counts as a round), `capacityKeyQueries` calls of the
capacity keys (single or in rounds), `classicalCalls` classical calls, and no round mixing
ports, ends with
`√w ≤ √(6 εRateKey · rateKeyDepth · rateKeyQueries) + capacityKeyQueries · √(6 εCapacityKey)
+ √(∑ cost)`. -/
theorem rpow_inv_two_eventWeight_extend_split_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (cellEvent : Capacity → Set (HardwiredRegister Rate Capacity Memory))
    [∀ capacity, DecidablePred (· ∈ cellEvent capacity)]
    (hsub : ∀ capacity, cellEvent capacity ⊆ event)
    (hunion : ∀ s ∈ event, ∃ capacity, s ∈ cellEvent capacity)
    (hloc : ∀ capacity (s s' : HardwiredRegister Rate Capacity Memory),
      s'.1.2.2 capacity = s.1.2.2 capacity → s'.1.1 = s.1.1 → s'.1.2.1 = s.1.2.1 → s'.2 = s.2 →
      (s' ∈ cellEvent capacity ↔ s ∈ cellEvent capacity))
    (hupc : ∀ capacity hardwired memory,
      UpwardClosedAt (eventSlice (cellEvent capacity) hardwired memory) .rateKey)
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory))
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (hempty : hardwiredStart hardwired₀ memory₀ ∉ event)
    {rateKeyQueries rateKeyDepth capacityKeyQueries classicalCalls : ℕ}
    {εRateKey εCapacityKey : ℝ≥0∞} (hεRateKey : εRateKey ≠ ⊤) (hεCapacityKey : εCapacityKey ≠ ⊤)
    (hfreshRateKey : ∀ capacity hardwired memory,
      FreshCellBoundAt (eventSlice (cellEvent capacity) hardwired memory)
        (rateKeyQueries + capacityKeyQueries + classicalCalls + 1) εRateKey .rateKey)
    (hfreshCapacityKeyIn : ∀ hardwired memory,
      FreshCellBoundAt (eventSlice event hardwired memory)
        (rateKeyQueries + capacityKeyQueries + classicalCalls + 1) εCapacityKey .capacityKeyIn)
    (hfreshCapacityKeyOut : ∀ hardwired memory,
      FreshCellBoundAt (eventSlice event hardwired memory)
        (rateKeyQueries + capacityKeyQueries + classicalCalls + 1) εCapacityKey .capacityKeyOut)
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
    (portOf : SpongeKeyPort → ((hardwiredSpec Rate Capacity Memory).sum extra).Port)
    (hportOf : ∀ port, portOf port = .inl (.inl (.inl port)))
    (I : L.Interp)
    (x : QuantumComp L (parallelSpec ((hardwiredSpec Rate Capacity Memory).sum extra) portOf) W A)
    (hxq : IFreeM.IsChargeBound x (portCharge (portWidth portOf .rateKey)) rateKeyQueries)
    (hxd : IFreeM.IsChargeBound x (portCharge (portDepth portOf .rateKey)) rateKeyDepth)
    (hxk : IFreeM.IsChargeBound x (portCharge (capacityWidth portOf)) capacityKeyQueries)
    (hxK : IFreeM.IsChargeBound x (portCharge (classicalCount portOf
      (hardwiredExtendedIsClassical Rate Capacity Memory extra))) classicalCalls)
    (hxm : IFreeM.IsChargeBound x (portCharge (mixedRounds portOf)) 0) (ρ : SubState A) :
    (((QuantumRuntime.mk _ init₀ step₀).extend extraStep).parallel portOf).eventWeight I
        (hardwiredProjector event) x (ρ.matrix ⊗ₖ init₀.matrix) ^ (2⁻¹ : ℝ) ≤
      (6 * εRateKey * rateKeyDepth * rateKeyQueries) ^ (2⁻¹ : ℝ) +
        capacityKeyQueries * (6 * εCapacityKey) ^ (2⁻¹ : ℝ) +
        (((QuantumRuntime.mk _ init₀ step₀).extend extraStep).parallel portOf).totalWeight I
          (parallelWeight portOf (hardwiredExtendedCost readCost programCost extraCost)) x
          (ρ.matrix ⊗ₖ init₀.matrix) ^ (2⁻¹ : ℝ) := by
  obtain rfl : portOf = hardwiredPortMap Rate Capacity Memory extra := funext hportOf
  subst hinit₀ hstep₀
  set R := spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀
  have hρ0 : (ρ.matrix ⊗ₖ R.init.matrix).PosSemidef := (ρ.prod R.init).posSemidef
  have htr : ENNReal.ofReal (ρ.matrix ⊗ₖ R.init.matrix).trace.re ≤ 1 := by
    rw [← SubState.matrix_prod]
    exact ENNReal.ofReal_le_one.mpr (ρ.prod R.init).trace_re_le_one
  have hclassical : ∀ port, hardwiredExtendedIsClassical Rate Capacity Memory extra
      (hardwiredPortMap Rate Capacity Memory extra port) = false := fun _ ↦ rfl
  have hfreshRateKey' : ∀ n, n ≤ rateKeyQueries + capacityKeyQueries + classicalCalls →
      ∀ hardwired memory,
        FreshCellBoundAt (eventSlice event hardwired memory) (n + 1) εRateKey .rateKey :=
    fun n hn ↦ freshCellBoundAt_rateKey_of_cells event cellEvent hsub hunion hloc
      fun capacity hardwired memory ↦ (hfreshRateKey capacity hardwired memory).mono (by omega)
  have h := rpow_inv_two_tsum_potential_run_le_slack
    ((R.extend extraStep).parallel (hardwiredPortMap Rate Capacity Memory extra)) I
    (hardwiredProjector event)
    (parallelIsClassical (hardwiredPortMap Rate Capacity Memory extra)
      (hardwiredExtendedIsClassical Rate Capacity Memory extra))
    (fun s : HardwiredRegister Rate Capacity Memory ↦ databaseGrade s.1)
    (portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey)
    (portDepth (hardwiredPortMap Rate Capacity Memory extra) .rateKey)
    (capacityWidth (hardwiredPortMap Rate Capacity Memory extra))
    (fun command ↦ portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey command +
      capacityWidth (hardwiredPortMap Rate Capacity Memory extra) command +
      classicalCount (hardwiredPortMap Rate Capacity Memory extra)
        (hardwiredExtendedIsClassical Rate Capacity Memory extra) command)
    (mixedRounds (hardwiredPortMap Rate Capacity Memory extra)) ?_ (6 * εRateKey)
    (6 * εCapacityKey) (rateKeyQueries + capacityKeyQueries + classicalCalls)
    (fun command _ ↦ by unfold portDepth; split_ifs with h0 <;> simp [h0]) ?_
    (parallelWeight (hardwiredPortMap Rate Capacity Memory extra)
      (hardwiredExtendedCost readCost programCost extraCost)) ?_ x
    rateKeyQueries rateKeyDepth capacityKeyQueries
    (rateKeyQueries + capacityKeyQueries + classicalCalls) 0 hxq hxd hxk
    (isChargeBound_portCharge_add _ _ x (isChargeBound_portCharge_add _ _ x hxq hxk) hxK) hxm
    (by omega) hρ0 (querySupportedOn_hardwiredStart hardwired₀ memory₀ ρ)
  · exact (le_of_eq (congrArg (· ^ (2⁻¹ : ℝ)) (eventWeight_eq_tsum_potential
      ((R.extend extraStep).parallel (hardwiredPortMap Rate Capacity Memory extra)) I
      (hardwiredProjector event) x (ρ.matrix ⊗ₖ R.init.matrix)))).trans
      (rpow_inv_two_split_finish
        (potential_hardwiredStart_eq_zero event hardwired₀ memory₀ hempty ρ) htr h)
  · -- Grades: a single call raises the grade by one, a round by its width.
    intro command hf r n σ hσ
    rcases command with command | ⟨width, calls⟩
    · have h1 : 1 ≤ portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey
            (.inl command) +
          capacityWidth (hardwiredPortMap Rate Capacity Memory extra) (.inl command) +
          classicalCount (hardwiredPortMap Rate Capacity Memory extra)
            (hardwiredExtendedIsClassical Rate Capacity Memory extra) (.inl command) := by
        rcases command with (((port | c) | c) | port)
        · cases port <;> simp [portWidth, capacityWidth, classicalCount, widthCharge,
            hardwiredExtendedIsClassical, hardwiredIsClassical]
        all_goals simp [portWidth, capacityWidth, classicalCount, widthCharge,
          hardwiredExtendedIsClassical, hardwiredIsClassical]
      rcases command with command | port
      · exact (querySupportedOn_spongeHardwiredRuntime_step hardwired₀ memory₀ command r n σ
          hσ).mono (Set.Iic_subset_Iic.mpr (by omega))
      · exact (hgrade port r n σ hσ).mono (Set.Iic_subset_Iic.mpr (by omega))
    · obtain ⟨port, rfl⟩ :=
        exists_eq_const_of_mixedRounds (hardwiredPortMap Rate Capacity Memory extra) hf
      have hb := LinearMap.congr_fun
        (parallel_extend_step_keyPortRound_branch hardwired₀ memory₀ extraStep port width r) σ
      refine (congrArg (QuerySupportedOn _ _) hb).mpr ?_
      have hw : width ≤ portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey
            (.inr (.round width fun _ ↦ port)) +
          capacityWidth (hardwiredPortMap Rate Capacity Memory extra)
            (.inr (.round width fun _ ↦ port)) +
          classicalCount (hardwiredPortMap Rate Capacity Memory extra)
            (hardwiredExtendedIsClassical Rate Capacity Memory extra)
            (.inr (.round width fun _ ↦ port)) := by
        have hs := portWidth_round_self (hardwiredPortMap Rate Capacity Memory extra) port width
        unfold capacityWidth
        cases port <;> omega
      exact QuerySupportedOn.conj hσ fun y' y hK hy ↦ by
        have := databaseGrade_le_of_keyPortRound_ne_zero hardwired₀ memory₀ port y y' hK
        simp only [Set.mem_Iic] at hy ⊢
        omega
  · -- Quantum calls: single key calls and rounds of one key port.
    intro command hcommand hf σ hσ n hn hσg
    rcases command with (((port | c) | c) | port) | ⟨width, calls⟩
    · have hs : ∑' r : Unit, potential (hardwiredProjector event)
          ((R.step (.inl (.inl port))).branch r σ) =
          potential (hardwiredProjector event)
            (MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port) σ) := by
        rw [tsum_fintype, Fintype.sum_unique, spongeHardwiredRuntime_step_sponge]
        rfl
      refine (congrArg (· ^ (2⁻¹ : ℝ)) hs).trans_le ?_
      have hn1 : n ≤ rateKeyQueries + capacityKeyQueries + classicalCalls := by
        have : 1 ≤ portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey
              (.inl (.inl (.inl (.inl port)))) +
            capacityWidth (hardwiredPortMap Rate Capacity Memory extra)
              (.inl (.inl (.inl (.inl port)))) +
            classicalCount (hardwiredPortMap Rate Capacity Memory extra)
              (hardwiredExtendedIsClassical Rate Capacity Memory extra)
              (.inl (.inl (.inl (.inl port)))) := by
          cases port <;> simp [portWidth, capacityWidth, classicalCount, widthCharge,
            hardwiredExtendedIsClassical, hardwiredIsClassical]
        omega
      cases port
      · have e1 : (portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey
            (.inl (.inl (.inl (.inl SpongeKeyPort.capacityKeyIn)))) : ℝ≥0∞) = 0 := by
          simp [portWidth]
        have e2 : (capacityWidth (hardwiredPortMap Rate Capacity Memory extra)
            (.inl (.inl (.inl (.inl SpongeKeyPort.capacityKeyIn)))) : ℝ≥0∞) = 1 := by
          simp [capacityWidth, portWidth]
        rw [e1, e2, mul_zero, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num), add_zero, one_mul]
        exact rpow_inv_two_potential_keyPort_le event .capacityKeyIn
          (fun hardwired memory ↦ (hup hardwired memory).port .capacityKeyIn) hεCapacityKey
          (fun hardwired memory ↦ (hfreshCapacityKeyIn hardwired memory).mono (by omega))
          hardwired₀ memory₀ hσ hσg
      · have e1 : (portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey
            (.inl (.inl (.inl (.inl SpongeKeyPort.capacityKeyOut)))) : ℝ≥0∞) = 0 := by
          simp [portWidth]
        have e2 : (capacityWidth (hardwiredPortMap Rate Capacity Memory extra)
            (.inl (.inl (.inl (.inl SpongeKeyPort.capacityKeyOut)))) : ℝ≥0∞) = 1 := by
          simp [capacityWidth, portWidth]
        rw [e1, e2, mul_zero, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num), add_zero, one_mul]
        exact rpow_inv_two_potential_keyPort_le event .capacityKeyOut
          (fun hardwired memory ↦ (hup hardwired memory).port .capacityKeyOut) hεCapacityKey
          (fun hardwired memory ↦ (hfreshCapacityKeyOut hardwired memory).mono (by omega))
          hardwired₀ memory₀ hσ hσg
      · have e1 : (portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey
            (.inl (.inl (.inl (.inl SpongeKeyPort.rateKey)))) : ℝ≥0∞) = 1 := by
          simp [portWidth]
        have e2 : (capacityWidth (hardwiredPortMap Rate Capacity Memory extra)
            (.inl (.inl (.inl (.inl SpongeKeyPort.rateKey)))) : ℝ≥0∞) = 0 := by
          simp [capacityWidth, portWidth]
        rw [e1, e2, mul_one, zero_mul, add_zero]
        exact rpow_inv_two_potential_keyPort_le event .rateKey
          (fun hardwired memory ↦ (hup hardwired memory).port .rateKey) hεRateKey
          (hfreshRateKey' n hn1) hardwired₀ memory₀ hσ hσg
    · exact absurd hcommand
        (by simp [parallelIsClassical, hardwiredExtendedIsClassical, hardwiredIsClassical])
    · exact absurd hcommand
        (by simp [parallelIsClassical, hardwiredExtendedIsClassical, hardwiredIsClassical])
    · exact absurd hcommand (by simp [parallelIsClassical, hardwiredExtendedIsClassical])
    · obtain ⟨port, rfl⟩ :=
        exists_eq_const_of_mixedRounds (hardwiredPortMap Rate Capacity Memory extra) hf
      have hs : ∑' r : Fin width → Unit, potential (hardwiredProjector event)
          ((((R.extend extraStep).parallel (hardwiredPortMap Rate Capacity Memory extra)).step
            (.inr (.round width fun _ ↦ port))).branch r σ) =
          potential (hardwiredProjector event) (MatrixMap.conj (roundProduct fun j : Fin width ↦
            slotLift (Slot := spongeKeyRegister Rate Capacity port)
              (Register := HardwiredRegister Rate Capacity Memory) j
              ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port)) σ) := by
        rw [tsum_fintype, Fintype.sum_unique]
        exact congrArg _ (LinearMap.congr_fun
          (parallel_extend_step_keyPortRound_branch hardwired₀ memory₀ extraStep port width _) σ)
      refine (congrArg (· ^ (2⁻¹ : ℝ)) hs).trans_le ?_
      have hcw := classicalCount_round (portOf := hardwiredPortMap Rate Capacity Memory extra)
        (isClassical := hardwiredExtendedIsClassical Rate Capacity Memory extra) hclassical width
        fun _ ↦ port
      cases port
      · have e1 : portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey
            (.inr (.round width fun _ ↦ SpongeKeyPort.capacityKeyIn)) = 0 :=
          portWidth_round_ne _ (by decide) _
        have e2 : capacityWidth (hardwiredPortMap Rate Capacity Memory extra)
            (.inr (.round width fun _ ↦ SpongeKeyPort.capacityKeyIn)) = width := by
          rw [capacityWidth, portWidth_round_self, portWidth_round_ne _ (by decide), Nat.add_zero]
        rw [e1, e2, hcw] at hn
        rw [e1, e2, Nat.cast_zero, mul_zero, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num),
          add_zero]
        exact rpow_inv_two_potential_keyPortRound_le event .capacityKeyIn
          (fun hardwired memory ↦ (hup hardwired memory).port .capacityKeyIn) hεCapacityKey
          (fun hardwired memory ↦ (hfreshCapacityKeyIn hardwired memory).mono (by omega))
          hardwired₀ memory₀ hσ hσg
      · have e1 : portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey
            (.inr (.round width fun _ ↦ SpongeKeyPort.capacityKeyOut)) = 0 :=
          portWidth_round_ne _ (by decide) _
        have e2 : capacityWidth (hardwiredPortMap Rate Capacity Memory extra)
            (.inr (.round width fun _ ↦ SpongeKeyPort.capacityKeyOut)) = width := by
          rw [capacityWidth, portWidth_round_ne _ (by decide), portWidth_round_self, Nat.zero_add]
        rw [e1, e2, hcw] at hn
        rw [e1, e2, Nat.cast_zero, mul_zero, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num),
          add_zero]
        exact rpow_inv_two_potential_keyPortRound_le event .capacityKeyOut
          (fun hardwired memory ↦ (hup hardwired memory).port .capacityKeyOut) hεCapacityKey
          (fun hardwired memory ↦ (hfreshCapacityKeyOut hardwired memory).mono (by omega))
          hardwired₀ memory₀ hσ hσg
      · have e1 : portWidth (hardwiredPortMap Rate Capacity Memory extra) .rateKey
            (.inr (.round width fun _ ↦ SpongeKeyPort.rateKey)) = width :=
          portWidth_round_self _ _ _
        have e2 : capacityWidth (hardwiredPortMap Rate Capacity Memory extra)
            (.inr (.round width fun _ ↦ SpongeKeyPort.rateKey)) = 0 := by
          rw [capacityWidth, portWidth_round_ne _ (by decide), portWidth_round_ne _ (by decide)]
        rw [e1, e2, hcw] at hn
        rw [e1, e2, Nat.cast_zero, zero_mul, add_zero]
        exact rpow_inv_two_potential_rateKeyRound_le_at event cellEvent hsub hunion hloc hupc
          hεRateKey
          (fun capacity hardwired memory ↦ (hfreshRateKey capacity hardwired memory).mono
            (by omega))
          hardwired₀ memory₀ width hσ hσg
  · -- Classical calls: the read, program and added ports.
    intro command hcommand _ σ hσ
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

end split

end leanSphincs.Quantum.Parallel

end
