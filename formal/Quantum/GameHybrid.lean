module

public import Quantum.HonestLogAverage
public import Quantum.CoverageJensen

@[expose] public section

/-!
# The hybrid at the game: the table runtime at the honest log against the programmed runtime

Slice S7 of `quantum-security/qrpm-design.md` (§3.4, §3.8), part 7: the square-root hybrid of
`Quantum/HiddenHybrid.lean` applied to the hardwired game, per table and summed over the tables.

* **The laws** (`programmedLaw`, with `tableLaw` and `gameLaw` of
  `Quantum/HonestLogAverage.lean`): the hardwired game against the programmed runtime (cells
  hardwired by program calls only, the design note's G4), the verdict observed.
* **The hidden weights** (`hiddenWeight`): the hidden mass (`hiddenMass`) of the `j`-th call of
  the hardwired game against the programmed runtime, at a set of hidden cells.
* **The hybrid at one table** (`rpow_inv_two_tableLaw_le`): for hidden cells covering the honest
  log, `√P_table ≤ √P_programmed + ∑ⱼ √(4 · hiddenWeight j)`.
* **The number of calls** (`isTotalQueryBound_hardwiredGame`): the hardwired game makes at most
  `6 · queries + (signBound + batchBound) · num_signatures + 3 · verifyRoundBound` calls, so the
  hidden weights vanish from that index on (`hiddenWeight_eq_zero_of_le`).
* **The hybrid summed over the tables** (`rpow_inv_two_sum_tableLaw_le`,
  `rpow_inv_two_sum_gameLaw_le`): by the Minkowski inequality over the tables and the
  Cauchy-Schwarz inequality over the calls (`rpow_inv_two_sum_le_of_forall`),
  `√(∑_θ P_table θ) ≤ √(∑_θ P_programmed θ) + 2 √(N · ∑_θ ∑_{j<N} hiddenWeight θ j)`, and the
  counting identity of `Quantum/HonestLogAverage.lean` puts the game's law on the left.

The hidden weights summed over the tables are what the view lemmas of slice S3 bound; that
bound, the choice of the hidden cells per table and the lazy challenger are later parts.
No security theorem is proved in this file.
-/

open IPFunctor OracleComp OracleSpec Quantum Matrix Finset
open scoped Kronecker ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Elementary inequalities -/

section sums

/-- A finite sum of measures, applied to a set. -/
theorem measure_finset_sum_apply {α : Type*} [MeasurableSpace α] {ι : Type*} (s : Finset ι)
    (μ : ι → MeasureTheory.Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Equal finite sums of measures have equal values at a set, stated over an abstract index type
(instantiating the sum lemma directly at a huge concrete index type overloads the kernel). -/
theorem sum_apply_eq_sum_apply_of_sum_eq {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι]
    (P Q : ι → MeasureTheory.Measure α) (t : Set α) (h : ∑ i, P i = ∑ i, Q i) :
    ∑ i, P i t = ∑ i, Q i t := by
  rw [← measure_finset_sum_apply, h, measure_finset_sum_apply]

/-- The square root of `4` is `2`. -/
theorem four_rpow_inv_two : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
  rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Cauchy-Schwarz over the first `N` indices, squared**: `(∑_{j<N} √(f j))² ≤ N · ∑_{j<N} f j`.
-/
theorem sq_sum_range_rpow_inv_two_le (f : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑ j ∈ range N, f j ^ (2⁻¹ : ℝ)) ^ 2 ≤ N * ∑ j ∈ range N, f j := by
  rw [Finset.sum_range (fun j ↦ f j ^ (2⁻¹ : ℝ)), Finset.sum_range f]
  calc (∑ j : Fin N, f j ^ (2⁻¹ : ℝ)) ^ 2
      ≤ ((∑ j : Fin N, f j) ^ (2⁻¹ : ℝ) * (Fintype.card (Fin N) : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ 2 := by
        gcongr
        exact sum_rpow_inv_two_le _
    _ = N * ∑ j : Fin N, f j := by
        rw [mul_pow, rpow_inv_two_pow_two, rpow_inv_two_pow_two, Fintype.card_fin, mul_comm]

variable {Θ : Type*} [Fintype Θ]

/-- **The square-root hybrid summed over the tables.** If on every table
`√(P θ) ≤ √(Q θ) + ∑_{j<N} √(4 · μ θ j)`, then
`√(∑_θ P θ) ≤ √(∑_θ Q θ) + 2 √(N · ∑_θ ∑_{j<N} μ θ j)`: the Minkowski inequality over the tables
and the Cauchy-Schwarz inequality over the calls. -/
theorem rpow_inv_two_sum_le_of_forall (P Q : Θ → ℝ≥0∞) (μ : Θ → ℕ → ℝ≥0∞) (N : ℕ)
    (h : ∀ θ, P θ ^ (2⁻¹ : ℝ) ≤ Q θ ^ (2⁻¹ : ℝ) + ∑ j ∈ range N, (4 * μ θ j) ^ (2⁻¹ : ℝ)) :
    (∑ θ, P θ) ^ (2⁻¹ : ℝ) ≤
      (∑ θ, Q θ) ^ (2⁻¹ : ℝ) + 2 * (N * ∑ θ, ∑ j ∈ range N, μ θ j) ^ (2⁻¹ : ℝ) := by
  set b : Θ → ℝ≥0∞ := fun θ ↦ ∑ j ∈ range N, (4 * μ θ j) ^ (2⁻¹ : ℝ) with hb
  have hP : ∀ θ, P θ ≤ (Q θ ^ (2⁻¹ : ℝ) + b θ) ^ (2 : ℝ) := fun θ ↦ by
    rw [ENNReal.rpow_two, ← rpow_inv_two_pow_two (P θ)]
    gcongr
    exact h θ
  have hbsq : ∀ θ, b θ ^ (2 : ℝ) ≤ 4 * (N * ∑ j ∈ range N, μ θ j) := fun θ ↦ by
    rw [ENNReal.rpow_two, hb]
    refine (sq_sum_range_rpow_inv_two_le (fun j ↦ 4 * μ θ j) N).trans ?_
    rw [← Finset.mul_sum, mul_left_comm]
  have hmink := ENNReal.Lp_add_le univ (fun θ ↦ Q θ ^ (2⁻¹ : ℝ)) b (p := 2) one_le_two
  simp only [one_div] at hmink
  calc (∑ θ, P θ) ^ (2⁻¹ : ℝ)
      ≤ (∑ θ, (Q θ ^ (2⁻¹ : ℝ) + b θ) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) := by
        gcongr
        exact hP _
    _ ≤ (∑ θ, (Q θ ^ (2⁻¹ : ℝ)) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) + (∑ θ, b θ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) := hmink
    _ ≤ (∑ θ, Q θ) ^ (2⁻¹ : ℝ) + (∑ θ, 4 * (N * ∑ j ∈ range N, μ θ j)) ^ (2⁻¹ : ℝ) := by
        gcongr with θ
        · rw [ENNReal.rpow_two, rpow_inv_two_pow_two]
        · exact hbsq θ
    _ = (∑ θ, Q θ) ^ (2⁻¹ : ℝ) + 2 * (N * ∑ θ, ∑ j ∈ range N, μ θ j) ^ (2⁻¹ : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          four_rpow_inv_two]

end sums

namespace SufCma

open leanSphincs.Model

variable [Params]

/-! ## The laws and the hidden weights -/

/-- **The law of the hardwired game against the programmed runtime** (cells hardwired by program
calls only), the verdict observed. -/
noncomputable def programmedLaw (θ : DecomposedTable) (A : SchemeAdversary) :
    MeasureTheory.Measure Bool :=
  (programmedRuntime RateBits CapacityBits ()).evalDistMap .instruments
    (hardwiredGame (tableData θ) A) (SubState.basis ()) (fun p ↦ p.2.2)

/-- **The hidden weight of a call**: the hidden mass, at the hidden cells `hidden`, of the input
of the `j`-th call of the hardwired game against the programmed runtime. -/
noncomputable def hiddenWeight (θ : DecomposedTable) (A : SchemeAdversary)
    (hidden : HiddenCells RateBits CapacityBits) (j : ℕ) : ℝ≥0∞ :=
  (programmedRuntime RateBits CapacityBits ()).queryWeight .instruments (hiddenMass hidden)
    (hardwiredGame (tableData θ) A)
    ((SubState.basis ()).matrix ⊗ₖ (programmedRuntime RateBits CapacityBits ()).init.matrix) j

variable (θ : DecomposedTable) (A : SchemeAdversary)

/-- **The hybrid at one table**: for hidden cells covering the honest log,
`√P_table ≤ √P_programmed + ∑ⱼ √(4 · hiddenWeight j)`. -/
theorem rpow_inv_two_tableLaw_le {hidden : HiddenCells RateBits CapacityBits}
    (hcover : (honestLog θ).CoveredBy hidden) :
    tableLaw θ A {true} ^ (2⁻¹ : ℝ) ≤ programmedLaw θ A {true} ^ (2⁻¹ : ℝ) +
      ∑' j, (4 * hiddenWeight θ A hidden j) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_evalDistMap_tableRuntime_le .instruments (honestLog θ) () hcover
    (hardwiredGame (tableData θ) A) (SubState.basis ()) (fun p ↦ p.2.2)
    (measurableSet_singleton true) (μ := hiddenWeight θ A hidden) fun _ ↦ le_rfl

/-! ## The number of calls -/

/-- **The calls of the hardwired game**: six sponge calls per permutation call of the adversary,
the signer's reads and the batch's program calls per signing request, the verifier's reads. -/
theorem isTotalQueryBound_hardwiredGame {calls num_signatures signBound batchBound : ℕ}
    (hperm : ∀ pk, CallsAtMost (A pk) calls)
    (hrounds : ∀ message f,
      3 * hashRounds (queries f (digestComputation (tableData θ).secretKey message)) ≤ signBound)
    (hbatch : ∀ log message answer, (batchPorts θ log message answer).length ≤ batchBound)
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    (hardwiredGame (tableData θ) A).IsTotalQueryBound
      (6 * calls + ((signBound + batchBound) * num_signatures + 3 * verifyRoundBound)) := by
  have h := (isChargeBound_hardwiredGame_quantum (tableData θ) A hperm).add
    (isChargeBound_hardwiredGame_classical (tableData θ) A hrounds hbatch hsign)
  unfold QuantumComp.IsTotalQueryBound
  refine isChargeBound_of_le (fun B c ↦ ?_) h
  rcases c with o | ⟨port, E, ℓ⟩
  · exact Nat.zero_le _
  · change 1 ≤ quantumCharge port + classicalCharge port
    unfold quantumCharge classicalCharge
    split_ifs <;> omega

/-- No hidden weight at or beyond the number of calls. -/
theorem hiddenWeight_eq_zero_of_le (hidden : HiddenCells RateBits CapacityBits) {N j : ℕ}
    (hN : (hardwiredGame (tableData θ) A).IsTotalQueryBound N) (hj : N ≤ j) :
    hiddenWeight θ A hidden j = 0 :=
  QuantumRuntime.queryWeight_eq_zero_of_isTotalQueryBound _ _ hN hj _

/-- The hidden weights, summed over the calls. -/
theorem tsum_hiddenWeight_eq_sum_range (hidden : HiddenCells RateBits CapacityBits) {N : ℕ}
    (hN : (hardwiredGame (tableData θ) A).IsTotalQueryBound N) :
    ∑' j, (4 * hiddenWeight θ A hidden j) ^ (2⁻¹ : ℝ) =
      ∑ j ∈ range N, (4 * hiddenWeight θ A hidden j) ^ (2⁻¹ : ℝ) :=
  tsum_eq_sum fun j hj ↦ by
    rw [hiddenWeight_eq_zero_of_le θ A hidden hN (not_lt.mp (mt Finset.mem_range.mpr hj)),
      mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)]

/-! ## The hybrid summed over the tables -/

variable (hidden : DecomposedTable → HiddenCells RateBits CapacityBits)

/-- **The hybrid summed over the tables**: for hidden cells covering each honest log and at most
`N` calls, `√(∑_θ P_table θ) ≤ √(∑_θ P_programmed θ) + 2 √(N · ∑_θ ∑_{j<N} hiddenWeight θ j)`. -/
theorem rpow_inv_two_sum_tableLaw_le (hcover : ∀ θ, (honestLog θ).CoveredBy (hidden θ)) {N : ℕ}
    (hN : ∀ θ, (hardwiredGame (tableData θ) A).IsTotalQueryBound N) :
    (∑ θ, tableLaw θ A {true}) ^ (2⁻¹ : ℝ) ≤
      (∑ θ, programmedLaw θ A {true}) ^ (2⁻¹ : ℝ) +
        2 * (N * ∑ θ, ∑ j ∈ range N, hiddenWeight θ A (hidden θ) j) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_sum_le_of_forall _ _ _ N fun θ ↦ by
    have h := rpow_inv_two_tableLaw_le θ A (hcover θ)
    rwa [tsum_hiddenWeight_eq_sum_range θ A (hidden θ) (hN θ)] at h

/-- **The hybrid at the game**: the game's law summed over the tables is the hardwired game's
law against the table runtime at the honest log (the counting identity), so
`√(∑_θ P_game θ) ≤ √(∑_θ P_programmed θ) + 2 √(N · ∑_θ ∑_{j<N} hiddenWeight θ j)`. -/
theorem rpow_inv_two_sum_gameLaw_le (hcover : ∀ θ, (honestLog θ).CoveredBy (hidden θ)) {N : ℕ}
    (hN : ∀ θ, (hardwiredGame (tableData θ) A).IsTotalQueryBound N) :
    (∑ θ, gameLaw θ A {true}) ^ (2⁻¹ : ℝ) ≤
      (∑ θ, programmedLaw θ A {true}) ^ (2⁻¹ : ℝ) +
        2 * (N * ∑ θ, ∑ j ∈ range N, hiddenWeight θ A (hidden θ) j) ^ (2⁻¹ : ℝ) := by
  rw [sum_apply_eq_sum_apply_of_sum_eq _ _ {true} (sum_gameLaw_eq_sum_tableLaw_all A)]
  exact rpow_inv_two_sum_tableLaw_le A hidden hcover hN

end SufCma

end leanSphincs.Quantum
