module

public import Quantum.HiddenHybrid

@[expose] public section

/-!
# The hiding hybrid between two table runtimes

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6). The hiding hybrid of
`Quantum/HiddenHybrid.lean` compares the table runtime at a table with the programmed runtime.
The squeeze cells of the seed derivations leave the table at no cost in two steps, the first of
which is the same hybrid **between two table runtimes**: the table runtime at `table` against
the table runtime at `table'`, where the two tables differ only at hidden cells
(`HardwiredCells.DifferWithin`). The Kraus weight of the difference of the two runtimes at any
call is at most `4` times the hidden mass of its input (`tableKrausWeight_le_hiddenMass`), and
the square-root hybrid follows (`rpow_inv_two_evalDistMap_tableRuntime_le_tableRuntime`), with
the hidden masses measured in the run against the runtime at `table'`.

Status: no security theorem is proved here.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The views over two tables agree at a cell where the tables agree or the hardwired cells are
set. -/
theorem or_eq_or_of_not_hidden {Cell Value : Type} {hardwired table table' : Cell → Option Value}
    {hidden : Set Cell} (htable : ∀ cell, table cell ≠ table' cell → cell ∈ hidden) {cell : Cell}
    (hcell : ¬ (cell ∈ hidden ∧ hardwired cell = none)) :
    (hardwired cell).or (table cell) = (hardwired cell).or (table' cell) := by
  rcases hw : hardwired cell with _ | v
  · have heq : table cell = table' cell := by
      by_contra hne
      exact hcell ⟨htable cell hne, hw⟩
    simp [heq]
  · rfl

/-- The cells at which two tables differ lie in the hidden sets. -/
def HardwiredCells.DifferWithin (table table' : HardwiredCells Rate Capacity)
    (hidden : HiddenCells Rate Capacity) : Prop :=
  (∀ block, table.1 block ≠ table'.1 block → block ∈ hidden.capacityKeyIn) ∧
    (∀ rateMid, table.2.1 rateMid ≠ table'.2.1 rateMid → rateMid ∈ hidden.capacityKeyOut) ∧
    (∀ capacity, table.2.2 capacity ≠ table'.2.2 capacity → capacity ∈ hidden.rateKey)

variable [AddCommGroup Rate] [AddCommGroup Capacity]

variable (Rate Capacity) in
/-- The difference of the Kraus operators of the table runtimes at `table'` and at `table`. -/
noncomputable def tableKrausDifference (table table' : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    Matrix ((hardwiredSpec Rate Capacity Memory).Out port ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ :=
  tableKraus Rate Capacity table' memory₀ port r - tableKraus Rate Capacity table memory₀ port r

/-- **A program call.** The two table runtimes program alike, so the difference has weight
`0`. -/
theorem tableKrausWeight_program_eq_zero (table table' : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : ProgramPort Rate Capacity)
    (σ : Matrix ((hardwiredSpec Rate Capacity Memory).In (.inr port) ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In (.inr port) ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ) :
    QuantumRuntime.krausWeight (tableKrausDifference Rate Capacity table table' memory₀)
      (.inr port) σ = 0 := by
  rw [QuantumRuntime.krausWeight]
  refine tsum_eq_zero_iff.2 fun r ↦ ?_
  rw [MatrixMap.conj_apply,
    show tableKrausDifference Rate Capacity table table' memory₀ (.inr port) r = 0 from
      sub_self _]
  have h0 : ∀ {a b : Type} [Fintype a] [Fintype b] (τ : Matrix a a ℂ),
      ((0 : Matrix b a ℂ) * τ * (0 : Matrix b a ℂ)ᴴ).trace.re ≤ 0 := fun _ ↦ by simp
  exact ENNReal.ofReal_eq_zero.2 (h0 (b := (hardwiredSpec Rate Capacity Memory).Out (.inr port) ×
    QReg.of (HardwiredRegister Rate Capacity Memory)) σ)

/-- **An adversary or read call.** The Kraus weight of the difference of the two table runtimes
at any call is at most `4` times the hidden mass of its input, for hidden sets containing the
cells at which the tables differ. -/
theorem tableKrausWeight_le_hiddenMass [Nonempty Rate] [Nonempty Capacity]
    (table table' : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {hidden : HiddenCells Rate Capacity} (htable : table.DifferWithin table' hidden)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ} (hσ : σ.PosSemidef) :
    QuantumRuntime.krausWeight (tableKrausDifference Rate Capacity table table' memory₀) port σ ≤
      4 * hiddenMass hidden port σ := by
  obtain ⟨hIn, hOut, hRate⟩ := htable
  rcases port with (port | port) | port
  · cases port with
    | capacityKeyIn =>
      exact tsum_ofReal_trace_conj_hardwiredPort_sub_le _ _ _
        (fun q q' h1 h2 ↦ by simp [h1, h2])
        (fun q hq ↦ by
          simp only [hardwiredView,
            or_eq_or_of_not_hidden (hardwired := q.2.2.1.1) (cell := q.1.1) hIn hq])
        hσ
    | capacityKeyOut =>
      exact tsum_ofReal_trace_conj_hardwiredPort_sub_le _ _ _
        (fun q q' h1 h2 ↦ by simp [h1, h2])
        (fun q hq ↦ by
          simp only [hardwiredView,
            or_eq_or_of_not_hidden (hardwired := q.2.2.1.2.1) (cell := q.1.1) hOut hq])
        hσ
    | rateKey =>
      exact tsum_ofReal_trace_conj_hardwiredPort_sub_le _ _ _
        (fun q q' h1 h2 ↦ by simp [h1, h2])
        (fun q hq ↦ by
          simp only [hardwiredView,
            or_eq_or_of_not_hidden (hardwired := q.2.2.1.2.2) (cell := q.1.1) hRate hq])
        hσ
  · cases port with
    | readCapacityKeyIn block update =>
      refine tsum_ofReal_trace_conj_sub_le
        (tableReadPortKraus table' (.readCapacityKeyIn block update))
        (tableReadPortKraus table (.readCapacityKeyIn block update))
        (sum_tableReadKrausCapacityKeyIn table' block update)
        (sum_tableReadKrausCapacityKeyIn table block update)
        {p : Unit × HardwiredRegister Rate Capacity Memory |
          block ∈ hidden.capacityKeyIn ∧ p.2.2.1.1 block = none}
        (fun r ↦ sub_eq_sub_mul_setProjector _ _ _ fun p q hq ↦ ?_) hσ
      simp only [tableReadPortKraus, tableReadKrausCapacityKeyIn, kroneckerMap_apply,
        classicalKraus_apply]
      rw [cellRead_congr (hardwired := (hardwiredView q.2.2.1 table').1)
        (hardwired' := (hardwiredView q.2.2.1 table).1)
        (by simp only [hardwiredView,
          or_eq_or_of_not_hidden (hardwired := q.2.2.1.1) (cell := block) hIn hq])]
    | readCapacityKeyOut rateMid update =>
      refine tsum_ofReal_trace_conj_sub_le
        (tableReadPortKraus table' (.readCapacityKeyOut rateMid update))
        (tableReadPortKraus table (.readCapacityKeyOut rateMid update))
        (sum_tableReadKrausCapacityKeyOut table' rateMid update)
        (sum_tableReadKrausCapacityKeyOut table rateMid update)
        {p : Unit × HardwiredRegister Rate Capacity Memory |
          rateMid ∈ hidden.capacityKeyOut ∧ p.2.2.1.2.1 rateMid = none}
        (fun r ↦ sub_eq_sub_mul_setProjector _ _ _ fun p q hq ↦ ?_) hσ
      simp only [tableReadPortKraus, tableReadKrausCapacityKeyOut, kroneckerMap_apply,
        classicalKraus_apply]
      rw [cellRead_congr (hardwired := (hardwiredView q.2.2.1 table').2.1)
        (hardwired' := (hardwiredView q.2.2.1 table).2.1)
        (by simp only [hardwiredView,
          or_eq_or_of_not_hidden (hardwired := q.2.2.1.2.1) (cell := rateMid) hOut hq])]
    | readRateKey capacity update =>
      refine tsum_ofReal_trace_conj_sub_le
        (tableReadPortKraus table' (.readRateKey capacity update))
        (tableReadPortKraus table (.readRateKey capacity update))
        (sum_tableReadKrausRateKey table' capacity update)
        (sum_tableReadKrausRateKey table capacity update)
        {p : Unit × HardwiredRegister Rate Capacity Memory |
          capacity ∈ hidden.rateKey ∧ p.2.2.1.2.2 capacity = none}
        (fun r ↦ sub_eq_sub_mul_setProjector _ _ _ fun p q hq ↦ ?_) hσ
      simp only [tableReadPortKraus, tableReadKrausRateKey, kroneckerMap_apply,
        classicalKraus_apply]
      rw [cellRead_congr (hardwired := (hardwiredView q.2.2.1 table').2.2)
        (hardwired' := (hardwiredView q.2.2.1 table).2.2)
        (by simp only [hardwiredView,
          or_eq_or_of_not_hidden (hardwired := q.2.2.1.2.2) (cell := capacity) hRate hq])]
  · rw [tableKrausWeight_program_eq_zero]
    exact zero_le

/-! ## The hybrid -/

section hybrid

variable [Nonempty Rate] [Nonempty Capacity] {L : LocalSig.{u, v}} (I : L.Interp)
  {W : QReg → Type w} {A : QReg} {γ : Type*} [MeasurableSpace γ]

/-- **The square-root hybrid between two table runtimes**, with the Kraus weights of the
differences on the inputs of the calls of the run against the runtime at `table'`. -/
theorem rpow_inv_two_evalDistMap_tableRuntime_le_tableRuntime_krausWeight
    (table table' : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) {s : Set γ} (hs : MeasurableSet s) :
    (tableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) ≤
      (tableRuntime Rate Capacity table' memory₀).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) +
        ∑' j, (tableRuntime Rate Capacity table' memory₀).queryWeight I
          (QuantumRuntime.krausWeight (tableKrausDifference Rate Capacity table table' memory₀)) x
          (ρ.matrix ⊗ₖ (tableRuntime Rate Capacity table' memory₀).init.matrix) j ^ (2⁻¹ : ℝ) :=
  QuantumRuntime.rpow_inv_two_outcomeLawWith_le' I (hybridStart Rate Capacity memory₀)
    (tableRuntime_branch table' memory₀) (tableRuntime_branch table memory₀) x ρ f hs

/-- **The table runtime at `table` against the table runtime at `table'`.** If the two tables
differ at hidden cells only and the hidden mass of the `j`-th call of the run against the runtime
at `table'` is at most `μ j`, then `√P_table ≤ √P_table' + ∑ⱼ √(4 μ j)`. -/
theorem rpow_inv_two_evalDistMap_tableRuntime_le_tableRuntime
    (table table' : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {hidden : HiddenCells Rate Capacity} (htable : table.DifferWithin table' hidden)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) {s : Set γ} (hs : MeasurableSet s) {μ : ℕ → ℝ≥0∞}
    (hhidden : ∀ j, (tableRuntime Rate Capacity table' memory₀).queryWeight I (hiddenMass hidden)
      x (ρ.matrix ⊗ₖ (tableRuntime Rate Capacity table' memory₀).init.matrix) j ≤ μ j) :
    (tableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) ≤
      (tableRuntime Rate Capacity table' memory₀).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) +
        ∑' j, (4 * μ j) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_evalDistMap_tableRuntime_le_tableRuntime_krausWeight I table table'
    memory₀ x ρ f hs).trans (add_le_add le_rfl ?_)
  refine tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc (tableRuntime Rate Capacity table' memory₀).queryWeight I
        (QuantumRuntime.krausWeight (tableKrausDifference Rate Capacity table table' memory₀)) x
        (ρ.matrix ⊗ₖ (tableRuntime Rate Capacity table' memory₀).init.matrix) j
      ≤ (tableRuntime Rate Capacity table' memory₀).queryWeight I
          (fun port σ ↦ 4 * hiddenMass hidden port σ) x
          (ρ.matrix ⊗ₖ (tableRuntime Rate Capacity table' memory₀).init.matrix) j :=
        (tableRuntime Rate Capacity table' memory₀).queryWeight_mono I
          (fun port _ hσ ↦ tableKrausWeight_le_hiddenMass table table' memory₀ htable port hσ) x
          (ρ.prod (tableRuntime Rate Capacity table' memory₀).init).posSemidef j
    _ = 4 * (tableRuntime Rate Capacity table' memory₀).queryWeight I (hiddenMass hidden) x
          (ρ.matrix ⊗ₖ (tableRuntime Rate Capacity table' memory₀).init.matrix) j :=
        (tableRuntime Rate Capacity table' memory₀).queryWeight_const_mul I 4 x _ j
    _ ≤ 4 * μ j := by gcongr; exact hhidden j

end hybrid

end leanSphincs.Quantum
