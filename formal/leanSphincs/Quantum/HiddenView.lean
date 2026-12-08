module

public import leanSphincs.Quantum.HiddenHybrid

@[expose] public section

/-!
# The view lemma of the hidden-cell hybrid

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), second part. The hybrid between the table
runtime and the programmed runtime (`Quantum/HiddenHybrid.lean`) costs, at every call of the
programmed runtime, the mass of the call's input on hidden honest cells. This file bounds those
masses on average over the honest table, generically: the honest table is any finite type `Θ`
reparametrized into public data and a uniform hidden value.

* `queryWeight_add`, `sum_queryWeight_le`: weights add up; weights whose sum over a finite family
  is at most `c` times the trace give `j`-th call weights whose sum is at most `c` times the
  trace of the initial state.
* `avg_queryWeight_le` (**the view lemma, averaged**): reparametrize the uniformly drawn tables
  `θ` by `e : Θ ≃ P × V` into public data `p` and a hidden value `v`. If, on a set `G` of
  tables, the run of the programmed runtime up to its `j`-th call is a function of `p` and the
  weight of that call is a weight `w p v` whose sum over `v` is at most `c` times the trace, then
  the average weight is at most `c / |V|` plus the fraction of tables outside `G`.
* `sum_hiddenMass_le`: if every cell lies in the hidden sets of at most `k` members of a family,
  the hidden masses of an input add up to at most `k` times its trace; `hiddenMass_le`,
  `hiddenMass_union_le`: the mass is at most the trace and subadditive in the hidden sets.
* `avg_hiddenMass_le_of_multiplicity`: for a family of hidden sets indexed by the hidden value,
  in which every cell is hidden for at most one value, the average hidden mass of the `j`-th
  call is at most `1 / |V|` plus the fraction of tables outside `G`. This is the shape the
  scheme layer instantiates: at the seed-keyed cells with `V = MasterSeed` (`2^-256` per call),
  and at the cells keyed by the randomizer secret `walk_step`.
* `slotCells`, `avg_hiddenMass_slots_le`: hidden values `v : S → D` of several slots, jointly
  uniform, and the cells that hold the hidden value of their slot: average mass at most `1 / |D|`
  per call, whatever `|S|`.

**Status.** Generic bounds on average hidden masses; nothing here is specific to leanSphincs
and no security theorem is proved.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Averages of query weights -/

section weights

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- Weights add up. -/
theorem queryWeight_add
    (w₁ w₂ : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (x : QuantumComp L spec W A) (ρ : Matrix (A × R.D) (A × R.D) ℂ) (j : ℕ) :
    R.queryWeight I (fun port σ ↦ w₁ port σ + w₂ port σ) x ρ j =
      R.queryWeight I w₁ x ρ j + R.queryWeight I w₂ x ρ j := by
  induction x using QuantumComp.inductionOn generalizing j with
  | pure _ _ => simp
  | primBind _ o k ih =>
    simp only [queryWeight_primBind, ih, tsum_add]
  | queryBind _ i E ℓ k ih =>
    cases j with
    | zero => rfl
    | succ j => simp only [queryWeight_queryBind_succ, ih, tsum_add]

/-- **Weights of a finite family.** If the weights `w v` add up, on every positive semidefinite
input, to at most `c` times its trace, the weights of the `j`-th call add up to at most `c`
times the trace of the initial state. -/
theorem sum_queryWeight_le {V : Type*} [Fintype V]
    (w : V → ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞) (c : ℝ≥0∞)
    (hw : ∀ port σ, σ.PosSemidef → ∑ v, w v port σ ≤ c * ENNReal.ofReal σ.trace.re)
    (x : QuantumComp L spec W A) {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef)
    (j : ℕ) : ∑ v, R.queryWeight I (w v) x ρ j ≤ c * ENNReal.ofReal ρ.trace.re := by
  have h := R.tsum_queryWeight I w x ρ j
  rw [tsum_fintype] at h
  rw [h]
  calc R.queryWeight I (fun port σ ↦ ∑' v, w v port σ) x ρ j
      ≤ R.queryWeight I (fun _ σ ↦ c * ENNReal.ofReal σ.trace.re) x ρ j :=
        R.queryWeight_mono I (fun port σ hσ ↦ by rw [tsum_fintype]; exact hw port σ hσ) x hρ j
    _ = c * R.queryWeight I (fun _ σ ↦ ENNReal.ofReal σ.trace.re) x ρ j :=
        R.queryWeight_const_mul I c x ρ j
    _ ≤ c * ENNReal.ofReal ρ.trace.re := by
        gcongr
        exact R.queryWeight_le_ofReal_trace I (fun _ _ _ ↦ le_rfl) x hρ j

/-- **The view lemma, averaged.** Draw the table `θ` uniformly and reparametrize it by
`e : Θ ≃ P × V` into public data and a hidden value, so that the hidden value is uniform and
independent of the public data. Let `f θ` be the weight of the `j`-th call of the run for `θ`.
On the tables of `G`, the run is that of the program `x p` from `ρ p` for the public data `p`,
and `f θ` is at most the `j`-th call weight `w p v`, where the weights `w p v` add up over the
hidden values to at most `c` times the trace; elsewhere `f θ ≤ 1`. Then the average of `f` is
at most `c / |V|` plus the fraction of tables outside `G`. -/
theorem avg_queryWeight_le {Θ P V : Type*} [Fintype Θ] [Fintype P] [Fintype V]
    (e : Θ ≃ P × V) (f : Θ → ℝ≥0∞) (x : P → QuantumComp L spec W A)
    (ρ : P → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ p, (ρ p).PosSemidef)
    (hρ₁ : ∀ p, ENNReal.ofReal (ρ p).trace.re ≤ 1)
    (w : P → V → ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (c : ℝ≥0∞)
    (hw : ∀ p port σ, σ.PosSemidef → ∑ v, w p v port σ ≤ c * ENNReal.ofReal σ.trace.re) (j : ℕ)
    (G : Finset Θ)
    (hG : ∀ θ ∈ G, f θ ≤ R.queryWeight I (w (e θ).1 (e θ).2) (x (e θ).1) (ρ (e θ).1) j)
    (hB : ∀ θ ∉ G, f θ ≤ 1) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ ≤
      c * (Fintype.card V : ℝ≥0∞)⁻¹ +
        (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ - G.card : ℕ) : ℝ≥0∞) := by
  classical
  rw [← Finset.card_compl G]
  set g : P × V → ℝ≥0∞ := fun q ↦ R.queryWeight I (w q.1 q.2) (x q.1) (ρ q.1) j
  have hsum : ∑ θ, g (e θ) ≤ Fintype.card P * c := by
    rw [e.sum_comp g, Fintype.sum_prod_type]
    calc ∑ p, ∑ v, g (p, v) ≤ ∑ _p : P, c * 1 := Finset.sum_le_sum fun p _ ↦
          (sum_queryWeight_le R I (w p) c (hw p) (x p) (hρ p) j).trans (by gcongr; exact hρ₁ p)
      _ = Fintype.card P * c := by simp [Finset.card_univ]
  have hf : ∑ θ, f θ ≤ Fintype.card P * c + Gᶜ.card := by
    rw [← Finset.sum_add_sum_compl G f]
    refine add_le_add ((Finset.sum_le_sum hG).trans
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ G)).trans hsum)) ?_
    calc ∑ θ ∈ Gᶜ, f θ ≤ ∑ _θ ∈ Gᶜ, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun θ hθ ↦ hB θ (Finset.mem_compl.mp hθ)
      _ = Gᶜ.card := by simp
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  calc ((Fintype.card P : ℝ≥0∞) * Fintype.card V)⁻¹ * ∑ θ, f θ
      ≤ ((Fintype.card P : ℝ≥0∞) * Fintype.card V)⁻¹ * (Fintype.card P * c + Gᶜ.card) := by
        gcongr
    _ = ((Fintype.card P : ℝ≥0∞) * Fintype.card V)⁻¹ * (Fintype.card P * c) +
          ((Fintype.card P : ℝ≥0∞) * Fintype.card V)⁻¹ * Gᶜ.card := mul_add _ _ _
    _ ≤ c * (Fintype.card V : ℝ≥0∞)⁻¹ +
          ((Fintype.card P : ℝ≥0∞) * Fintype.card V)⁻¹ * Gᶜ.card := by
        refine add_le_add ?_ le_rfl
        rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inl (ENNReal.natCast_ne_top _))]
        by_cases hP : (Fintype.card P : ℝ≥0∞) = 0
        · simp [hP]
        · refine le_of_eq ?_
          rw [show (Fintype.card P : ℝ≥0∞)⁻¹ * (Fintype.card V : ℝ≥0∞)⁻¹ *
              (Fintype.card P * c) =
              ((Fintype.card P : ℝ≥0∞)⁻¹ * Fintype.card P) *
                (c * (Fintype.card V : ℝ≥0∞)⁻¹) by ring,
            ENNReal.inv_mul_cancel hP (ENNReal.natCast_ne_top _), one_mul]

end weights

/-! ## Hidden masses of families of hidden sets -/

section masses

/-- The trace of a positive semidefinite operator is the sum of its diagonal entries, in
`ℝ≥0∞`. -/
theorem ofReal_trace_re_eq_sum {α : Type} [Fintype α] (σ : Matrix α α ℂ) (hσ : σ.PosSemidef) :
    ENNReal.ofReal σ.trace.re = ∑ a, ENNReal.ofReal (σ a a).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := a))).1

/-- **Masses of a family of sets.** If every basis state lies in the sets `S v` for a total
weight of at most `k` (at most `k` of them), the masses of the sets add up to at most `k` times
the trace. -/
theorem sum_diagonalMass_le {V α : Type} [Fintype V] [Fintype α] (S : V → Set α) (k : ℝ≥0∞)
    (hS : ∀ a, ∑ v, (S v).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ≤ k) {σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) : ∑ v, diagonalMass (S v) σ ≤ k * ENNReal.ofReal σ.trace.re := by
  rw [ofReal_trace_re_eq_sum σ hσ, Finset.mul_sum]
  simp only [diagonalMass]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  calc ∑ v, (S v).indicator (fun a ↦ ENNReal.ofReal (σ a a).re) a
      = (∑ v, (S v).indicator (fun _ ↦ (1 : ℝ≥0∞)) a) * ENNReal.ofReal (σ a a).re := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : a ∈ S v <;> simp [h]
    _ ≤ k * ENNReal.ofReal (σ a a).re := by gcongr; exact hS a

/-- The mass of a set is at most the trace. -/
theorem diagonalMass_le {α : Type} [Fintype α] (S : Set α) {σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) : diagonalMass S σ ≤ ENNReal.ofReal σ.trace.re := by
  have h := sum_diagonalMass_le (V := Unit) (fun _ ↦ S) 1 (fun a ↦ by
    by_cases ha : a ∈ S <;> simp [ha]) hσ
  simpa using h

/-- The mass of a union is at most the sum of the masses. -/
theorem diagonalMass_union_le {α : Type} [Fintype α] (S T : Set α) (σ : Matrix α α ℂ) :
    diagonalMass (S ∪ T) σ ≤ diagonalMass S σ + diagonalMass T σ := by
  simp only [diagonalMass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [hS, hT]

/-- The mass is monotone in the set. -/
theorem diagonalMass_mono {α : Type} [Fintype α] {S T : Set α} (h : S ⊆ T) (σ : Matrix α α ℂ) :
    diagonalMass S σ ≤ diagonalMass T σ :=
  Finset.sum_le_sum fun _ _ ↦ Set.indicator_le_indicator_of_subset h (fun _ ↦ by simp) _

/-- The multiplicity of a family of sets bounds that of a family of sets mapped into it. -/
theorem sum_indicator_le_of_mem {V α β : Type} [Fintype V] {S : V → Set α} {T : V → Set β}
    (g : α → β) (hST : ∀ v a, a ∈ S v → g a ∈ T v) {k : ℝ≥0∞}
    (hT : ∀ b, ∑ v, (T v).indicator (fun _ ↦ (1 : ℝ≥0∞)) b ≤ k) (a : α) :
    ∑ v, (S v).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ≤ k := by
  refine (Finset.sum_le_sum fun v _ ↦ ?_).trans (hT (g a))
  by_cases h : a ∈ S v
  · simp [h, hST v a h]
  · simp [h]

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- Every cell is in the hidden sets of at most `k` members of a family of hidden sets. -/
def HiddenCells.Multiplicity {V : Type} [Fintype V] (hidden : V → HiddenCells Rate Capacity)
    (k : ℝ≥0∞) : Prop :=
  (∀ block, ∑ v, (hidden v).capacityKeyIn.indicator (fun _ ↦ (1 : ℝ≥0∞)) block ≤ k) ∧
    (∀ rateMid, ∑ v, (hidden v).capacityKeyOut.indicator (fun _ ↦ (1 : ℝ≥0∞)) rateMid ≤ k) ∧
    (∀ capacity, ∑ v, (hidden v).rateKey.indicator (fun _ ↦ (1 : ℝ≥0∞)) capacity ≤ k)

/-- **Hidden masses of a family of hidden sets.** If every cell lies in the hidden sets of at
most `k` members of the family (in weight), the hidden masses of an input add up to at most `k`
times its trace, at every port. -/
theorem sum_hiddenMass_le {V : Type} [Fintype V] (hidden : V → HiddenCells Rate Capacity)
    (k : ℝ≥0∞) (hmult : HiddenCells.Multiplicity hidden k)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ} (hσ : σ.PosSemidef) :
    ∑ v, hiddenMass (Memory := Memory) (hidden v) port σ ≤ k * ENNReal.ofReal σ.trace.re := by
  obtain ⟨hIn, hOut, hRate⟩ := hmult
  rcases port with ((_ | _ | _) | (⟨block, update⟩ | ⟨rateMid, update⟩ | ⟨capacity, update⟩)) |
    port
  · exact sum_diagonalMass_le
      (fun v ↦ {p : (Rate × Capacity) × HardwiredRegister Rate Capacity Memory |
        p.1.1 ∈ (hidden v).capacityKeyIn ∧ p.2.2.1.1 p.1.1 = none}) k
      (sum_indicator_le_of_mem (fun p ↦ p.1.1) (by intro _ _ hp; exact hp.1) hIn) hσ
  · exact sum_diagonalMass_le
      (fun v ↦ {p : (Rate × Capacity) × HardwiredRegister Rate Capacity Memory |
        p.1.1 ∈ (hidden v).capacityKeyOut ∧ p.2.2.1.2.1 p.1.1 = none}) k
      (sum_indicator_le_of_mem (fun p ↦ p.1.1) (by intro _ _ hp; exact hp.1) hOut) hσ
  · exact sum_diagonalMass_le
      (fun v ↦ {p : (Capacity × Rate) × HardwiredRegister Rate Capacity Memory |
        p.1.1 ∈ (hidden v).rateKey ∧ p.2.2.1.2.2 p.1.1 = none}) k
      (sum_indicator_le_of_mem (fun p ↦ p.1.1) (by intro _ _ hp; exact hp.1) hRate) hσ
  · exact sum_diagonalMass_le
      (fun v ↦ {p : Unit × HardwiredRegister Rate Capacity Memory |
        block ∈ (hidden v).capacityKeyIn ∧ p.2.2.1.1 block = none}) k
      (sum_indicator_le_of_mem (fun _ ↦ block) (by intro _ _ hp; exact hp.1) hIn) hσ
  · exact sum_diagonalMass_le
      (fun v ↦ {p : Unit × HardwiredRegister Rate Capacity Memory |
        rateMid ∈ (hidden v).capacityKeyOut ∧ p.2.2.1.2.1 rateMid = none}) k
      (sum_indicator_le_of_mem (fun _ ↦ rateMid) (by intro _ _ hp; exact hp.1) hOut) hσ
  · exact sum_diagonalMass_le
      (fun v ↦ {p : Unit × HardwiredRegister Rate Capacity Memory |
        capacity ∈ (hidden v).rateKey ∧ p.2.2.1.2.2 capacity = none}) k
      (sum_indicator_le_of_mem (fun _ ↦ capacity) (by intro _ _ hp; exact hp.1) hRate) hσ
  · simp [hiddenMass]

/-- A single family member has multiplicity one. -/
theorem HiddenCells.multiplicity_single (hidden : HiddenCells Rate Capacity) :
    HiddenCells.Multiplicity (fun _ : Unit ↦ hidden) 1 := by
  have hu : ∀ {β : Type} (H : Set β) (b : β),
      ∑ _v : Unit, H.indicator (fun _ ↦ (1 : ℝ≥0∞)) b ≤ 1 := fun H b ↦ by
    by_cases hb : b ∈ H <;> simp [hb]
  exact ⟨fun block ↦ hu _ block, fun rateMid ↦ hu _ rateMid, fun capacity ↦ hu _ capacity⟩

/-- The hidden mass of an input is at most its trace. -/
theorem hiddenMass_le (hidden : HiddenCells Rate Capacity)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ} (hσ : σ.PosSemidef) :
    hiddenMass (Memory := Memory) hidden port σ ≤ ENNReal.ofReal σ.trace.re := by
  simpa using sum_hiddenMass_le (V := Unit) (Memory := Memory) (fun _ ↦ hidden) 1
    (HiddenCells.multiplicity_single hidden) port hσ

/-- The union of two sets of hidden cells. -/
def HiddenCells.union (hidden₁ hidden₂ : HiddenCells Rate Capacity) :
    HiddenCells Rate Capacity :=
  ⟨hidden₁.capacityKeyIn ∪ hidden₂.capacityKeyIn, hidden₁.capacityKeyOut ∪ hidden₂.capacityKeyOut,
    hidden₁.rateKey ∪ hidden₂.rateKey⟩

/-- **Hidden masses split over unions** of hidden sets. -/
theorem hiddenMass_union_le (hidden₁ hidden₂ : HiddenCells Rate Capacity)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ) :
    hiddenMass (Memory := Memory) (hidden₁.union hidden₂) port σ ≤
      hiddenMass hidden₁ port σ + hiddenMass hidden₂ port σ := by
  rcases port with ((_ | _ | _) | (⟨block, update⟩ | ⟨rateMid, update⟩ | ⟨capacity, update⟩)) |
    port <;>
    first
    | refine (diagonalMass_mono ?_ σ).trans (diagonalMass_union_le _ _ σ)
      rintro p ⟨hp | hp, hW⟩
      · exact Or.inl ⟨hp, hW⟩
      · exact Or.inr ⟨hp, hW⟩
    | simp [hiddenMass]

end masses

/-! ## The averaged hidden mass of a family keyed by the hidden value -/

section average

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- **The view lemma for a family of hidden sets keyed by the hidden value.** Reparametrize the
uniformly drawn tables `θ` by `e : Θ ≃ P × V` into public data and a hidden value, and let
`hidden v` be the cells hidden for the value `v`, every cell being hidden for at most one value.
If, on the tables of `G`, the run is the program `x p` from `ρ p` for the public data `p`, then
the hidden mass of the `j`-th call of the run against the programmed runtime at the cells
`hidden (e θ).2` of the table's hidden value, averaged over the tables, is at most `1 / |V|`
plus the fraction of tables outside `G`. -/
theorem avg_hiddenMass_le_of_multiplicity {Θ P V : Type} [Fintype Θ] [Fintype P] [Fintype V]
    (e : Θ ≃ P × V) (hidden : V → HiddenCells Rate Capacity)
    (hmult : HiddenCells.Multiplicity hidden 1) (memory₀ : Memory)
    (xθ : Θ → QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (ρθ : Θ → Matrix (A × QReg.of (HardwiredRegister Rate Capacity Memory))
      (A × QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ)
    (hρθ : ∀ θ, (ρθ θ).PosSemidef) (hρθ₁ : ∀ θ, ENNReal.ofReal (ρθ θ).trace.re ≤ 1)
    (x : P → QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (ρ : P → Matrix (A × QReg.of (HardwiredRegister Rate Capacity Memory))
      (A × QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ)
    (hρ : ∀ p, (ρ p).PosSemidef) (hρ₁ : ∀ p, ENNReal.ofReal (ρ p).trace.re ≤ 1)
    (G : Finset Θ) (hG : ∀ θ ∈ G, xθ θ = x (e θ).1 ∧ ρθ θ = ρ (e θ).1) (j : ℕ) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, (programmedRuntime Rate Capacity memory₀).queryWeight I
        (hiddenMass (hidden (e θ).2)) (xθ θ) (ρθ θ) j ≤
      (Fintype.card V : ℝ≥0∞)⁻¹ +
        (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ - G.card : ℕ) : ℝ≥0∞) := by
  have hw : ∀ (_ : P) port σ, σ.PosSemidef →
      ∑ v, hiddenMass (Memory := Memory) (hidden v) port σ ≤ 1 * ENNReal.ofReal σ.trace.re :=
    fun _ port σ hσ ↦ sum_hiddenMass_le (Memory := Memory) hidden 1 hmult port (σ := σ) hσ
  have h := avg_queryWeight_le (programmedRuntime Rate Capacity memory₀) I e
    (fun θ ↦ (programmedRuntime Rate Capacity memory₀).queryWeight I (hiddenMass (hidden (e θ).2))
      (xθ θ) (ρθ θ) j)
    x ρ hρ hρ₁ (fun _ v ↦ hiddenMass (hidden v)) 1 hw j G
    (fun θ hθ ↦ by rw [(hG θ hθ).1, (hG θ hθ).2])
    (fun θ _ ↦ ((programmedRuntime Rate Capacity memory₀).queryWeight_le_ofReal_trace I
      (fun port _ hσ ↦ hiddenMass_le _ port hσ) _ (hρθ θ) j).trans (hρθ₁ θ))
  rwa [one_mul] at h

end average

/-! ## Several hidden values at once -/

section slots

/-- The cells holding hidden values `v : S → D`: a cell names at most one slot, `slot x`, and it
is hidden when the value it holds, `val x`, is that slot's hidden value. -/
def slotCells {α S D : Type} (slot : α → Option S) (val : α → D) (v : S → D) : Set α :=
  {x | ∃ s, slot x = some s ∧ val x = v s}

/-- A cell holds the hidden value of its slot for `|D| ^ (|S| - 1)` of the `|D| ^ |S|` families
of hidden values. -/
theorem sum_indicator_slotCells {α S D : Type} [Fintype S] [DecidableEq S] [Fintype D]
    [DecidableEq D] (slot : α → Option S) (val : α → D) (a : α) :
    ∑ v : S → D, (slotCells slot val v).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ≤
      (Fintype.card D : ℝ≥0∞) ^ (Fintype.card S - 1) := by
  rcases h : slot a with _ | s
  · simp [slotCells, h]
  · have hmem : ∀ v : S → D, a ∈ slotCells slot val v ↔ v s = val a := fun v ↦
      ⟨fun ⟨s', hs', hv⟩ ↦ by
        rw [h, Option.some.injEq] at hs'
        rw [hs', hv],
        fun hv ↦ ⟨s, h, hv.symm⟩⟩
    have hind : ∀ v : S → D, (slotCells slot val v).indicator (fun _ ↦ (1 : ℝ≥0∞)) a =
        if v s = val a then 1 else 0 := fun v ↦ by
      by_cases hv : v s = val a
      · rw [Set.indicator_of_mem ((hmem v).mpr hv)]
        simp [hv]
      · rw [Set.indicator_of_notMem fun h' ↦ hv ((hmem v).mp h')]
        simp [hv]
    rw [Finset.sum_congr rfl fun v _ ↦ hind v, Fintype.sum_equiv (Equiv.funSplitAt s D)
      (fun v : S → D ↦ if v s = val a then (1 : ℝ≥0∞) else 0)
      (fun q ↦ if q.1 = val a then (1 : ℝ≥0∞) else 0) fun v ↦ rfl, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (val a) (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fun, Nat.cast_pow]
    rw [show Fintype.card {j // j ≠ s} = Fintype.card S - 1 by simp]

/-- `|D| ^ (n - 1) / |D| ^ n = 1 / |D|`. -/
theorem pow_pred_mul_inv_pow {d : ℝ≥0∞} (hd : d ≠ 0) (hd' : d ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) :
    d ^ (n - 1) * (d ^ n)⁻¹ = d⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero _ hd))
    (Or.inl (ENNReal.pow_ne_top hd')), ← mul_assoc,
    ENNReal.mul_inv_cancel (pow_ne_zero _ hd) (ENNReal.pow_ne_top hd'), one_mul]

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- The hidden cells of `capacityKeyIn` that hold the hidden values of their slots. -/
def slotHiddenCells {S D : Type} (slot : Rate → Option S) (val : Rate → D) (v : S → D) :
    HiddenCells Rate Capacity :=
  ⟨slotCells slot val v, ∅, ∅⟩

/-- **The view lemma for jointly hidden values.** Reparametrize the uniformly drawn tables by
`e : Θ ≃ P × (S → D)` into public data and the hidden values of the slots `S`, jointly uniform
and independent of the public data. Let the hidden `capacityKeyIn` cells be
`slotCells slot val v`: a cell names at most one slot and is hidden when it holds that slot's
hidden value. If, on `G`, the run is a function of the public data, the hidden mass of the
`j`-th call of the programmed runtime, averaged over the tables, is at most `1 / |D|` plus the
fraction of tables outside `G`, however many slots. -/
theorem avg_hiddenMass_slots_le {Θ P S D : Type} [Fintype Θ] [Fintype P] [Fintype S]
    [DecidableEq S] [Nonempty S] [Fintype D] [DecidableEq D] [Nonempty D]
    (e : Θ ≃ P × (S → D)) (slot : Rate → Option S) (val : Rate → D) (memory₀ : Memory)
    (xθ : Θ → QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (ρθ : Θ → Matrix (A × QReg.of (HardwiredRegister Rate Capacity Memory))
      (A × QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ)
    (hρθ : ∀ θ, (ρθ θ).PosSemidef) (hρθ₁ : ∀ θ, ENNReal.ofReal (ρθ θ).trace.re ≤ 1)
    (x : P → QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (ρ : P → Matrix (A × QReg.of (HardwiredRegister Rate Capacity Memory))
      (A × QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ)
    (hρ : ∀ p, (ρ p).PosSemidef) (hρ₁ : ∀ p, ENNReal.ofReal (ρ p).trace.re ≤ 1)
    (G : Finset Θ) (hG : ∀ θ ∈ G, xθ θ = x (e θ).1 ∧ ρθ θ = ρ (e θ).1) (j : ℕ) :
    (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, (programmedRuntime Rate Capacity memory₀).queryWeight I
        (hiddenMass (slotHiddenCells (Capacity := Capacity) slot val (e θ).2)) (xθ θ) (ρθ θ) j ≤
      (Fintype.card D : ℝ≥0∞)⁻¹ +
        (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ - G.card : ℕ) : ℝ≥0∞) := by
  have hmult : HiddenCells.Multiplicity (fun v ↦ slotHiddenCells (Capacity := Capacity) slot val v)
      ((Fintype.card D : ℝ≥0∞) ^ (Fintype.card S - 1)) :=
    ⟨sum_indicator_slotCells slot val, fun _ ↦ by simp [slotHiddenCells],
      fun _ ↦ by simp [slotHiddenCells]⟩
  have hw : ∀ (_ : P) port σ, σ.PosSemidef →
      ∑ v, hiddenMass (Memory := Memory) (slotHiddenCells (Capacity := Capacity) slot val v)
        port σ ≤
        (Fintype.card D : ℝ≥0∞) ^ (Fintype.card S - 1) * ENNReal.ofReal σ.trace.re :=
    fun _ port σ hσ ↦ sum_hiddenMass_le (Memory := Memory) _ _ hmult port (σ := σ) hσ
  have h := avg_queryWeight_le (programmedRuntime Rate Capacity memory₀) I e
    (fun θ ↦ (programmedRuntime Rate Capacity memory₀).queryWeight I
      (hiddenMass (slotHiddenCells (Capacity := Capacity) slot val (e θ).2)) (xθ θ) (ρθ θ) j)
    x ρ hρ hρ₁ (fun _ v ↦ hiddenMass (slotHiddenCells (Capacity := Capacity) slot val v)) _ hw j G
    (fun θ hθ ↦ by rw [(hG θ hθ).1, (hG θ hθ).2])
    (fun θ _ ↦ ((programmedRuntime Rate Capacity memory₀).queryWeight_le_ofReal_trace I
      (fun port _ hσ ↦ hiddenMass_le _ port hσ) _ (hρθ θ) j).trans (hρθ₁ θ))
  rwa [Fintype.card_fun, Nat.cast_pow, pow_pred_mul_inv_pow (by simp) (by simp)
    Fintype.card_pos] at h

end slots

end leanSphincs.Quantum

end
