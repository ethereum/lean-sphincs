module

public import Quantum.PurifiedLazy
public import Quantum.AdaptiveView

@[expose] public section

/-!
# Averaging the keys of many cells, with sector-dependent weights

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6), the third step of the free-key
route. The averaging of `Quantum/KeyAveraging.lean` is iterated over a finite set of
`capacityKeyIn` cells, for query weights that are diagonal masses of sets allowed to depend on
the values the cells are set to: summed over the values, the weights at the set tables become,
at the free table, the diagonal mass of the **sector set**, which measures each basis state with
the set of the keys it carries at the cells (`sectorSet`, `sum_setCells_eq_of_oneCell`).

* The hidden sets of `Quantum/AdaptiveView.lean` look at the port input and the hardwired cells
  only (`hiddenFixed`), so through tabulating they are the same sets on the purified register
  (`diagonalMass_lift_conj_tabulateBeside`, `hiddenMass_conj_tabulateBeside`).
* A set blind to the key of a cell (`KeyBlindAt`) gives a weight `BlindTo` that key
  (`blindTo_diagonalMass`); every lifted set is blind to every key.
* One cell: `sum_queryWeight_purifiedHardwired_setCell_sector`; the laws need no sector
  (`sum_evalDistMap_purifiedHardwired_setCell`).
* Many cells: the generic induction `sum_setCells_eq_of_oneCell` over the cells of a finset,
  instantiated to the laws (`sum_evalDistMap_purifiedHardwired_setCells`) and the weights
  (`sum_queryWeight_purifiedHardwired_setCells`).

Status: no security theorem is proved here.
-/

open Matrix MeasureTheory
open scoped Kronecker ENNReal NNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Diagonal masses -/

section diagonal

/-- A diagonal mass scales with a nonnegative scalar. -/
theorem diagonalMass_nnreal_smul {α : Type} [Fintype α] (S : Set α) (c : ℝ≥0)
    (σ : Matrix α α ℂ) : diagonalMass S (((c : ℝ) : ℂ) • σ) = c * diagonalMass S σ := by
  simp only [diagonalMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ S
  · simp only [Set.indicator_of_mem ha, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · simp [Set.indicator_of_notMem ha]

/-- The diagonal mass of a set after conjugating by a 0/1 diagonal is the mass of the set cut
down to where the diagonal is one. -/
theorem diagonalMass_conj_diagonal_ite {α : Type} [Fintype α] [DecidableEq α] (S : Set α)
    (P : α → Prop) [DecidablePred P] (σ : Matrix α α ℂ) :
    diagonalMass S (MatrixMap.conj (diagonal fun a ↦ if P a then (1 : ℂ) else 0) σ) =
      diagonalMass (S ∩ {a | P a}) σ := by
  simp only [diagonalMass]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hentry : (MatrixMap.conj (diagonal fun a ↦ if P a then (1 : ℂ) else 0) σ) a a =
      if P a then σ a a else 0 := by
    rw [MatrixMap.conj_apply, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
      Pi.star_apply]
    split_ifs <;> simp
  simp only [Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hentry]
  by_cases hS : a ∈ S <;> by_cases hP : P a <;> simp [hS, hP]

theorem one_kronecker_basisMatrix {l m n : Type} [DecidableEq m] [DecidableEq n] (f : l → m) :
    (1 : Matrix n n ℂ) ⊗ₖ basisMatrix f = basisMatrix (Prod.map id f) := by
  ext ⟨c, a⟩ ⟨d, b⟩
  by_cases h1 : c = d <;> by_cases h2 : a = f b <;> simp [h1, h2]

/-- The diagonal mass of a set after a relabelling of the basis is the mass of its preimage. -/
theorem diagonalMass_conj_basisMatrix_equiv {α : Type} [Fintype α] [DecidableEq α] (S : Set α)
    (e : α ≃ α) (σ : Matrix α α ℂ) :
    diagonalMass S (MatrixMap.conj (basisMatrix e) σ) = diagonalMass (e ⁻¹' S) σ := by
  simp only [diagonalMass, conj_basisMatrix_equiv, submatrix_apply]
  refine (Fintype.sum_equiv e _ _ fun a ↦ ?_).symm
  by_cases h : e a ∈ S <;> simp [Set.indicator, h]

end diagonal

/-! ## Hidden sets through tabulating -/

section lift

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The diagonal of a conjugate by an isometry on a middle factor, summed over that factor. -/
theorem sum_conj_one_kronecker_kronecker_one_apply {C A B E : Type} [Fintype C] [Fintype A]
    [Fintype B] [Fintype E] [DecidableEq C] [DecidableEq A] [DecidableEq E] (K : Matrix B A ℂ)
    (hK : Kᴴ * K = 1) (σ : Matrix (C × (A × E)) (C × (A × E)) ℂ) (c : C) (e : E) :
    ∑ b, (MatrixMap.conj ((1 : Matrix C C ℂ) ⊗ₖ (K ⊗ₖ (1 : Matrix E E ℂ))) σ) (c, (b, e))
        (c, (b, e)) =
      ∑ a, σ (c, (a, e)) (c, (a, e)) := by
  have hentry : ∀ b, (MatrixMap.conj ((1 : Matrix C C ℂ) ⊗ₖ (K ⊗ₖ (1 : Matrix E E ℂ))) σ)
      (c, (b, e)) (c, (b, e)) = ∑ a, ∑ a', K b a * σ (c, (a, e)) (c, (a', e)) * star (K b a') := by
    intro b
    rw [MatrixMap.conj_apply, Matrix.mul_apply]
    simp [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [hentry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  have hortho : ∀ a', ∑ b, K b a * σ (c, (a, e)) (c, (a', e)) * star (K b a') =
      if a' = a then σ (c, (a, e)) (c, (a', e)) else 0 := by
    intro a'
    have h1 : (Kᴴ * K) a' a = if a' = a then 1 else 0 := by rw [hK, Matrix.one_apply]
    rw [Matrix.mul_apply] at h1
    simp only [conjTranspose_apply] at h1
    calc ∑ b, K b a * σ (c, (a, e)) (c, (a', e)) * star (K b a')
        = σ (c, (a, e)) (c, (a', e)) * ∑ b, star (K b a') * K b a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
      _ = _ := by
          rw [h1]
          split_ifs <;> simp
  simp only [hortho, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A set of inputs of the table runtime looking at the port input and the fixed register
alone. -/
def liftTable {In : Type} (T : Set (In × FixedRegister Rate Capacity Memory)) :
    Set (In × HardwiredRegister Rate Capacity Memory) :=
  {p | (p.1, p.2.2) ∈ T}

/-- The same set on the purified register. -/
def liftPurified {In : Type} (T : Set (In × FixedRegister Rate Capacity Memory)) :
    Set (In × PurifiedRegister Rate Capacity Memory) :=
  {p | (p.1, p.2.2) ∈ T}

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- Regrouping the middle factor of a triple product to the outside. -/
def regroupMiddle (In X Fixed : Type) : In × (X × Fixed) ≃ (In × Fixed) × X where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun q := (q.1.1, (q.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_regroupMiddle {In X Fixed : Type} [Fintype In] [Fintype X] [Fintype Fixed]
    (G : In × (X × Fixed) → ℝ≥0∞) :
    ∑ p, G p = ∑ a : In × Fixed, ∑ x, G (a.1, (x, a.2)) := by
  rw [← (regroupMiddle In X Fixed).symm.sum_comp G, Fintype.sum_prod_type]
  rfl

/-- **Through tabulating, a set looking at the port input and the fixed register alone has the
same diagonal mass** on positive semidefinite inputs. -/
theorem diagonalMass_lift_conj_tabulateBeside {In : Type} [Fintype In] [DecidableEq In]
    (T : Set (In × FixedRegister Rate Capacity Memory))
    (σ : Matrix (In × PurifiedRegister Rate Capacity Memory)
      (In × PurifiedRegister Rate Capacity Memory) ℂ) (hσ : σ.PosSemidef) :
    diagonalMass (liftTable T)
        ((MatrixMap.conj (tabulateBeside Rate Capacity Memory)).amplifyLeft In σ) =
      diagonalMass (liftPurified T) σ := by
  rw [MatrixMap.amplifyLeft_conj, tabulateBeside]
  have hpsd : Matrix.PosSemidef (MatrixMap.conj ((1 : Matrix In In ℂ) ⊗ₖ
      (tabulateKeys Rate Capacity ⊗ₖ (1 : Matrix (FixedRegister Rate Capacity Memory) _ ℂ))) σ) :=
    hσ.mul_mul_conjTranspose_same _
  simp only [diagonalMass]
  rw [sum_regroupMiddle (X := SpongeDatabaseRegister Rate Capacity),
    sum_regroupMiddle (X := KeyTriple Rate Capacity)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  obtain ⟨i, b⟩ := a
  simp only [liftTable, liftPurified, Set.indicator, Set.mem_ofPred_eq]
  by_cases hT : (i, b) ∈ T
  · simp only [hT, ite_true]
    rw [← ENNReal.ofReal_sum_of_nonneg fun D _ ↦
        (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := (i, (D, b))))).1,
      ← ENNReal.ofReal_sum_of_nonneg fun t _ ↦
        (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := (i, (t, b))))).1]
    congr 1
    rw [← Complex.re_sum, ← Complex.re_sum,
      sum_conj_one_kronecker_kronecker_one_apply _ conjTranspose_tabulateKeys_mul_self]
  · simp [hT]

/-- The hidden sets of `hiddenSet` look at the port input and the fixed register alone. -/
def hiddenFixed (hidden : HiddenCells Rate Capacity) :
    ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      Set ((hardwiredSpec Rate Capacity Memory).In port × FixedRegister Rate Capacity Memory)
  | .inl (.inl .capacityKeyIn) =>
    {p : (Rate × Capacity) × FixedRegister Rate Capacity Memory |
      p.1.1 ∈ hidden.capacityKeyIn ∧ p.2.1.1 p.1.1 = none}
  | .inl (.inl .capacityKeyOut) =>
    {p : (Rate × Capacity) × FixedRegister Rate Capacity Memory |
      p.1.1 ∈ hidden.capacityKeyOut ∧ p.2.1.2.1 p.1.1 = none}
  | .inl (.inl .rateKey) =>
    {p : (Capacity × Rate) × FixedRegister Rate Capacity Memory |
      p.1.1 ∈ hidden.rateKey ∧ p.2.1.2.2 p.1.1 = none}
  | .inl (.inr (.readCapacityKeyIn block _)) =>
    {p : Unit × FixedRegister Rate Capacity Memory |
      block ∈ hidden.capacityKeyIn ∧ p.2.1.1 block = none}
  | .inl (.inr (.readCapacityKeyOut rateMid _)) =>
    {p : Unit × FixedRegister Rate Capacity Memory |
      rateMid ∈ hidden.capacityKeyOut ∧ p.2.1.2.1 rateMid = none}
  | .inl (.inr (.readRateKey capacity _)) =>
    {p : Unit × FixedRegister Rate Capacity Memory |
      capacity ∈ hidden.rateKey ∧ p.2.1.2.2 capacity = none}
  | .inr _ => ∅

theorem hiddenSet_eq_liftTable (hidden : HiddenCells Rate Capacity)
    (port : (hardwiredSpec Rate Capacity Memory).Port) :
    hiddenSet hidden port = liftTable (hiddenFixed hidden port) := by
  rcases port with ((_ | _ | _) | (⟨block, update⟩ | ⟨rateMid, update⟩ | ⟨capacity, update⟩)) |
    program <;> rfl

/-- **The hidden sets on the purified register.** -/
def hiddenPurified (hidden : HiddenCells Rate Capacity)
    (port : (hardwiredSpec Rate Capacity Memory).Port) :
    Set ((hardwiredSpec Rate Capacity Memory).In port × PurifiedRegister Rate Capacity Memory) :=
  liftPurified (hiddenFixed hidden port)

/-- **The hidden masses through tabulating are the masses of the purified hidden sets.** -/
theorem hiddenMass_conj_tabulateBeside (hidden : HiddenCells Rate Capacity)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
        PurifiedRegister Rate Capacity Memory)
      ((hardwiredSpec Rate Capacity Memory).In port × PurifiedRegister Rate Capacity Memory) ℂ)
    (hσ : σ.PosSemidef) :
    hiddenMass hidden port ((MatrixMap.conj (tabulateBeside Rate Capacity Memory)).amplifyLeft
        ((hardwiredSpec Rate Capacity Memory).In port) σ) =
      diagonalMass (hiddenPurified hidden port) σ := by
  rw [hiddenMass_eq_diagonalMass]
  show diagonalMass (hiddenSet hidden port) _ = _
  rw [hiddenSet_eq_liftTable, hiddenPurified]
  exact diagonalMass_lift_conj_tabulateBeside _ σ hσ

end lift

/-! ## Sets blind to the key of a cell -/

section blind

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- **A family of sets of inputs blind to the key at `block₀`**: swapping two values of that key
does not change membership. -/
def KeyBlindAt (block₀ : Rate)
    (S : ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i ×
      PurifiedRegister Rate Capacity Memory)) : Prop :=
  ∀ (v ω : Capacity) i (p : (hardwiredSpec Rate Capacity Memory).In i ×
      PurifiedRegister Rate Capacity Memory),
    (p.1, keySwapEquiv Rate Capacity Memory block₀ v ω p.2) ∈ S i ↔ p ∈ S i

/-- Lifted sets are blind to every key. -/
theorem keyBlindAt_liftPurified (block₀ : Rate)
    (T : ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i ×
      FixedRegister Rate Capacity Memory)) :
    KeyBlindAt block₀ fun i ↦ liftPurified (T i) :=
  fun _ _ _ _ ↦ Iff.rfl

theorem keyBlindAt_hiddenPurified (block₀ : Rate) (hidden : HiddenCells Rate Capacity) :
    KeyBlindAt block₀ (hiddenPurified (Memory := Memory) hidden) :=
  keyBlindAt_liftPurified block₀ _

/-- **The sector set** of a family of sets indexed by the values of the key at `block₀`: a basis
state is measured with the set of the key it carries. -/
def sectorSet (block₀ : Rate)
    (S : Capacity → ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i ×
      PurifiedRegister Rate Capacity Memory)) :
    ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i × PurifiedRegister Rate Capacity Memory) :=
  fun i ↦ {p | p ∈ S (p.2.1.1 block₀) i}

/-- The sector set at `block₀` of sets blind to another key is blind to it. -/
theorem keyBlindAt_sectorSet {block₀ block₁ : Rate} (hne : block₀ ≠ block₁)
    (S : Capacity → ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i ×
      PurifiedRegister Rate Capacity Memory)) (hS : ∀ v, KeyBlindAt block₁ (S v)) :
    KeyBlindAt block₁ (sectorSet block₀ S) := by
  intro v ω i p
  simp only [sectorSet, Set.mem_ofPred_eq, keySwapEquiv_apply, swapCoordinate_apply_of_ne _ _ _ _
    hne]
  exact hS _ v ω i p

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

theorem diagonalMass_conj_one_kronecker_keyProj {In : Type} [Fintype In] [DecidableEq In]
    (S : Set (In × PurifiedRegister Rate Capacity Memory)) (block₀ : Rate) (v : Capacity)
    (σ : Matrix (In × PurifiedRegister Rate Capacity Memory)
      (In × PurifiedRegister Rate Capacity Memory) ℂ) :
    diagonalMass S ((MatrixMap.conj (keyProj Rate Capacity Memory block₀ v)).amplifyLeft In σ) =
      diagonalMass (S ∩ {p | p.2.1.1 block₀ = v}) σ := by
  rw [MatrixMap.amplifyLeft_conj, keyProj]
  have h : (1 : Matrix In In ℂ) ⊗ₖ
      (diagonal fun p : PurifiedRegister Rate Capacity Memory ↦
        if p.1.1 block₀ = v then (1 : ℂ) else 0) =
      diagonal fun p : In × PurifiedRegister Rate Capacity Memory ↦
        if p.2.1.1 block₀ = v then (1 : ℂ) else 0 := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    congr 1
    funext p
    simp
  rw [h]
  exact diagonalMass_conj_diagonal_ite S (fun p ↦ p.2.1.1 block₀ = v) σ

theorem diagonalMass_conj_one_kronecker_keySwap {In : Type} [Fintype In] [DecidableEq In]
    (S : Set (In × PurifiedRegister Rate Capacity Memory)) (block₀ : Rate) (v ω : Capacity)
    (σ : Matrix (In × PurifiedRegister Rate Capacity Memory)
      (In × PurifiedRegister Rate Capacity Memory) ℂ) :
    diagonalMass S
        ((MatrixMap.conj (keySwap Rate Capacity Memory block₀ v ω)).amplifyLeft In σ) =
      diagonalMass ((Prod.map id (keySwapEquiv Rate Capacity Memory block₀ v ω)) ⁻¹' S) σ := by
  rw [MatrixMap.amplifyLeft_conj, keySwap, one_kronecker_basisMatrix]
  exact diagonalMass_conj_basisMatrix_equiv S
    ((Equiv.refl In).prodCongr (keySwapEquiv Rate Capacity Memory block₀ v ω)) σ

/-- **The diagonal mass of a family of sets blind to the key at `block₀` is a weight blind to
it.** -/
theorem blindTo_diagonalMass (block₀ : Rate)
    (S : ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i ×
      PurifiedRegister Rate Capacity Memory))
    (hS : KeyBlindAt block₀ S) : BlindTo block₀ fun i ↦ diagonalMass (S i) where
  proj i σ _ := by
    simp only [diagonalMass_conj_one_kronecker_keyProj]
    exact diagonalMass_eq_sum_label (fun p ↦ p.2.1.1 block₀) (S i) σ
  swap v ω i σ := by
    rw [diagonalMass_conj_one_kronecker_keySwap]
    congr 1
    ext p
    exact hS v ω i p

/-- The sector set cuts down to a sector as the family's member does. -/
theorem diagonalMass_sectorSet (block₀ : Rate)
    (S : Capacity → ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i ×
      PurifiedRegister Rate Capacity Memory)) (i : (hardwiredSpec Rate Capacity Memory).Port)
    (σ : Matrix ((hardwiredSpec Rate Capacity Memory).In i × PurifiedRegister Rate Capacity Memory)
      ((hardwiredSpec Rate Capacity Memory).In i × PurifiedRegister Rate Capacity Memory) ℂ) :
    diagonalMass (sectorSet block₀ S i) σ =
      ∑ v, diagonalMass (S v i)
        ((MatrixMap.conj (keyProj Rate Capacity Memory block₀ v)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).In i) σ) := by
  simp only [diagonalMass_conj_one_kronecker_keyProj]
  rw [diagonalMass_eq_sum_label (fun p ↦ p.2.1.1 block₀) (sectorSet block₀ S i) σ]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  ext p
  simp only [sectorSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hv⟩
    exact ⟨hv ▸ hp, hv⟩
  · rintro ⟨hp, hv⟩
    exact ⟨hv ▸ hp, hv⟩

end blind

/-! ## One cell, sector weights -/

section oneCell

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]
  {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- **A cell hardwired to a value summed uniformly is a random cell, for sector weights**: with
the diagonal mass of a family of sets blind to the key at `block₀` as the weight at the table set
to each value, the sum is `|Capacity|` times the weight of the sector set at the free table. -/
theorem sum_queryWeight_purifiedHardwired_setCell_sector (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {block₀ : Rate} (hnone : table.1 block₀ = none)
    (S : Capacity → ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i ×
      PurifiedRegister Rate Capacity Memory)) (hS : ∀ v, KeyBlindAt block₀ (S v))
    (I : L.Interp) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A) (j : ℕ) :
    ∑ v, (purifiedHardwiredRuntime Rate Capacity
        (table.setCell (.capacityKeyIn block₀) (some v)) memory₀).queryWeight I
        (fun i ↦ diagonalMass (S v i)) x
        (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity
          (table.setCell (.capacityKeyIn block₀) (some v)) memory₀).init.matrix) j =
      (Fintype.card Capacity : ℝ≥0∞) *
        (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight I
          (fun i ↦ diagonalMass (sectorSet block₀ S i)) x
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix) j := by
  rw [Finset.sum_congr rfl fun v _ ↦ queryWeight_purifiedHardwired_eq_restricted _ _ memory₀
    (setCell_capacityKeyIn_ne_none table block₀ v) v (blindTo_diagonalMass block₀ (S v) (hS v))
    (fun i c σ ↦ diagonalMass_nnreal_smul _ c σ) I x hx ρ j]
  have h := queryWeight_eq_sum_of_rows_of_callsOnly I
    (purifiedHardwiredRuntime Rate Capacity table memory₀)
    (fun v ↦ purifiedRestrictedRuntime Rate Capacity Memory
      (table.setCell (.capacityKeyIn block₀) (some v)) memory₀ block₀ v)
    (fun v ↦ keyProj Rate Capacity Memory block₀ v) (fun _ ↦ (Fintype.card Capacity : ℝ≥0)⁻¹)
    (KeyFree Rate Capacity Memory block₀)
    (fun v port hport r ↦ purifiedRestricted_step_keyProj table _ memory₀ block₀ v
      (fun W triple hv ↦ overwriteKeys_hardwiredView_setCell table hnone v W hv) port hport r)
    (fun v ↦ conj_keyProj_init table memory₀ block₀ v)
    (fun i ↦ diagonalMass (sectorSet block₀ S i)) (fun v i ↦ diagonalMass (S v i))
    (fun i σ _ ↦ diagonalMass_sectorSet block₀ S i σ)
    (fun _ i c σ ↦ diagonalMass_nnreal_smul _ c σ) x hx ρ j
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [coe_inv_card_capacity, ← mul_assoc,
    ENNReal.mul_inv_cancel natCast_card_capacity_ne_zero (ENNReal.natCast_ne_top _), one_mul]

end oneCell

/-! ## Many cells -/

section manyCells

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The table with the `capacityKeyIn` cells of `B` set to the values of `f`. -/
def setCells (table : HardwiredCells Rate Capacity) (B : Finset Rate) (f : Rate → Capacity) :
    HardwiredCells Rate Capacity :=
  (fun b ↦ if b ∈ B then some (f b) else table.1 b, table.2.1, table.2.2)

theorem setCells_empty (table : HardwiredCells Rate Capacity) (f : Rate → Capacity) :
    setCells table ∅ f = table := by
  simp [setCells]

theorem setCells_insert (table : HardwiredCells Rate Capacity) {B : Finset Rate} {b : Rate}
    (hb : b ∉ B) (f : Rate → Capacity) :
    setCells table (insert b B) f =
      (setCells table B f).setCell (.capacityKeyIn b) (some (f b)) := by
  simp only [setCells, SpongeDatabaseRegister.setCell]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  show (if j ∈ insert b B then some (f j) else table.1 j) =
    Function.update (fun b ↦ if b ∈ B then some (f b) else table.1 b) b (some (f b)) j
  by_cases hj : j = b
  · subst hj
    simp
  · rw [Function.update_of_ne hj]
    simp [hj]

theorem setCells_update_of_notMem (table : HardwiredCells Rate Capacity) {B : Finset Rate}
    {b : Rate} (hb : b ∉ B) (f : Rate → Capacity) (v : Capacity) :
    setCells table B (Function.update f b v) = setCells table B f := by
  simp only [setCells]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  show (if j ∈ B then some (Function.update f b v j) else table.1 j) =
    if j ∈ B then some (f j) else table.1 j
  by_cases hj : j = b
  · subst hj
    simp [hb]
  · rw [Function.update_of_ne hj]

theorem setCells_fst_of_notMem (table : HardwiredCells Rate Capacity) {B : Finset Rate} {b : Rate}
    (hb : b ∉ B) (f : Rate → Capacity) : (setCells table B f).1 b = table.1 b := by
  simp [setCells, hb]

/-- The keys of a basis state at the cells of `B`, merged over `f` off `B`. -/
def mergeKeys (B : Finset Rate) (key f : Rate → Capacity) : Rate → Capacity :=
  fun j ↦ if j ∈ B then key j else f j

theorem mergeKeys_empty (key f : Rate → Capacity) : mergeKeys ∅ key f = f := by
  funext j
  simp [mergeKeys]

theorem update_mergeKeys (B : Finset Rate) (b : Rate) (key f : Rate → Capacity) :
    Function.update (mergeKeys B key f) b (key b) = mergeKeys (insert b B) key f := by
  funext j
  by_cases hj : j = b
  · subst hj
    simp [mergeKeys]
  · rw [Function.update_of_ne hj]
    simp [mergeKeys, hj]

/-- Summing over the functions, `|Capacity|` times: the sum of the updates at one coordinate. -/
theorem card_nsmul_sum_eq_sum_sum_update {M : Type*} [AddCommMonoid M] (b : Rate)
    (Φ : (Rate → Capacity) → M) :
    Fintype.card Capacity • ∑ f : Rate → Capacity, Φ f =
      ∑ f : Rate → Capacity, ∑ v, Φ (Function.update f b v) := by
  have hsplit : ∀ (g : (Rate → Capacity) → M), ∑ f, g f =
      ∑ a, ∑ r : {j // j ≠ b} → Capacity, g ((Equiv.funSplitAt b Capacity).symm (a, r)) := by
    intro g
    rw [← (Equiv.funSplitAt b Capacity).symm.sum_comp g, Fintype.sum_prod_type]
  have hupdate : ∀ (a v : Capacity) (r : {j // j ≠ b} → Capacity),
      Function.update ((Equiv.funSplitAt b Capacity).symm (a, r)) b v =
        (Equiv.funSplitAt b Capacity).symm (v, r) := by
    intro a v r
    funext j
    by_cases hj : j = b
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      simp [Equiv.funSplitAt_symm_apply, hj]
  rw [hsplit, hsplit (fun f ↦ ∑ v, Φ (Function.update f b v))]
  simp only [hupdate]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ]

/-- **The generic induction over the cells of a finset**: a quantity of a table and a family of
sets which, at one free cell, sums over the values of the cell to `|Capacity|` times the quantity
at the sector set, sums over the functions to the same quantity at the free table and the sector
sets of all the cells. -/
theorem sum_setCells_eq_of_oneCell {M : Type*} [AddCommMonoid M]
    (Ψ : HardwiredCells Rate Capacity →
      (∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i × PurifiedRegister Rate Capacity Memory))
        → M)
    (hcancel : ∀ x y : M, Fintype.card Capacity • x = Fintype.card Capacity • y → x = y)
    (B : Finset Rate) :
    (∀ (T : HardwiredCells Rate Capacity) (b : Rate), b ∈ B → T.1 b = none →
      ∀ S : Capacity → ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i ×
        PurifiedRegister Rate Capacity Memory), (∀ v, KeyBlindAt b (S v)) →
        ∑ v, Ψ (T.setCell (.capacityKeyIn b) (some v)) (S v) =
          Fintype.card Capacity • Ψ T (sectorSet b S)) →
    ∀ (table : HardwiredCells Rate Capacity), (∀ b ∈ B, table.1 b = none) →
      ∀ (S : (Rate → Capacity) → ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i ×
        PurifiedRegister Rate Capacity Memory)), (∀ f, ∀ b ∈ B, KeyBlindAt b (S f)) →
        ∑ f : Rate → Capacity, Ψ (setCells table B f) (S f) =
          ∑ f : Rate → Capacity, Ψ table
            (fun i ↦ {p | p ∈ S (mergeKeys B p.2.1.1 f) i}) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro _ table _ S _
    simp only [setCells_empty, mergeKeys_empty, Set.ofPred_mem_eq]
  | insert b B hb ih =>
    intro hone table hB S hS
    refine hcancel _ _ ?_
    rw [card_nsmul_sum_eq_sum_sum_update b]
    have hterm : ∀ f : Rate → Capacity,
        ∑ v, Ψ (setCells table (insert b B) (Function.update f b v)) (S (Function.update f b v)) =
          Fintype.card Capacity • Ψ (setCells table B f)
            (sectorSet b fun v ↦ S (Function.update f b v)) := by
      intro f
      have h := hone (setCells table B f) b (Finset.mem_insert_self b B)
        (by rw [setCells_fst_of_notMem table hb]; exact hB b (Finset.mem_insert_self b B))
        (fun v ↦ S (Function.update f b v))
        (fun v ↦ hS _ b (Finset.mem_insert_self b B))
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans h
      rw [setCells_insert table hb, setCells_update_of_notMem table hb, Function.update_self]
    simp only [hterm]
    rw [← Finset.smul_sum, ih (fun T b' hb' ↦ hone T b' (Finset.mem_insert_of_mem hb')) table
      (fun b' hb' ↦ hB b' (Finset.mem_insert_of_mem hb'))
      (fun f ↦ sectorSet b fun v ↦ S (Function.update f b v))
      (fun f b' hb' ↦ keyBlindAt_sectorSet (ne_of_mem_of_not_mem hb' hb).symm _
        fun v ↦ hS _ b' (Finset.mem_insert_of_mem hb'))]
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    congr 1
    funext i
    ext p
    simp only [sectorSet, Set.mem_ofPred_eq, update_mergeKeys]

end manyCells

/-! ## The laws and the weights over a finset of cells -/

section instances

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]
  {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

theorem ennreal_nsmul_card_cancel (x y : ℝ≥0∞)
    (h : Fintype.card Capacity • x = Fintype.card Capacity • y) : x = y := by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  have h' := congrArg (fun z ↦ (Fintype.card Capacity : ℝ≥0∞)⁻¹ * z) h
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel natCast_card_capacity_ne_zero
    (ENNReal.natCast_ne_top _), one_mul] using h'

theorem measure_nsmul_card_cancel {γ : Type*} [MeasurableSpace γ] (x y : Measure γ)
    (h : Fintype.card Capacity • x = Fintype.card Capacity • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, ← Nat.cast_smul_eq_nsmul ℝ≥0∞] at h
  have h' := congrArg (fun z ↦ (Fintype.card Capacity : ℝ≥0∞)⁻¹ • z) h
  simpa only [smul_smul, ENNReal.inv_mul_cancel natCast_card_capacity_ne_zero
    (ENNReal.natCast_ne_top _), one_smul] using h'

/-- **The cells of a finset hardwired to values summed uniformly are random cells, in law.** -/
theorem sum_evalDistMap_purifiedHardwired_setCells {γ : Type*} [MeasurableSpace γ]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) (B : Finset Rate)
    (hB : ∀ b ∈ B, table.1 b = none) (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : ∀ b ∈ B, CallsOnly (KeyFree Rate Capacity Memory b) x) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    ∑ g : Rate → Capacity,
        (purifiedHardwiredRuntime Rate Capacity (setCells table B g) memory₀).evalDistMap I x ρ f =
      ∑ _g : Rate → Capacity,
        (purifiedHardwiredRuntime Rate Capacity table memory₀).evalDistMap I x ρ f :=
  sum_setCells_eq_of_oneCell (Memory := Memory)
    (fun T _ ↦ (purifiedHardwiredRuntime Rate Capacity T memory₀).evalDistMap I x ρ f)
    measure_nsmul_card_cancel B
    (fun T b hb hnone _ _ ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
      exact sum_evalDistMap_purifiedHardwired_setCell T memory₀ hnone I x (hx b hb) ρ f)
    table hB (fun _ _ ↦ ∅) (fun _ _ _ _ _ _ _ ↦ Iff.rfl)

/-- **The cells of a finset hardwired to values summed uniformly are random cells, in the query
weights of sector-dependent sets.** -/
theorem sum_queryWeight_purifiedHardwired_setCells (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (B : Finset Rate) (hB : ∀ b ∈ B, table.1 b = none)
    (S : (Rate → Capacity) → ∀ i, Set ((hardwiredSpec Rate Capacity Memory).In i ×
      PurifiedRegister Rate Capacity Memory)) (hS : ∀ g, ∀ b ∈ B, KeyBlindAt b (S g))
    (I : L.Interp) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : ∀ b ∈ B, CallsOnly (KeyFree Rate Capacity Memory b) x) (ρ : SubState A) (j : ℕ) :
    ∑ g : Rate → Capacity,
        (purifiedHardwiredRuntime Rate Capacity (setCells table B g) memory₀).queryWeight I
          (fun i ↦ diagonalMass (S g i)) x (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity
            (setCells table B g) memory₀).init.matrix) j =
      ∑ g : Rate → Capacity,
        (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight I
          (fun i ↦ diagonalMass {p | p ∈ S (mergeKeys B p.2.1.1 g) i}) x
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix) j :=
  sum_setCells_eq_of_oneCell (Memory := Memory)
    (fun T S' ↦ (purifiedHardwiredRuntime Rate Capacity T memory₀).queryWeight I
      (fun i ↦ diagonalMass (S' i)) x
      (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity T memory₀).init.matrix) j)
    ennreal_nsmul_card_cancel B
    (fun T b hb hnone S' hS' ↦ by
      rw [nsmul_eq_mul]
      exact sum_queryWeight_purifiedHardwired_setCell_sector T memory₀ hnone S' hS' I x (hx b hb)
        ρ j)
    table hB S hS

end instances

end leanSphincs.Quantum
