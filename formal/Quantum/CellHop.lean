module

public import Quantum.PrefixHop
public import Quantum.HybridTables
public import Quantum.SectorAveraging

@[expose] public section

/-!
# A hop at a point of a program, between two tables of the purified runtime

Step 3b of the custom argument for the digest hop (h1) (`quantum-security/OPEN-DECISIONS.md` §2).
A program is split into a prefix and two continuations. The prefix is run against the purified
hardwired runtime at a second table `table'`, and at each of its leaves the two continuations,
run against the purified hardwired runtime at `table`, give the same weight to an event. Then the
square roots of the laws of the event against the runtime at `table` differ by at most twice the
sum over the prefix's calls of `√(4 μⱼ)`. Here `μⱼ` is the mass of the purified hidden set of the
`j`-th call of the prefix run against the runtime at `table`, and the hidden cells contain the
cells at which the tables differ.

* The Kraus differences of the purified runtimes at two tables are carried through tabulating to
  the Kraus differences of the table runtimes, with the same weights
  (`krausWeight_purifiedHardwired_sub`).
* The table runtimes' Kraus weights are bounded by the hidden masses
  (`tableKrausWeight_le_hiddenMass`). Through tabulating, those are the masses of the purified
  hidden sets (`hiddenMass_conj_tabulateBeside`). This gives
  `queryWeight_krausWeight_purifiedHardwired_le`.
* The hop is then `rpow_inv_two_evalDistMap_bind_le` (`Quantum/PrefixHop.lean`)
  (`rpow_inv_two_evalDistMap_bind_purifiedHardwired_le`).

Status: no security theorem is proved here.
-/

open Matrix MeasureTheory
open scoped Kronecker ENNReal NNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- The trace of a conjugate is unchanged by an isometry applied after. -/
theorem trace_conj_isometry_mul {A B C : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Fintype C] (V : Matrix C B ℂ) (hV : Vᴴ * V = 1) (K : Matrix B A ℂ) (σ : Matrix A A ℂ) :
    (MatrixMap.conj (V * K) σ).trace = (MatrixMap.conj K σ).trace := by
  rw [MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_mul,
    show V * K * σ * (Kᴴ * Vᴴ) = V * (K * σ * Kᴴ * Vᴴ) by simp only [Matrix.mul_assoc],
    trace_mul_comm, show K * σ * Kᴴ * Vᴴ * V = K * σ * Kᴴ * (Vᴴ * V) by
      simp only [Matrix.mul_assoc], hV, Matrix.mul_one]

/-- **The Kraus weights of the differences of two purified runtimes are the Kraus weights of the
differences of the table runtimes, through tabulating.** -/
theorem krausWeight_purifiedHardwired_sub (table table' : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (PurifiedRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ) :
    QuantumRuntime.krausWeight (fun i r ↦ purifiedHardwiredKraus Rate Capacity table memory₀ i r -
        purifiedHardwiredKraus Rate Capacity table' memory₀ i r) port σ =
      QuantumRuntime.krausWeight (tableKrausDifference Rate Capacity table' table memory₀) port
        ((MatrixMap.conj (tabulateBeside Rate Capacity Memory)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).In port) σ) := by
  rw [QuantumRuntime.krausWeight, QuantumRuntime.krausWeight]
  refine tsum_congr fun r ↦ congrArg (fun z : ℂ ↦ ENNReal.ofReal z.re) ?_
  have hV : ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out port)
      ((hardwiredSpec Rate Capacity Memory).Out port) ℂ) ⊗ₖ
      tabulateBeside Rate Capacity Memory)ᴴ *
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out port)
        ((hardwiredSpec Rate Capacity Memory).Out port) ℂ) ⊗ₖ
        tabulateBeside Rate Capacity Memory) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      conjTranspose_tabulateBeside_mul_self, one_kronecker_one]
  rw [← trace_conj_isometry_mul _ hV, Matrix.mul_sub, ← tableKraus_mul_tabulateBeside,
    ← tableKraus_mul_tabulateBeside, ← Matrix.sub_mul, MatrixMap.amplifyLeft_conj,
    MatrixMap.conj_apply, MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_mul,
    tableKrausDifference]
  simp only [Matrix.mul_assoc]

/-- **The hybrid distance between two purified runtimes is at most `4` times the mass of the
purified hidden sets**, for hidden cells containing the cells at which the tables differ. -/
theorem queryWeight_krausWeight_purifiedHardwired_le {L : LocalSig.{u, v}} (I : L.Interp)
    {X : QReg → Type w} {A : QReg} (table table' : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {hidden : HiddenCells Rate Capacity}
    (htable : table'.DifferWithin table hidden)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    {ρ : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Memory))
      (A × QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ} (hρ : ρ.PosSemidef) (j : ℕ) :
    (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight I
        (QuantumRuntime.krausWeight fun i r ↦
          purifiedHardwiredKraus Rate Capacity table memory₀ i r -
            purifiedHardwiredKraus Rate Capacity table' memory₀ i r) x ρ j ≤
      4 * (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight I
        (fun port ↦ diagonalMass (hiddenPurified hidden port)) x ρ j := by
  rw [← QuantumRuntime.queryWeight_const_mul]
  refine (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight_mono I
    (fun port σ hσ ↦ ?_) x hρ j
  rw [krausWeight_purifiedHardwired_sub, ← hiddenMass_conj_tabulateBeside _ _ σ hσ]
  refine tableKrausWeight_le_hiddenMass table' table memory₀ htable port ?_
  rw [MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply]
  exact hσ.mul_mul_conjTranspose_same _

/-- **A hop at a point of a program, between two tables of the purified runtime.** The prefix
`x` is run against the purified runtime at `table'`. If at each of its leaves the continuations
`k₁` and `k₂`, run against the purified runtime at `table`, give the same weight to an event,
then the square roots of the laws of the event against the runtime at `table` differ by at most
twice `∑ⱼ √(4 μⱼ)`. Here `μⱼ` is the mass of the purified hidden sets at the `j`-th call of the
prefix run against the runtime at `table`. -/
theorem rpow_inv_two_evalDistMap_bind_purifiedHardwired_le {L : LocalSig.{u, v}} (I : L.Interp)
    {X Y : QReg → Type w} {A : QReg} {γ : Type*} [MeasurableSpace γ]
    (table table' : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {hidden : HiddenCells Rate Capacity} (htable : table'.DifferWithin table hidden)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    (k₁ k₂ : ∀ u, X u → QuantumComp L (hardwiredSpec Rate Capacity Memory) Y u) (ρ : SubState A)
    (f : (Σ u, Y u) → γ) {s : Set γ} (hs : MeasurableSet s)
    (hfix : ∀ p : Σ u, X u,
      leafWeight ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I (k₁ p.1 p.2))
          (f ⁻¹' s) (((purifiedHardwiredRuntime Rate Capacity table' memory₀).run I x).branch p
            (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table' memory₀).init.matrix)) =
        leafWeight ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I (k₂ p.1 p.2))
          (f ⁻¹' s) (((purifiedHardwiredRuntime Rate Capacity table' memory₀).run I x).branch p
            (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table' memory₀).init.matrix))) :
    (purifiedHardwiredRuntime Rate Capacity table memory₀).evalDistMap I (x.bind k₁) ρ f s ^
        (2⁻¹ : ℝ) ≤
      (purifiedHardwiredRuntime Rate Capacity table memory₀).evalDistMap I (x.bind k₂) ρ f s ^
          (2⁻¹ : ℝ) +
        2 * ∑' j, (4 * (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight I
          (fun port ↦ diagonalMass (hiddenPurified hidden port)) x
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix) j) ^
            (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_evalDistMap_bind_le I
    (purifiedHardwiredRuntime Rate Capacity table memory₀).init
    (purifiedHardwiredRuntime_branch table memory₀)
    (purifiedHardwiredRuntime_branch table' memory₀) x k₁ k₂ ρ f hs hfix).trans
    (add_le_add le_rfl (mul_le_mul_right (tsum_le_tsum fun j ↦
      ENNReal.rpow_le_rpow ?_ (by norm_num)) 2))
  exact queryWeight_krausWeight_purifiedHardwired_le I table table' memory₀ htable x
    ((ρ.prod (purifiedHardwiredRuntime Rate Capacity table memory₀).init).posSemidef) j

/-- **A hop at a point of a program, between two tables of the purified runtime, against an
average of continuations.** As `rpow_inv_two_evalDistMap_bind_purifiedHardwired_le`, with the
second continuation a weighted average of continuations `k₂ v` (`Quantum/PrefixHop.lean`,
`rpow_inv_two_evalDistMap_bind_le_sum`). -/
theorem rpow_inv_two_evalDistMap_bind_purifiedHardwired_le_sum {L : LocalSig.{u, v}}
    (I : L.Interp) {X Y : QReg → Type w} {A : QReg} {γ : Type*} [MeasurableSpace γ] {κ : Type*}
    (table table' : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {hidden : HiddenCells Rate Capacity} (htable : table'.DifferWithin table hidden)
    (t : Finset κ) (c : κ → NNReal) (hc : ∑ v ∈ t, c v ≤ 1)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    (k₁ : ∀ u, X u → QuantumComp L (hardwiredSpec Rate Capacity Memory) Y u)
    (k₂ : κ → ∀ u, X u → QuantumComp L (hardwiredSpec Rate Capacity Memory) Y u)
    (ρ : SubState A) (f : (Σ u, Y u) → γ) {s : Set γ} (hs : MeasurableSet s)
    (hfix : ∀ p : Σ u, X u,
      leafWeight ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I (k₁ p.1 p.2))
          (f ⁻¹' s) (((purifiedHardwiredRuntime Rate Capacity table' memory₀).run I x).branch p
            (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table' memory₀).init.matrix)) =
        ∑ v ∈ t, (c v : ℝ≥0∞) *
          leafWeight ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I (k₂ v p.1 p.2))
            (f ⁻¹' s) (((purifiedHardwiredRuntime Rate Capacity table' memory₀).run I x).branch p
              (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table' memory₀).init.matrix))) :
    (purifiedHardwiredRuntime Rate Capacity table memory₀).evalDistMap I (x.bind k₁) ρ f s ^
        (2⁻¹ : ℝ) ≤
      (∑ v ∈ t, (c v : ℝ≥0∞) * (purifiedHardwiredRuntime Rate Capacity table memory₀).evalDistMap
          I (x.bind (k₂ v)) ρ f s) ^ (2⁻¹ : ℝ) +
        2 * ∑' j, (4 * (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight I
          (fun port ↦ diagonalMass (hiddenPurified hidden port)) x
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix) j) ^
            (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_evalDistMap_bind_le_sum I
    (purifiedHardwiredRuntime Rate Capacity table memory₀).init
    (purifiedHardwiredRuntime_branch table memory₀)
    (purifiedHardwiredRuntime_branch table' memory₀) t c hc x k₁ k₂ ρ f hs hfix).trans
    (add_le_add le_rfl (mul_le_mul_right (tsum_le_tsum fun j ↦
      ENNReal.rpow_le_rpow ?_ (by norm_num)) 2))
  exact queryWeight_krausWeight_purifiedHardwired_le I table table' memory₀ htable x
    ((ρ.prod (purifiedHardwiredRuntime Rate Capacity table memory₀).init).posSemidef) j

end leanSphincs.Quantum
