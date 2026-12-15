module

public import Quantum.CellHop
public import Quantum.ReadProgram

@[expose] public section

/-!
# The hop from a read of a cell to the program of a fresh value

The custom argument for the digest hop (h1) (`quantum-security/OPEN-DECISIONS.md` §2), steps 2–4
assembled for one `capacityKeyIn` cell, in the purified hardwired runtime with a trivial memory.
A program is a prefix `x` that never programs the cell `block`, then at each of its leaves a
read of `block` followed by the program of `block` with the value read. Against the runtime at a
table not setting `block`, the square root of the law of an event is at most the square root of
the uniform average over values `v` of the laws of the prefix followed by the program of `block`
with `v`, plus twice the sum over the prefix's calls of `√(4 μⱼ)`. Here `μⱼ` is the mass of the
purified hidden sets at the `j`-th call of the prefix, for hidden sets containing `block`
(`rpow_inv_two_evalDistMap_read_le_program`).

The comparison runs through the table with `block` set to any value `t`
(`rpow_inv_two_evalDistMap_bind_purifiedHardwired_le_sum`). Against it, the leaves of the prefix
are fixed by the reset of the key of `block` (`resetMap_matrix_jointPost_purifiedHardwired`) and
leave `block` unset in the hardwired cells (`unset_run_branch`), which is what the one-cell identity
needs (`leafWeight_run_read_program`).

Status: no security theorem is proved here.
-/

open Matrix MeasureTheory
open scoped Kronecker ENNReal NNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity]

/-- The table with a `capacityKeyIn` cell set differs from the table within hidden sets that
contain the cell. -/
theorem differWithin_setCell_capacityKeyIn (table : HardwiredCells Rate Capacity) (block : Rate)
    (value : Option Capacity) {hidden : HiddenCells Rate Capacity}
    (hblock : block ∈ hidden.capacityKeyIn) :
    HardwiredCells.DifferWithin (table.setCell (.capacityKeyIn block) value) table hidden := by
  refine ⟨fun b hb ↦ ?_, fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h⟩
  by_cases h : b = block
  · exact h ▸ hblock
  · exact absurd (Function.update_of_ne h _ _) hb

theorem sum_inv_card_capacity :
    ∑ _v : Capacity, ((Fintype.card Capacity : NNReal)⁻¹ : NNReal) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

variable {L : LocalSig.{u, v}} (I : L.Interp)

/-- **The hop from a read of a `capacityKeyIn` cell to the program of a fresh value.** -/
theorem rpow_inv_two_evalDistMap_read_le_program (table : HardwiredCells Rate Capacity)
    (block : Rate) (htable : table.cell (.capacityKeyIn block) = none) (t : Capacity)
    {hidden : HiddenCells Rate Capacity} (hblock : block ∈ hidden.capacityKeyIn)
    (update : Unit → Option Capacity → Unit) {X Y : QReg → Type w} {A : QReg} {γ : Type*}
    [MeasurableSpace γ] (x : QuantumComp L (hardwiredSpec Rate Capacity Unit) X A)
    (hx : CallsOnly (KeyFree Rate Capacity Unit block) x) (E : (Σ u, X u) → QReg)
    (ℓ : ∀ p : Σ u, X u,
      p.1 ≃ (hardwiredSpec Rate Capacity Unit).In (readInPort block update) × E p)
    (g : ∀ p : Σ u, X u,
      (hardwiredSpec Rate Capacity Unit).Result (readInPort block update) →
        QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
          ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E p)))
    (k : ∀ p : Σ u, X u, Capacity →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E p)))
    (hg : ∀ p v, g p (some v, ()) = QuantumComp.queryBind (programInPort block v) (E p)
      (Equiv.refl _) fun _ ↦ k p v)
    (ρ : SubState A) (f : (Σ u, Y u) → γ) {s : Set γ} (hs : MeasurableSet s) :
    (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
        (x.bind fun u y ↦ QuantumComp.queryBind (readInPort block update) (E ⟨u, y⟩) (ℓ ⟨u, y⟩)
          (g ⟨u, y⟩)) ρ f s ^ (2⁻¹ : ℝ) ≤
      (∑ v, (((Fintype.card Capacity : NNReal)⁻¹ : NNReal) : ℝ≥0∞) *
          (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
            (x.bind fun u y ↦ QuantumComp.queryBind (programInPort block v) (E ⟨u, y⟩)
              (ℓ ⟨u, y⟩) fun _ ↦ k ⟨u, y⟩ v) ρ f s) ^ (2⁻¹ : ℝ) +
        2 * ∑' j, (4 * (purifiedHardwiredRuntime Rate Capacity table ()).queryWeight I
          (fun port ↦ diagonalMass (hiddenPurified hidden port)) x
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table ()).init.matrix) j) ^
            (2⁻¹ : ℝ) := by
  set table' := table.setCell (.capacityKeyIn block) (some t)
  have htable' : (table'.cell (.capacityKeyIn block)).isSome := by
    rw [SpongeDatabaseRegister.cell_setCell_self]
    rfl
  refine rpow_inv_two_evalDistMap_bind_purifiedHardwired_le_sum I table table' ()
    (differWithin_setCell_capacityKeyIn table block (some t) hblock) Finset.univ
    (fun _ ↦ (Fintype.card Capacity : NNReal)⁻¹) sum_inv_card_capacity.le x _ _ ρ f hs
    fun p ↦ ?_
  have hZ := ((purifiedHardwiredRuntime Rate Capacity table' ()).run I x).posSemidef_branch_apply
    p ((ρ.prod (purifiedHardwiredRuntime Rate Capacity table' ()).init).posSemidef)
  exact leafWeight_run_read_program I table block htable update (ℓ p) (g p) (k p) (hg p)
    (f ⁻¹' s) hZ (resetMap_matrix_jointPost_purifiedHardwired I table' () htable' x ρ p)
    (unset_run_branch I table' () block x hx ρ p)

end leanSphincs.Quantum
