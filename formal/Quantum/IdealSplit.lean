module

public import Quantum.HiddenTrace
public import Quantum.SqueezeHybrid

@[expose] public section

/-!
# Splitting the ideal law at the event `H`

Slice S4 of `quantum-security/qrpm-design.md` (§7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2). The ideal law of a win (`idealLaw`,
`Quantum/SqueezeHybrid.lean`) at the empty cells is at most the mass of the final states of the
game's outcome that win outside `H`, plus the mass of `H` (`hiddenTraceMass`,
`Quantum/HiddenTrace.lean`).

* **Generic** (`evalDistMap_map_true_le`): the weight of `true` of a program whose verdict is
  read off the value of `x` is at most the final mass of `x` on the states of a winning value
  outside a set `C`, plus the final mass of `C`.
* **The ideal game** (`winFreeSet`, `winFreeMass`, `idealLaw_true_le`): the ideal law of `true`
  at the empty cells is at most `winFreeMass` plus `hiddenTraceMass`; summed over the coins, at
  most the sum of `winFreeMass` plus `2^-117` per coin assignment (`sum_idealLaw_true_le`).

**Status.** The split; the bound on `winFreeMass` (the classification of a win outside `H`) is
a later part, and no security theorem is proved here.
-/

open Matrix Finset
open scoped Kronecker ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## The split of a verdict -/

section generic

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {A B : QReg} {α : Type}

/-- The trace of a positive semidefinite matrix is the mass of every basis state. -/
theorem ofReal_trace_re_eq_diagonalMass_univ {β : Type} [Fintype β] (σ : Matrix β β ℂ)
    (hσ : σ.PosSemidef) : ENNReal.ofReal σ.trace.re = diagonalMass Set.univ σ := by
  rw [ofReal_trace_re_eq_sum σ hσ]
  simp [diagonalMass]

/-- **The split of a verdict.** The weight of `true` of the program reading the verdict `g` off
the value of `x` is at most the final mass of `x` on the states of a winning value outside `C`,
plus the final mass of `C`. -/
theorem evalDistMap_map_true_le (x : QuantumComp₂ L spec A B α) (g : α → Bool) (ρ : SubState A)
    (C : ∀ p : Σ u, QuantumComp₂.Leaf B α u, Set (p.1 × R.D)) :
    R.evalDistMap I (QuantumComp₂.map g x) ρ (fun p ↦ p.2.2) {true} ≤
      finalMass R I x (ρ.matrix ⊗ₖ R.init.matrix) (fun p ↦ {a | g p.2.2 = true ∧ a ∉ C p}) +
        finalMass R I x (ρ.matrix ⊗ₖ R.init.matrix) C := by
  classical
  set σ := ρ.matrix ⊗ₖ R.init.matrix
  have hσ : σ.PosSemidef := (ρ.prod R.init).posSemidef
  have hs : Summable fun a ↦ (R.run₂ I x).branch a σ :=
    (R.run₂ I x).isCPTNIFamily.summable_apply σ
  -- the left side is the trace of the branch at `true`
  have hleft : R.evalDistMap I (QuantumComp₂.map g x) ρ (fun p ↦ p.2.2) {true} =
      ENNReal.ofReal ((R.run₂ I (QuantumComp₂.map g x)).branch true σ).trace.re := by
    refine (R.evalDistMap_apply I (QuantumComp₂.map g x) ρ (fun p ↦ p.2.2)
      (measurableSet_singleton true)).trans ?_
    rw [← (QuantumComp₂.leafEquiv B Bool).tsum_eq, tsum_fintype, Fintype.sum_bool]
    simp only [QuantumComp₂.leafEquiv_apply, Set.indicator, Set.mem_singleton_iff,
      Bool.false_eq_true, ite_true, ite_false, Pi.one_apply, mul_one, mul_zero, add_zero]
    rfl
  rw [hleft, R.run₂_map, SubInstrument.branch_map_apply]
  set S : Set α := g ⁻¹' {true}
  have hS : Summable fun a : S ↦ (R.run₂ I x).branch a σ := hs.subtype (· ∈ S)
  have hT : Summable fun a : S ↦ ((R.run₂ I x).branch a σ).trace :=
    hS.matrix_trace
  rw [Matrix.trace_tsum hS, Complex.re_tsum hT,
    ENNReal.ofReal_tsum_of_nonneg
      (fun a : S ↦ (R.run₂ I x).trace_re_branch_apply_nonneg (a : α) hσ)
      (Complex.reCLM.summable hT)]
  unfold finalMass
  rw [← tsum_add, ← (QuantumComp₂.leafEquiv B α).tsum_eq]
  refine (tsum_le_tsum (f := fun a : S ↦ ENNReal.ofReal ((R.run₂ I x).branch a σ).trace.re)
    (g := fun a : S ↦
      diagonalMass {z | g a = true ∧ z ∉ C ⟨B, rfl, a⟩} ((R.run₂ I x).branch a σ) +
        diagonalMass (C ⟨B, rfl, a⟩) ((R.run₂ I x).branch a σ))
    fun a ↦ ?_).trans ?_
  · dsimp only
    rw [ofReal_trace_re_eq_diagonalMass_univ _ ((R.run₂ I x).posSemidef_branch_apply a hσ)]
    refine (diagonalMass_mono (fun z _ ↦ ?_) _).trans (diagonalMass_union_le _ _ _)
    by_cases hz : z ∈ C ⟨B, rfl, a⟩
    · exact Or.inr hz
    · exact Or.inl ⟨a.2, hz⟩
  · exact tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun a : α ↦ diagonalMass {z | g a = true ∧ z ∉ C ⟨B, rfl, a⟩} ((R.run₂ I x).branch a σ) +
        diagonalMass (C ⟨B, rfl, a⟩) ((R.run₂ I x).branch a σ))

end generic

/-! ## The ideal game -/

section game

open SufCma

variable [Params] (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)

/-- **The winning final states outside `H`**: the outcome wins, and the final state is not in
`H`. -/
def winFreeSet (coins : Coins) (p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u) :
    Set (p.1 × PurifiedState) :=
  {a | (winning p.2.2.1.2 p.2.2.1.1 && p.2.2.2.1) = true ∧ a ∉ hiddenTraceSet π seed coins p}

/-- **The mass of a win outside `H`** in the final outcome of the ideal game against the purified
runtime of the empty cells. -/
noncomputable def winFreeMass (coins : Coins) : ℝ≥0∞ :=
  finalMass (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
    (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (winFreeSet π seed coins)

/-- **The split of the ideal law at `H`**: the ideal law of a win at the empty cells is at most
the mass of a win outside `H` plus the mass of `H`. -/
theorem idealLaw_true_le (coins : Coins) :
    idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) {true} ≤
      winFreeMass π seed A coins + hiddenTraceMass π seed A coins := by
  unfold idealLaw winFreeMass hiddenTraceMass
  rw [hardwiredGame_eq_bind_outcome, ← QuantumComp₂.map_eq_bind_pure]
  exact evalDistMap_map_true_le _ _ _ _ _ _

/-- **The split, summed over the coins**: the ideal laws of a win at the empty cells add up to at
most the masses of a win outside `H` plus `2^-117` per coin assignment. -/
theorem sum_idealLaw_true_le :
    ∑ coins, idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) {true} ≤
      ∑ coins, winFreeMass π seed A coins + ((2 : ℝ≥0∞) ^ 117)⁻¹ * Fintype.card Coins := by
  refine (Finset.sum_le_sum fun coins _ ↦ idealLaw_true_le π seed A coins).trans ?_
  rw [Finset.sum_add_distrib]
  have h := sum_hiddenTraceMass_le_numeric π seed A
  exact add_le_add le_rfl h

end game

end leanSphincs.Quantum
