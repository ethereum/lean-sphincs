module

public import Quantum.HybridAverage
public import Quantum.FibreFraction
public import Quantum.SqueezeCellsFraction

@[expose] public section

/-!
# The counted part of the admissibility condition

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)): the hybrid of
`Quantum/HybridAverage.lean` averages, over the decomposed tables and the coins, the laws at the
coins that are not clean or not admissible. Each observed law is a subprobability
(`evalDistMap_apply_le_one`), so that average is at most the bad fraction, and the two parts of
the admissibility condition counted so far come out of it: the coins with distinct indices that
are not separated (`fraction_not_separated_le` of `Quantum/SqueezeCellsFraction.lean`, summed
over the decomposed tables: `sum_sum_not_separated_le`) and the inner permutations failing the
fibre condition (`fraction_not_goodHonestFibers_le` of `Quantum/FibreFraction.lean`, summed over
the keys, the seeds and the coins: `sum_sum_not_goodHonestFibers_le`). The remaining bad set is
`¬ (Clean ∧ IndicesNodup ∧ GoodLabels)` (**`rpow_inv_two_avg_gameLaw_le_counted`**): the clean
coins (§7 item 8), their distinct indices, and the label condition (§7 item 7 (a)) are what is
left to count.

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal NNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

/-! ## Observed laws are subprobabilities -/

section laws

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {X : QReg → Type w} {A : QReg}

/-- An observed law gives every set mass at most one: the run is trace non-increasing from a
state of trace at most one. -/
theorem evalDistMap_apply_le_one {γ : Type*} [MeasurableSpace γ] (x : QuantumComp L spec X A)
    (ρ : SubState A) (f : (Σ u, X u) → γ) (s : Set γ) : R.evalDistMap I x ρ f s ≤ 1 := by
  let : MeasurableSpace (Σ u, X u) := ⊤
  calc R.evalDistMap I x ρ f s ≤ R.evalDistMap I x ρ f Set.univ :=
        MeasureTheory.measure_mono (Set.subset_univ s)
    _ ≤ 1 := by
        rw [R.evalDistMap_apply_univ, ← DSubInstrument.outcomeMeasure_apply_univ]
        exact DSubInstrument.outcomeMeasure_apply_univ_le_one _ _

end laws

variable [Params]

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

/-- The law of the game at a decomposed table is a subprobability. -/
theorem gameLaw_apply_le_one (θ : DecomposedTable) (s : Set Bool) : gameLaw θ A s ≤ 1 := by
  unfold gameLaw
  exact evalDistMap_apply_le_one _ _ _ _ _ _

/-- The law of the hardwired game at the honest table of a decomposed table is a
subprobability. -/
theorem tableLaw_apply_le_one (θ : DecomposedTable) (s : Set Bool) : tableLaw θ A s ≤ 1 := by
  unfold tableLaw
  exact evalDistMap_apply_le_one _ _ _ _ _ _

/-- The ideal law is a subprobability. -/
theorem idealLaw_apply_le_one (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (table : HardwiredCells RateBits CapacityBits) (s : Set Bool) :
    idealLaw π seed A coins table s ≤ 1 := by
  unfold idealLaw
  exact evalDistMap_apply_le_one _ _ _ _ _ _

/-! ## The counted parts summed over the decomposed tables -/

open scoped Classical in
/-- The coins with distinct indices that are not separated, summed over the decomposed tables:
at most a `2^-55` fraction of the pairs. -/
theorem sum_sum_not_separated_le :
    ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞) else 0) ≤
      Fintype.card DecomposedTable * (Fintype.card Coins * ((2 : ℝ≥0∞) ^ 55)⁻¹) := by
  calc ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
        (if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _θ₀ : DecomposedTable, (Fintype.card Coins * ((2 : ℝ≥0∞) ^ 55)⁻¹) := by
        refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
        rw [Finset.sum_boole]
        exact fraction_not_separated_le θ₀.2.1 θ₀.2.2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open scoped Classical in
/-- The pairs of a decomposed table and coins failing the fibre condition: at most a
`2^1177 · 2^(-575 (K + 1))` fraction of the pairs. -/
theorem sum_sum_not_goodHonestFibers_le :
    ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0) ≤
      Fintype.card DecomposedTable * (Fintype.card Coins *
        ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹)) := by
  have e1 : ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
        (if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0) =
      ∑ _keys : SpongeKeys RateBits CapacityBits, ∑ seed : MasterSeed, ∑ coins : Coins,
        ∑ π : Equiv.Perm SpongeState,
          (if ¬ GoodHonestFibers π seed coins K then (1 : ℝ≥0∞) else 0) := by
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun keys ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun seed ↦ ?_
    exact Finset.sum_comm
  rw [e1]
  calc ∑ _keys : SpongeKeys RateBits CapacityBits, ∑ seed : MasterSeed, ∑ coins : Coins,
        ∑ π : Equiv.Perm SpongeState,
          (if ¬ GoodHonestFibers π seed coins K then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _keys : SpongeKeys RateBits CapacityBits, ∑ _seed : MasterSeed, ∑ _coins : Coins,
          (Fintype.card (Equiv.Perm SpongeState) *
            ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹)) := by
        refine Finset.sum_le_sum fun keys _ ↦ Finset.sum_le_sum fun seed _ ↦
          Finset.sum_le_sum fun coins _ ↦ ?_
        rw [Finset.sum_boole]
        exact fraction_not_goodHonestFibers_le seed coins K
    _ = Fintype.card DecomposedTable * (Fintype.card Coins *
          ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
        generalize ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹) = rate
        ring

/-! ## The hybrid with the counted parts peeled off -/

open scoped Classical in
/-- Pointwise: a law at coins that are not clean or not admissible is at most the law at coins
that are not clean, without distinct indices or without good labels, plus the indicators of the
two counted parts. -/
theorem ite_tableLaw_le (θ₀ : DecomposedTable) (coins : Coins) :
    (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
        tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) ≤
      (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins ∧ GoodLabels θ₀.2.1 θ₀.2.2 coins
          then 0 else tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ((if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞)
          else 0) +
        (if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0)) := by
  by_cases hadm : Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K
  · rw [ite_eq_left hadm]
    exact zero_le
  rw [ite_eq_right hadm]
  by_cases hrest : Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins ∧
      GoodLabels θ₀.2.1 θ₀.2.2 coins
  · refine (tableLaw_apply_le_one A _ _).trans (le_add_left ?_)
    by_cases hfib : GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K
    · have hsep : ¬ Separated θ₀.2.1 θ₀.2.2 coins := fun hsep ↦
        hadm ⟨hrest.1, hsep, hrest.2.1, hfib, hrest.2.2⟩
      have hone : (if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞)
          else 0) = 1 := ite_eq_left ⟨hrest.2.1, hsep⟩
      exact le_add_right hone.symm.le
    · have hone : (if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0) = 1 :=
        ite_eq_left hfib
      exact le_add_left hone.symm.le
  · rw [ite_eq_right hrest]
    exact le_add_right le_rfl

open scoped Classical in
/-- **The average hybrid with the separation and fibre parts counted**: the average game law is
at most the square root of the average, over the decomposed tables and the coins, of the laws at
the coins that are not clean, without distinct indices or without good labels, plus the ideal
laws of the admissible coins, plus `2^-55 + 2^1177 · 2^(-575 (K + 1))`, plus the counted term of
`Quantum/HybridAverage.lean`. -/
theorem rpow_inv_two_avg_gameLaw_le_counted {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins ∧
              GoodLabels θ₀.2.1 θ₀.2.2 coins then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        (((2 : ℝ≥0∞) ^ 55)⁻¹ +
          (2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹)) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_avg_gameLaw_le A K hsign hN).trans
    (add_le_add (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl)
  set D : ℝ≥0∞ := Fintype.card DecomposedTable * Fintype.card Coins with hD
  have hD0 : D ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hDtop : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  set bad := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins ∧
        GoodLabels θ₀.2.1 θ₀.2.2 coins then 0 else
      tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) with hbad
  set ideal := ∑ θ₀ : DecomposedTable, ∑ coins : Coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
    idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true} else 0)
    with hideal
  set sep := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞) else 0)
    with hsep
  set fib := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0) with hfib
  have hsplit : ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
        tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) ≤ bad + (sep + fib) := by
    rw [hbad, hsep, hfib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun coins _ ↦ ite_tableLaw_le A K θ₀ coins
  have hcount : sep + fib ≤ D * (((2 : ℝ≥0∞) ^ 55)⁻¹ +
      (2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹) := by
    rw [mul_add, hD, mul_assoc, mul_assoc]
    exact add_le_add (sum_sum_not_separated_le) (sum_sum_not_goodHonestFibers_le K)
  calc (∑ θ₀ : DecomposedTable, ∑ coins : Coins,
        (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
          tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) + ideal) / D
      ≤ (bad + ideal + D * (((2 : ℝ≥0∞) ^ 55)⁻¹ +
          (2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹)) / D := by
        refine ENNReal.div_le_div_right ?_ _
        calc _ ≤ bad + (sep + fib) + ideal := add_le_add hsplit le_rfl
          _ = bad + ideal + (sep + fib) := by ring
          _ ≤ _ := add_le_add le_rfl hcount
    _ = (bad + ideal) / D + (((2 : ℝ≥0∞) ^ 55)⁻¹ +
          (2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹) := by
        rw [ENNReal.add_div, ENNReal.mul_div_right_comm, ENNReal.div_self hD0 hDtop, one_mul]

end SufCma

end leanSphincs.Quantum

end
