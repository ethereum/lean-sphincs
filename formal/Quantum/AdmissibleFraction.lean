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
the admissibility condition come out of it: the coins with distinct indices that are not
separated (`fraction_not_separated_le` of `Quantum/SqueezeCellsFraction.lean`, summed over the
decomposed tables: `sum_sum_not_separated_le`), the inner permutations failing the fibre
condition (`fraction_not_goodHonestFibers_le` of `Quantum/FibreFraction.lean`, summed over the
keys, the seeds and the coins: `sum_sum_not_goodHonestFibers_le`) and the coins with distinct
indices failing the non-head condition (`fraction_not_goodNonHeads_le` of
`Quantum/HeadBadFraction.lean`, at most `2^-56` under the parameter admits:
`sum_sum_not_goodNonHeads_le`). The remaining bad set is `¬ (Clean ∧ IndicesNodup)`
(**`rpow_inv_two_avg_gameLaw_le_counted`**); it is counted, up to a structural hypothesis on the
honest calls, in `Quantum/CleanFraction.lean`.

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

/-- **The rate of the coins with distinct indices that are not separated**, as an expression in
the honest rounds (`fraction_not_separated_le'`): `2^-772 + honestRoundBound / 2^(8 · hashBytes)
+ honestRoundBound² / 2^rateBits`. -/
noncomputable def separationRate : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ 772)⁻¹ + honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ +
    honestRoundBound ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹

/-- **The rate of the coins with distinct indices failing the non-head condition**, as an
expression in the honest rounds (`fraction_not_goodNonHeads_le`): `honestRoundBound /
2^(8 · hashBytes)`. -/
noncomputable def nonHeadRate : ℝ≥0∞ :=
  honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹

/-- Under the parameter admits the separation rate is at most `2^-55`. -/
theorem separationRate_le : separationRate ≤ ((2 : ℝ≥0∞) ^ 55)⁻¹ := separation_terms_le

open scoped Classical in
/-- The coins with distinct indices that are not separated, summed over the decomposed tables:
at most a `s` fraction of the pairs for any bound `s` on the separation rate. -/
theorem sum_sum_not_separated_le_of {s : ℝ≥0∞} (hs : separationRate ≤ s) :
    ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞) else 0) ≤
      Fintype.card DecomposedTable * (Fintype.card Coins * s) := by
  calc ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
        (if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _θ₀ : DecomposedTable, (Fintype.card Coins * s) := by
        refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
        rw [Finset.sum_boole]
        exact (fraction_not_separated_le' θ₀.2.1 θ₀.2.2).trans (mul_le_mul' le_rfl hs)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open scoped Classical in
/-- The coins with distinct indices that are not separated, summed over the decomposed tables:
at most a `2^-55` fraction of the pairs. -/
theorem sum_sum_not_separated_le :
    ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞) else 0) ≤
      Fintype.card DecomposedTable * (Fintype.card Coins * ((2 : ℝ≥0∞) ^ 55)⁻¹) :=
  sum_sum_not_separated_le_of separationRate_le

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

/-- The non-head fraction at Keccak's sizes under the parameter admits: at most `2^-56`. -/
theorem nonHead_le : nonHeadRate ≤ ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
  unfold nonHeadRate
  have hround : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ 88 := by exact_mod_cast honestRoundBound_le
  have hexp : (2 : ℝ≥0∞) ^ (8 * hashBytes) = 2 ^ 144 := by rw [hashBytes_eq]
  calc (honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹
      ≤ 2 ^ 88 * ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
        rw [hexp]
        exact mul_le_mul' hround le_rfl
    _ = ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
        rw [show (2 : ℝ≥0∞) ^ 144 = 2 ^ 56 * 2 ^ 88 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm, mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

open scoped Classical in
/-- The coins with distinct indices failing the non-head condition, summed over the decomposed
tables: at most a `n` fraction of the pairs for any bound `n` on the non-head rate. -/
theorem sum_sum_not_goodNonHeads_le_of {n : ℝ≥0∞} (hn : nonHeadRate ≤ n) :
    ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if IndicesNodup θ₀.2.2 coins ∧ ¬ GoodNonHeads θ₀.2.1 coins then (1 : ℝ≥0∞) else 0) ≤
      Fintype.card DecomposedTable * (Fintype.card Coins * n) := by
  calc ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
        (if IndicesNodup θ₀.2.2 coins ∧ ¬ GoodNonHeads θ₀.2.1 coins then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _θ₀ : DecomposedTable, (Fintype.card Coins * n) := by
        refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
        rw [Finset.sum_boole]
        have hfilt : (univ.filter fun coins : Coins ↦
            IndicesNodup θ₀.2.2 coins ∧ ¬ GoodNonHeads θ₀.2.1 coins) =
            univ.filter fun coins : Coins ↦ IndicesNodup 0 coins ∧ ¬ GoodNonHeads θ₀.2.1 coins :=
          Finset.filter_congr fun coins _ ↦ by rw [indicesNodup_seed coins θ₀.2.2 0]
        rw [hfilt]
        exact (fraction_not_goodNonHeads_le θ₀.2.1).trans (mul_le_mul' le_rfl hn)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open scoped Classical in
/-- The coins with distinct indices failing the non-head condition, summed over the decomposed
tables: at most a `2^-56` fraction of the pairs. -/
theorem sum_sum_not_goodNonHeads_le :
    ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if IndicesNodup θ₀.2.2 coins ∧ ¬ GoodNonHeads θ₀.2.1 coins then (1 : ℝ≥0∞) else 0) ≤
      Fintype.card DecomposedTable * (Fintype.card Coins * ((2 : ℝ≥0∞) ^ 56)⁻¹) :=
  sum_sum_not_goodNonHeads_le_of nonHead_le

/-! ## The hybrid with the counted parts peeled off -/

open scoped Classical in
/-- Pointwise: a law at coins that are not clean or not admissible is at most the law at coins
that are not clean or without distinct indices, plus the indicators of the three counted
parts. -/
theorem ite_tableLaw_le (θ₀ : DecomposedTable) (coins : Coins) :
    (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
        tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) ≤
      (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins then 0 else
          tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ((if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞)
          else 0) +
        ((if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0) +
        (if IndicesNodup θ₀.2.2 coins ∧ ¬ GoodNonHeads θ₀.2.1 coins then (1 : ℝ≥0∞)
          else 0))) := by
  by_cases hadm : Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K
  · rw [ite_eq_left hadm]
    exact zero_le
  rw [ite_eq_right hadm]
  by_cases hrest : Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins
  · refine (tableLaw_apply_le_one A _ _).trans (le_add_left ?_)
    by_cases hfib : GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K
    · by_cases hsep : Separated θ₀.2.1 θ₀.2.2 coins
      · have hnh : ¬ GoodNonHeads θ₀.2.1 coins := fun h ↦
          hadm ⟨hrest.1, hsep, hrest.2, hfib, h⟩
        have hone : (if IndicesNodup θ₀.2.2 coins ∧ ¬ GoodNonHeads θ₀.2.1 coins then (1 : ℝ≥0∞)
            else 0) = 1 := ite_eq_left ⟨hrest.2, hnh⟩
        exact le_add_left (le_add_left hone.symm.le)
      · have hone : (if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞)
            else 0) = 1 := ite_eq_left ⟨hrest.2, hsep⟩
        exact le_add_right hone.symm.le
    · have hone : (if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0) = 1 :=
        ite_eq_left hfib
      exact le_add_left (le_add_right hone.symm.le)
  · rw [ite_eq_right hrest]
    exact le_add_right le_rfl

open scoped Classical in
/-- **The average hybrid with the separation, fibre and non-head parts counted, at any bounds
`s` and `n` on their rates**: the average game law is at most the square root of the average,
over the decomposed tables and the coins, of the laws at the coins that are not clean or without
distinct indices, plus the ideal laws of the admissible coins, plus
`s + 2^1177 · 2^(-575 (K + 1)) + n`, plus the counted term of `Quantum/HybridAverage.lean`. The
rates are expressions in `honestRoundBound` (`separationRate`, `nonHeadRate`); bounds for the
parameter admits are `rpow_inv_two_avg_gameLaw_le_counted`, for the pruning profiles those of
`Quantum/ProfileRounds.lean`. -/
theorem rpow_inv_two_avg_gameLaw_le_of_rates {s n : ℝ≥0∞} (hs : separationRate ≤ s)
    (hn : nonHeadRate ≤ n) {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        (s + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + n))) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_avg_gameLaw_le A K hsign hN).trans
    (add_le_add (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl)
  set D : ℝ≥0∞ := Fintype.card DecomposedTable * Fintype.card Coins with hD
  have hD0 : D ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hDtop : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  set cst : ℝ≥0∞ := s +
    ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + n) with hcst
  set bad := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins then 0 else
      tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) with hbad
  set ideal := ∑ θ₀ : DecomposedTable, ∑ coins : Coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
    idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true} else 0)
    with hideal
  set sep := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if IndicesNodup θ₀.2.2 coins ∧ ¬ Separated θ₀.2.1 θ₀.2.2 coins then (1 : ℝ≥0∞) else 0)
    with hsep
  set fib := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0) with hfib
  set nh := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if IndicesNodup θ₀.2.2 coins ∧ ¬ GoodNonHeads θ₀.2.1 coins then (1 : ℝ≥0∞) else 0) with hnh
  have hsplit : ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
        tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) ≤ bad + (sep + (fib + nh)) := by
    rw [hbad, hsep, hfib, hnh, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun coins _ ↦ ite_tableLaw_le A K θ₀ coins
  have hcount : sep + (fib + nh) ≤ D * cst := by
    rw [hcst, hD, mul_add, mul_add, mul_assoc, mul_assoc, mul_assoc]
    exact add_le_add (sum_sum_not_separated_le_of hs)
      (add_le_add (sum_sum_not_goodHonestFibers_le K) (sum_sum_not_goodNonHeads_le_of hn))
  calc (∑ θ₀ : DecomposedTable, ∑ coins : Coins,
        (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
          tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) + ideal) / D
      ≤ (bad + ideal + D * cst) / D := by
        refine ENNReal.div_le_div_right ?_ _
        calc _ ≤ bad + (sep + (fib + nh)) + ideal := add_le_add hsplit le_rfl
          _ = bad + ideal + (sep + (fib + nh)) := by ring
          _ ≤ _ := add_le_add le_rfl hcount
    _ = (bad + ideal) / D + cst := by
        rw [ENNReal.add_div, ENNReal.mul_div_right_comm, ENNReal.div_self hD0 hDtop, one_mul]

open scoped Classical in
/-- **The average hybrid with the separation, fibre and non-head parts counted**: the average
game law is at most the square root of the average, over the decomposed tables and the coins,
of the laws at the coins that are not clean or without distinct indices, plus the ideal laws of
the admissible coins, plus `2^-55 + 2^1177 · 2^(-575 (K + 1)) + 2^-56`, plus the counted term of
`Quantum/HybridAverage.lean`. -/
theorem rpow_inv_two_avg_gameLaw_le_counted {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        (((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
          ((2 : ℝ≥0∞) ^ 56)⁻¹))) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_avg_gameLaw_le_of_rates A K separationRate_le nonHead_le hsign hN

end SufCma

end leanSphincs.Quantum

end
