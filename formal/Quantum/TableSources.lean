module

public import Quantum.AdmissibleHybrid

@[expose] public section

/-!
# The hybrid over the decomposed tables, the sources counted

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §3.8): the free-key route lifted from
fixed keys, inner permutation and seed to the sum over the decomposed tables. `|Coins|` times
the sum over the decomposed tables of the laws of the game is the sum over the keys, inner
permutation and seed and the coins of the laws at the coins' tables
(`card_coins_nsmul_sum_eq_sum_coinTable`, `sum_gameLaw_eq_sum_tableLaw_all`), and the hybrid of
`Quantum/SqueezeHybrid.lean` holds at each pair, so one application of the summed hybrid lemma
over the pairs gives: `|Coins|` times the sum of the laws of the game is at most the laws at the
pairs that are not clean and admissible, plus the laws of the ideal game at the admissible pairs,
plus `2 √(N (|DecomposedTable| · N · sourceRate K · |Coins| + head weights))`
(`rpow_inv_two_card_nsmul_sum_gameLaw_le`).

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal NNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable [Params]

namespace SufCma

variable (A : SchemeAdversary) {num_signatures : ℕ}
  (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) (K : ℕ)
include hsign

open scoped Classical in
/-- **The hybrid over the decomposed tables, the sources counted.** `|Coins|` times the sum
over the decomposed tables of the laws of the game is at most the laws at the pairs of a table
and coins that are not clean and admissible, plus the laws of the ideal game at the admissible
pairs, plus `2 √(N (|DecomposedTable| · N · sourceRate K · |Coins| + head weights))`. -/
theorem rpow_inv_two_card_nsmul_sum_gameLaw_le {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    (Fintype.card Coins • ∑ θ, gameLaw θ A {true}) ^ (2⁻¹ : ℝ) ≤
      (∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) ^ (2⁻¹ : ℝ) +
      2 * (N * (Fintype.card DecomposedTable * (N * (sourceRate K * Fintype.card Coins)) +
        ∑ θ₀ : DecomposedTable, ∑ coins, ∑ j ∈ range N,
          (if Admissible θ₀.2.1 θ₀.2.2 coins K then headWeight θ₀.2.1 θ₀.2.2 coins A j
          else 0))) ^ (2⁻¹ : ℝ) := by
  have h1 : ∑ θ, gameLaw θ A {true} = ∑ θ, tableLaw θ A {true} :=
    sum_apply_eq_sum_apply_of_sum_eq _ _ {true} (sum_gameLaw_eq_sum_tableLaw_all A)
  rw [h1, card_coins_nsmul_sum_eq_sum_coinTable (fun θ ↦ tableLaw θ A {true})]
  have hpairs := rpow_inv_two_sum_le_of_forall
    (fun p : DecomposedTable × Coins ↦ tableLaw (coinTable p.1.1 p.1.2.1 p.1.2.2 p.2) A {true})
    (fun p : DecomposedTable × Coins ↦
      if Clean p.1.2.1 p.1.2.2 p.2 ∧ Admissible p.1.2.1 p.1.2.2 p.2 K then
        idealLaw p.1.2.1 p.1.2.2 A p.2 (squeezeTable p.1.2.2 p.2) {true}
      else tableLaw (coinTable p.1.1 p.1.2.1 p.1.2.2 p.2) A {true})
    (fun (p : DecomposedTable × Coins) j ↦
      if Clean p.1.2.1 p.1.2.2 p.2 ∧ Admissible p.1.2.1 p.1.2.2 p.2 K then
        squeezeHiddenWeight p.1.2.1 p.1.2.2 A p.2 j else 0) N
    (fun p ↦ ?_)
  · have e1 : ∑ p : DecomposedTable × Coins,
        tableLaw (coinTable p.1.1 p.1.2.1 p.1.2.2 p.2) A {true} =
        ∑ θ₀ : DecomposedTable, ∑ coins, tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true} :=
      Fintype.sum_prod_type _
    have e2 : ∑ p : DecomposedTable × Coins,
        (if Clean p.1.2.1 p.1.2.2 p.2 ∧ Admissible p.1.2.1 p.1.2.2 p.2 K then
          idealLaw p.1.2.1 p.1.2.2 A p.2 (squeezeTable p.1.2.2 p.2) {true}
        else tableLaw (coinTable p.1.1 p.1.2.1 p.1.2.2 p.2) A {true}) =
        ∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then
            idealLaw θ₀.2.1 θ₀.2.2 A coins (squeezeTable θ₀.2.2 coins) {true}
          else tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) :=
      Fintype.sum_prod_type _
    have e3 : ∑ p : DecomposedTable × Coins, ∑ j ∈ range N,
        (if Clean p.1.2.1 p.1.2.2 p.2 ∧ Admissible p.1.2.1 p.1.2.2 p.2 K then
          squeezeHiddenWeight p.1.2.1 p.1.2.2 A p.2 j else 0) =
        ∑ θ₀ : DecomposedTable, ∑ coins, ∑ j ∈ range N,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then
            squeezeHiddenWeight θ₀.2.1 θ₀.2.2 A coins j else 0) :=
      Fintype.sum_prod_type _
    rw [e1, e2, e3] at hpairs
    refine hpairs.trans (add_le_add ?_ ?_)
    · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
      rw [← sum_idealLaw_squeezeTable_apply_admissible θ₀.2.1 θ₀.2.2 A hsign K,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun coins _ ↦ ?_
      by_cases hc : Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K
      · simp only [ite_eq_left hc, ite_eq_left hc.2, zero_add, le_refl]
      · simp only [ite_eq_right hc]
        exact le_add_right le_rfl
    · refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (by norm_num))
      calc ∑ θ₀ : DecomposedTable, ∑ coins, ∑ j ∈ range N,
            (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then
              squeezeHiddenWeight θ₀.2.1 θ₀.2.2 A coins j else 0)
          ≤ ∑ θ₀ : DecomposedTable, (N * (sourceRate K * Fintype.card Coins) +
              ∑ coins, ∑ j ∈ range N, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
                headWeight θ₀.2.1 θ₀.2.2 coins A j else 0)) := by
            refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
            refine le_trans ?_ (sum_sum_sectorWeight_le θ₀.2.1 θ₀.2.2 A K N)
            rw [← sum_squeezeHiddenWeight_eq_admissible θ₀.2.1 θ₀.2.2 A hsign K N]
            refine Finset.sum_le_sum fun coins _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hc : Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K
            · simp only [ite_eq_left hc, ite_eq_left hc.2, le_refl]
            · simp only [ite_eq_right hc, zero_le]
        _ = Fintype.card DecomposedTable * (N * (sourceRate K * Fintype.card Coins)) +
              ∑ θ₀ : DecomposedTable, ∑ coins, ∑ j ∈ range N,
                (if Admissible θ₀.2.1 θ₀.2.2 coins K then
                  headWeight θ₀.2.1 θ₀.2.2 coins A j else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · by_cases hc : Clean p.1.2.1 p.1.2.2 p.2 ∧ Admissible p.1.2.1 p.1.2.2 p.2 K
    · simp only [ite_eq_left hc]
      have h := rpow_inv_two_tableLaw_coinTable_le p.1.2.1 p.1.2.2 A p.1.1 p.2 hc.1
      rwa [tsum_eq_sum (s := range N) fun j hj ↦ by
        rw [squeezeHiddenWeight, QuantumRuntime.queryWeight_eq_zero_of_isTotalQueryBound _ _
          (hN p.1.2.1 p.1.2.2 p.2) (not_lt.mp (mt Finset.mem_range.mpr hj)) _, mul_zero,
          ENNReal.zero_rpow_of_pos (by norm_num)]] at h
    · simp only [ite_eq_right hc, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        Finset.sum_const_zero, add_zero, le_refl]

end SufCma

end leanSphincs.Quantum
