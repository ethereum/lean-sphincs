module

public import Quantum.HeadNumbers

@[expose] public section

/-!
# The table-level hybrid at Keccak's sizes

Slice S3 of `quantum-security/qrpm-design.md` (§3.4): the numbers of the two counted terms of
the table-level hybrid. The source rate of the sector weights
(`sourceRate K = 2 (K + 1) honestRoundBound / 2^512 + (K + 1) honestRoundBound / 2^1088`,
`Quantum/CellSources.lean`) is at most `(K + 1) · 2^-422` under `honestRoundBound ≤ 2^88`
(`sourceRate_le`), and with the head term of `Quantum/HeadNumbers.lean` the hybrid reads
`√(|Coins| Σ_θ gameLaw) ≤ √(bad laws + ideal laws) + 2 √(|DecomposedTable| · |Coins| · N² ·
((K + 1) 2^-422 + 2^-55 + 2^-256))` (`rpow_inv_two_card_nsmul_sum_gameLaw_le_numeric`; the
`N²` is the Cauchy-Schwarz factor `N` times the `N` calls). What
the right-hand side still holds uncounted: the laws at the coins that are not clean or not
admissible, and the ideal laws of the admissible coins.

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal NNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

omit [Params] in
/-- A power of two divided out of an inverse power of two. -/
theorem two_pow_inv_mul (a b : ℕ) : ((2 : ℝ≥0∞) ^ (a + b))⁻¹ * 2 ^ b = (2 ^ a)⁻¹ := by
  rw [pow_add, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
    (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    mul_one]

/-- **The source rate at Keccak's sizes**: at most `(K + 1) · 2^-422`. -/
theorem sourceRate_le (K : ℕ) : sourceRate K ≤ (K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ := by
  have hround : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ 88 := by exact_mod_cast honestRoundBound_le
  have hcap : (Fintype.card CapacityBits : ℝ≥0∞) = 2 ^ (424 + 88) := by
    rw [card_capacityBits, Nat.cast_pow, Nat.cast_ofNat]
  have hrate : (Fintype.card RateBits : ℝ≥0∞) = 2 ^ (1000 + 88) := by
    rw [card_rateBits, Nat.cast_pow, Nat.cast_ofNat]
  have hone : ((2 : ℝ≥0∞) ^ 1000)⁻¹ ≤ (2 ^ 424)⁻¹ :=
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
  have hsum : ((2 : ℝ≥0∞) ^ 424)⁻¹ + (2 ^ 424)⁻¹ + (2 ^ 1000)⁻¹ ≤ (2 ^ 422)⁻¹ := by
    calc ((2 : ℝ≥0∞) ^ 424)⁻¹ + (2 ^ 424)⁻¹ + (2 ^ 1000)⁻¹
        ≤ (2 ^ 424)⁻¹ + (2 ^ 424)⁻¹ + ((2 ^ 424)⁻¹ + (2 ^ 424)⁻¹) :=
          add_le_add le_rfl (hone.trans le_self_add)
      _ = ((2 : ℝ≥0∞) ^ (422 + 2))⁻¹ * 2 ^ 2 := by ring
      _ = (2 ^ 422)⁻¹ := two_pow_inv_mul 422 2
  calc sourceRate K
      = (K + 1) * ((Fintype.card CapacityBits : ℝ≥0∞)⁻¹ * honestRoundBound) +
          (K + 1) * ((Fintype.card CapacityBits : ℝ≥0∞)⁻¹ * honestRoundBound) +
          (K + 1) * ((Fintype.card RateBits : ℝ≥0∞)⁻¹ * honestRoundBound) := rfl
    _ ≤ (K + 1) * ((2 ^ (424 + 88))⁻¹ * 2 ^ 88) + (K + 1) * ((2 ^ (424 + 88))⁻¹ * 2 ^ 88) +
          (K + 1) * ((2 ^ (1000 + 88))⁻¹ * 2 ^ 88) := by
        rw [hcap, hrate]
        exact add_le_add (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl hround))
          (mul_le_mul' le_rfl (mul_le_mul' le_rfl hround)))
          (mul_le_mul' le_rfl (mul_le_mul' le_rfl hround))
    _ = (K + 1) * (((2 : ℝ≥0∞) ^ 424)⁻¹ + (2 ^ 424)⁻¹ + (2 ^ 1000)⁻¹) := by
        rw [two_pow_inv_mul, two_pow_inv_mul]
        ring
    _ ≤ (K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ := mul_le_mul' le_rfl hsum

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- **The hybrid over the decomposed tables at Keccak's sizes**: the counted terms are
`|DecomposedTable| · |Coins| · N² · ((K + 1) 2^-422 + 2^-55 + 2^-256)`. -/
theorem rpow_inv_two_card_nsmul_sum_gameLaw_le_numeric {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    (Fintype.card Coins • ∑ θ, gameLaw θ A {true}) ^ (2⁻¹ : ℝ) ≤
      (∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) ^ (2⁻¹ : ℝ) +
      2 * (Fintype.card DecomposedTable * (Fintype.card Coins * (N * (N *
        ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
          (((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_card_nsmul_sum_gameLaw_le_headNumeric A K hsign hN).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))))
  calc (N : ℝ≥0∞) * (Fintype.card DecomposedTable * (N * (sourceRate K * Fintype.card Coins)) +
        Fintype.card DecomposedTable * (Fintype.card Coins *
          (N * (((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹))))
      = Fintype.card DecomposedTable * (Fintype.card Coins * (N * (N *
          (sourceRate K + (((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹))))) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (add_le_add (sourceRate_le K) le_rfl))))

end SufCma

end leanSphincs.Quantum

end
