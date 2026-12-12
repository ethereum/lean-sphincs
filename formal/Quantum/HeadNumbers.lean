module

public import Quantum.HeadAssembly

@[expose] public section

/-!
# The head term at Keccak's sizes

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), the payload-keyed head cells: the numbers.
The head term of the table-level hybrid (`rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate'`,
`Quantum/HeadAssembly.lean`) is, per inner permutation and call, `|MasterSeed| · |Coins| ·
(headRate + honestRoundBound / 2^(8 · hashBytes)) + |Coins|`. At Keccak's sizes the head rate is
`10 · 2^-144` (`headRate_eq`) and the non-head fraction at most `2^88 / 2^144`
(`honestRoundBound_le`, `Quantum/SignerRounds.lean`), together at most `2^-55`
(`headRate_add_nonHead_le`); with `|MasterSeed| = 2^256`, the head term is
`|DecomposedTable| · |Coins| · N · (2^-55 + 2^-256)`
(`rpow_inv_two_card_nsmul_sum_gameLaw_le_headNumeric`). The `2^-55` is the non-head fraction
under the crude round bound `honestRoundBound ≤ 2^88`; a sharper count of the honest rounds
lowers it in step.

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal NNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-- **The head rate at Keccak's sizes**: `10 · 2^-144`. -/
theorem headRate_eq : headRate = 10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
  rw [headRate, digestBits_eq]

/-- **The head rate and the non-head fraction at Keccak's sizes**: at most `2^-55`. -/
theorem headRate_add_nonHead_le :
    headRate + (honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ ≤
      ((2 : ℝ≥0∞) ^ 55)⁻¹ := by
  have hround : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ 88 := by exact_mod_cast honestRoundBound_le
  have hexp : (2 : ℝ≥0∞) ^ (8 * hashBytes) = 2 ^ 144 := by rw [hashBytes_eq]
  calc headRate + (honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹
      ≤ 10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + 2 ^ 88 * ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
        rw [headRate_eq, hexp]
        exact add_le_add le_rfl (mul_le_mul' hround le_rfl)
    _ = (10 + 2 ^ 88) * ((2 : ℝ≥0∞) ^ 144)⁻¹ := by rw [add_mul]
    _ ≤ 2 ^ 89 * ((2 : ℝ≥0∞) ^ 144)⁻¹ :=
        mul_le_mul' (by exact_mod_cast (by norm_num : (10 : ℕ) + 2 ^ 88 ≤ 2 ^ 89)) le_rfl
    _ = ((2 : ℝ≥0∞) ^ 55)⁻¹ := by
        rw [show (2 : ℝ≥0∞) ^ 144 = 2 ^ 55 * 2 ^ 89 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm, mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- **The hybrid over the decomposed tables, the head term at Keccak's sizes**:
`|DecomposedTable| · |Coins| · N · (2^-55 + 2^-256)`. -/
theorem rpow_inv_two_card_nsmul_sum_gameLaw_le_headNumeric {num_signatures : ℕ}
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
      2 * (N * (Fintype.card DecomposedTable * (N * (sourceRate K * Fintype.card Coins)) +
        Fintype.card DecomposedTable * (Fintype.card Coins *
          (N * (((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹))))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate' A K hsign hN).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (add_le_add le_rfl ?_)) (by norm_num))))
  have hcard : (Fintype.card DecomposedTable : ℝ≥0∞) =
      Fintype.card (SpongeKeys RateBits CapacityBits) *
        (Fintype.card (Equiv.Perm SpongeState) * Fintype.card MasterSeed) := by
    rw [show Fintype.card DecomposedTable = Fintype.card (SpongeKeys RateBits CapacityBits) *
      (Fintype.card (Equiv.Perm SpongeState) * Fintype.card MasterSeed) by
        rw [Fintype.card_prod, Fintype.card_prod]]
    push_cast
    rfl
  have hseed : (Fintype.card MasterSeed : ℝ≥0∞) = 2 ^ 256 := by
    rw [card_masterSeed, Nat.cast_pow, Nat.cast_ofNat]
  have hkey : ∀ M x : ℝ≥0∞, M ≠ 0 → M ≠ ⊤ →
      M * Fintype.card Coins * x + Fintype.card Coins = M * Fintype.card Coins * (x + M⁻¹) :=
    fun M x hM0 hMtop ↦ by
      rw [mul_add, mul_comm M (Fintype.card Coins : ℝ≥0∞), mul_assoc _ M M⁻¹,
        ENNReal.mul_inv_cancel hM0 hMtop, mul_one]
  calc (Fintype.card (SpongeKeys RateBits CapacityBits) : ℝ≥0∞) *
        (Fintype.card (Equiv.Perm SpongeState) * (N * (Fintype.card MasterSeed *
          (headRate * Fintype.card Coins + Fintype.card Coins *
            (honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹)) + Fintype.card Coins)))
      = Fintype.card (SpongeKeys RateBits CapacityBits) *
        (Fintype.card (Equiv.Perm SpongeState) * (N * (Fintype.card MasterSeed *
          Fintype.card Coins * (headRate + honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹) +
            Fintype.card Coins))) := by ring
    _ ≤ Fintype.card (SpongeKeys RateBits CapacityBits) *
        (Fintype.card (Equiv.Perm SpongeState) * (N * (Fintype.card MasterSeed *
          Fintype.card Coins * ((2 : ℝ≥0∞) ^ 55)⁻¹ + Fintype.card Coins))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (add_le_add (mul_le_mul' le_rfl headRate_add_nonHead_le) le_rfl)))
    _ = Fintype.card DecomposedTable * (Fintype.card Coins *
          (N * (((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹))) := by
        rw [hcard, hseed, hkey (2 ^ 256) _ (pow_ne_zero _ two_ne_zero)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
        generalize (2 : ℝ≥0∞) ^ 256 = M
        ring

end SufCma

end leanSphincs.Quantum

end
