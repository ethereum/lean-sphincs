module

public import Quantum.HybridNumbers

@[expose] public section

/-!
# The table-level hybrid as an average

Slice S3 of `quantum-security/qrpm-design.md` (§3.4): the hybrid of `Quantum/HybridNumbers.lean`
divided by `√(|DecomposedTable| · |Coins|)`. The average of the game's law over the decomposed
tables (the honest tables, `Quantum/HiddenCells.lean`) is bounded by the average, over the
decomposed tables and the coins, of the laws at the coins that are not clean or not admissible
and of the ideal laws of the admissible coins, plus the counted term
`2 √(N² ((K + 1) 2^-422 + 2^-55 + 2^-256))` (`rpow_inv_two_avg_gameLaw_le`). The two averages on
the right are the quantities the remaining slices count: the bad fraction of the coins, and
the ideal game's forgery probability.

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal NNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- **The hybrid over the decomposed tables as an average**: the average game law against the
average of the uncounted laws plus the counted term. -/
theorem rpow_inv_two_avg_gameLaw_le {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins)) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_card_nsmul_sum_gameLaw_le_numeric A K hsign hN
  have hC0 : (Fintype.card Coins : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hCtop : (Fintype.card Coins : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hD0 : (Fintype.card DecomposedTable : ℝ≥0∞) * Fintype.card Coins ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hC0
  have hDtop : (Fintype.card DecomposedTable : ℝ≥0∞) * Fintype.card Coins ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hCtop
  have hR0 : ((Fintype.card DecomposedTable : ℝ≥0∞) * Fintype.card Coins) ^ (2⁻¹ : ℝ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hD0 h
    · exact hDtop h
  have hRtop : ((Fintype.card DecomposedTable : ℝ≥0∞) * Fintype.card Coins) ^ (2⁻¹ : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hDtop
  have key := ENNReal.div_le_div_right h
    (((Fintype.card DecomposedTable : ℝ≥0∞) * Fintype.card Coins) ^ (2⁻¹ : ℝ))
  have hL : (Fintype.card Coins • ∑ θ, gameLaw θ A {true}) ^ (2⁻¹ : ℝ) /
      ((Fintype.card DecomposedTable : ℝ≥0∞) * Fintype.card Coins) ^ (2⁻¹ : ℝ) =
      ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) := by
    rw [← ENNReal.div_rpow_of_nonneg _ _ (by norm_num), nsmul_eq_mul,
      mul_comm (Fintype.card DecomposedTable : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ hC0 hCtop]
  have hT : 2 * (Fintype.card DecomposedTable * (Fintype.card Coins * (N * (N *
        ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ + (((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))))) ^
          (2⁻¹ : ℝ) / ((Fintype.card DecomposedTable : ℝ≥0∞) * Fintype.card Coins) ^ (2⁻¹ : ℝ) =
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) := by
    rw [mul_div_assoc, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_div_right_comm, ENNReal.div_self hR0 hRtop, one_mul]
  rw [ENNReal.add_div, hL, ← ENNReal.div_rpow_of_nonneg _ _ (by norm_num), hT] at key
  exact key

end SufCma

end leanSphincs.Quantum

end
