module

public import Quantum.IntermediateHits
public import Quantum.CleanFraction

@[expose] public section

/-!
# The intermediate ideal hits as a bad-coin fraction

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (a) and (e)). A proper prefix of an
honest tail that reaches its target along the ideal path is an `IntermediateHit` of the coins
(`Quantum/TailTargets.lean`; the case the program cost of S5 must exclude), hence
an `IntermediateCollision` (`Quantum/IntermediateHits.lean`), counted there at a
`honestRoundBound · 2^-144` fraction of the coins with distinct indices. The honest calls have
distinct indices under every choice of coins (`Quantum/HonestStructure.lean`), so:

* `fraction_intermediateHit_le`, `fraction_intermediateCollision_le'`: the coins with an
  intermediate hit (with an intermediate collision) are at most a `honestRoundBound · 2^-144`
  fraction, under the parameter admits at most `2^-56` (`intermediateRate_le`).
* `sum_sum_intermediateCollision_le_of`: summed over the decomposed tables.
* `rpow_inv_two_avg_gameLaw_le_ideal_intermediate`: the hybrid of
  `Quantum/CleanFraction.lean` with the ideal laws kept only at the coins without an
  intermediate collision, at the cost of the counted rate; `…_counted` under the admits.

**Status.** The ideal laws left are those of the admissible coins without an intermediate
collision; on them no proper prefix of an honest tail reaches its target along the ideal path
(`intermediateCollision_of_intermediateHit`, `intermediateHit_of_honestTail`). No security bound
is proved here.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-! ## The fractions -/

/-- **The intermediate rate**: `honestRoundBound · 2^-144`. -/
noncomputable def intermediateRate : ℝ≥0∞ :=
  (honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹

/-- Under the parameter admits the intermediate rate is at most `2^-56`. -/
theorem intermediateRate_le : intermediateRate ≤ ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
  have hR : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ 88 := by exact_mod_cast honestRoundBound_le
  refine (mul_le_mul' hR le_rfl).trans (le_of_eq ?_)
  have hsplit : ((2 : ℝ≥0∞) ^ 144) = 2 ^ 88 * 2 ^ 56 := by rw [← pow_add]
  rw [hsplit, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
    (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ← mul_assoc,
    ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]

open scoped Classical in
/-- **The coins with an intermediate collision are at most an `intermediateRate` fraction**: the
honest calls have distinct indices under every choice of coins. -/
theorem fraction_intermediateCollision_le' (seed : MasterSeed) :
    (#(univ.filter fun coins : Coins ↦ IntermediateCollision seed coins) : ℝ≥0∞) ≤
      Fintype.card Coins * intermediateRate := by
  refine le_trans ?_ (fraction_intermediateCollision_le seed)
  exact_mod_cast Finset.card_le_card (filter_subset_filter_of_imp univ
    (fun coins ↦ IntermediateCollision seed coins)
    (fun coins ↦ IndicesNodup seed coins ∧ IntermediateCollision seed coins)
    fun coins h ↦ ⟨indicesNodup seed coins, h⟩)

open scoped Classical in
/-- **The coins with an intermediate hit are at most an `intermediateRate` fraction.** -/
theorem fraction_intermediateHit_le (π : Equiv.Perm SpongeState) (seed : MasterSeed) :
    (#(univ.filter fun coins : Coins ↦ IntermediateHit π seed coins) : ℝ≥0∞) ≤
      Fintype.card Coins * intermediateRate := by
  refine le_trans ?_ (fraction_intermediateCollision_le' seed)
  exact_mod_cast Finset.card_le_card (filter_subset_filter_of_imp univ
    (fun coins ↦ IntermediateHit π seed coins) (fun coins ↦ IntermediateCollision seed coins)
    fun _ h ↦ intermediateCollision_of_intermediateHit h)

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- The coins with an intermediate collision, summed over the decomposed tables: at most an `i`
fraction of the pairs for any bound `i` on the intermediate rate. -/
theorem sum_sum_intermediateCollision_le_of {i : ℝ≥0∞} (hi : intermediateRate ≤ i) :
    ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if IntermediateCollision θ₀.2.2 coins then (1 : ℝ≥0∞) else 0) ≤
      Fintype.card DecomposedTable * (Fintype.card Coins * i) := by
  calc ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
        (if IntermediateCollision θ₀.2.2 coins then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _θ₀ : DecomposedTable, (Fintype.card Coins * i) := by
        refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
        rw [Finset.sum_boole]
        exact (fraction_intermediateCollision_le' θ₀.2.2).trans (mul_le_mul' le_rfl hi)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open scoped Classical in
/-- **The average hybrid with the intermediate collisions counted**: as
`rpow_inv_two_avg_gameLaw_le_ideal`, with the ideal laws kept only at the admissible coins
without an intermediate collision, plus any bound `i` on the intermediate rate. -/
theorem rpow_inv_two_avg_gameLaw_le_ideal_intermediate {s n c i : ℝ≥0∞}
    (hs : separationRate ≤ s) (hn : nonHeadRate ≤ n) (hc : cellsRate K ≤ c)
    (hi : intermediateRate ≤ i) {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins,
          (if Admissible θ₀.2.1 θ₀.2.2 coins K ∧ ¬ IntermediateCollision θ₀.2.2 coins then
            idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        (((s + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + n)) +
          ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + c)) + i)) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_avg_gameLaw_le_ideal A K hs hn hc hsign hN).trans
    (add_le_add (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl)
  set D : ℝ≥0∞ := Fintype.card DecomposedTable * Fintype.card Coins with hD
  have hD0 : D ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hDtop : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  set ideal := ∑ θ₀ : DecomposedTable, ∑ coins : Coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
    idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true} else 0)
    with hideal
  set ideal' := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if Admissible θ₀.2.1 θ₀.2.2 coins K ∧ ¬ IntermediateCollision θ₀.2.2 coins then
      idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
    else 0) with hideal'
  set ic := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if IntermediateCollision θ₀.2.2 coins then (1 : ℝ≥0∞) else 0) with hic
  have hsplit : ideal ≤ ideal' + ic := by
    rw [hideal, hideal', hic, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun coins _ ↦ ?_
    by_cases hadm : Admissible θ₀.2.1 θ₀.2.2 coins K
    · by_cases hcol : IntermediateCollision θ₀.2.2 coins
      · rw [ite_eq_left hadm, ite_eq_left hcol]
        exact (idealLaw_apply_le_one A _ _ _ _ _).trans le_add_self
      · rw [ite_eq_left hadm, ite_eq_left ⟨hadm, hcol⟩]
        exact le_self_add
    · rw [ite_eq_right hadm]
      exact zero_le
  have hcount : ic ≤ D * i := by
    rw [hD, mul_assoc]
    exact sum_sum_intermediateCollision_le_of hi
  set cst := (s + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + n)) +
    ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + c) with hcst
  calc ideal / D + cst
      ≤ (ideal' + D * i) / D + cst :=
        add_le_add (ENNReal.div_le_div_right (hsplit.trans (add_le_add le_rfl hcount)) _) le_rfl
    _ = ideal' / D + (cst + i) := by
        rw [ENNReal.add_div, ENNReal.mul_div_right_comm, ENNReal.div_self hD0 hDtop, one_mul,
          add_assoc, add_comm i cst]

open scoped Classical in
/-- **The hiding step's bound with the intermediate collisions counted, under the parameter
admits**: `rpow_inv_two_avg_gameLaw_le_ideal_intermediate` at the rates of
`rpow_inv_two_avg_gameLaw_le_ideal_counted` and the intermediate rate `2^-56`. -/
theorem rpow_inv_two_avg_gameLaw_le_ideal_intermediate_counted {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins,
          (if Admissible θ₀.2.1 θ₀.2.2 coins K ∧ ¬ IntermediateCollision θ₀.2.2 coins then
            idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        (((((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
          ((2 : ℝ≥0∞) ^ 56)⁻¹)) +
          ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
            ((K + 1) * ((2 : ℝ≥0∞) ^ 336)⁻¹ + ((2 : ℝ≥0∞) ^ 55)⁻¹))) +
          ((2 : ℝ≥0∞) ^ 56)⁻¹)) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_avg_gameLaw_le_ideal_intermediate A K separationRate_le nonHead_le
    (cellsRate_le K) intermediateRate_le hsign hN

end SufCma

end leanSphincs.Quantum
