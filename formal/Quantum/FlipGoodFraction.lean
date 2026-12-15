module

public import Quantum.FlipAssembly
public import Quantum.IntermediateFraction

@[expose] public section

/-!
# The ideal laws at the good coins of the flip count

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the program calls of the event bound
(`quantum-security/OPEN-DECISIONS.md` §2). The average hybrid keeps the ideal laws at the
admissible coins without an intermediate collision
(`rpow_inv_two_avg_gameLaw_le_ideal_intermediate`). The bound on the program flips
(`sum_logBadMass_le_of_flipGood`) needs, besides the non-head condition and no intermediate hit,
an ideal history of distinct cells (`FlipGood`). The coins with distinct indices and good fibres
whose ideal history repeats a cell are counted at the cells rate (`fraction_not_cellsNodup_le`),
so they are peeled off once more.

* `flipGood_of_admissible`: admissible coins without an intermediate collision and with distinct
  cells are good for the flip count.
* `rpow_inv_two_avg_gameLaw_le_ideal_flipGood`: the average hybrid with the ideal laws kept only
  at such coins, plus any bound on the cells rate.

**Status.** No security theorem is proved here.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-- **Admissible coins without an intermediate collision and with distinct cells are good for
the flip count.** -/
theorem flipGood_of_admissible {π : Equiv.Perm SpongeState} {seed : MasterSeed} {coins : Coins}
    {K : ℕ} (hadm : Admissible π seed coins K) (hic : ¬ IntermediateCollision seed coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup) : FlipGood π seed coins :=
  ⟨hadm.2.2.2, hnodup, fun h ↦ hic (intermediateCollision_of_intermediateHit h)⟩

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- **The average hybrid with the ideal laws at the good coins of the flip count**: as
`rpow_inv_two_avg_gameLaw_le_ideal_intermediate`, with the ideal laws kept only at the
admissible coins without an intermediate collision and with an ideal history of distinct cells,
plus any bound `c'` on the cells rate. -/
theorem rpow_inv_two_avg_gameLaw_le_ideal_flipGood {s n c i c' : ℝ≥0∞}
    (hs : separationRate ≤ s) (hn : nonHeadRate ≤ n) (hc : cellsRate K ≤ c)
    (hi : intermediateRate ≤ i) (hc' : cellsRate K ≤ c') {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins,
          (if Admissible θ₀.2.1 θ₀.2.2 coins K ∧ ¬ IntermediateCollision θ₀.2.2 coins ∧
              (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup then
            idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        ((((s + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + n)) +
          ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + c)) + i) + c')) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_avg_gameLaw_le_ideal_intermediate A K hs hn hc hi hsign hN).trans
    (add_le_add (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl)
  set D : ℝ≥0∞ := Fintype.card DecomposedTable * Fintype.card Coins with hD
  have hD0 : D ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hDtop : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  set ideal := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if Admissible θ₀.2.1 θ₀.2.2 coins K ∧ ¬ IntermediateCollision θ₀.2.2 coins then
      idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
    else 0) with hideal
  set ideal' := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if Admissible θ₀.2.1 θ₀.2.2 coins K ∧ ¬ IntermediateCollision θ₀.2.2 coins ∧
        (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup then
      idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
    else 0) with hideal'
  set nc := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if IndicesNodup θ₀.2.2 coins ∧ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K ∧
        ¬ (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup then (1 : ℝ≥0∞) else 0)
    with hnc
  have hsplit : ideal ≤ ideal' + nc := by
    rw [hideal, hideal', hnc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun coins _ ↦ ?_
    by_cases hgood : Admissible θ₀.2.1 θ₀.2.2 coins K ∧ ¬ IntermediateCollision θ₀.2.2 coins
    · by_cases hcells : (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup
      · rw [ite_eq_left hgood, ite_eq_left ⟨hgood.1, hgood.2, hcells⟩]
        exact le_self_add
      · rw [ite_eq_left hgood, ite_eq_right fun h ↦ hcells h.2.2,
          ite_eq_left ⟨hgood.1.2.1, hgood.1.2.2.1, hcells⟩, zero_add]
        exact idealLaw_apply_le_one A _ _ _ _ _
    · rw [ite_eq_right hgood]
      exact zero_le
  have hcount : nc ≤ D * c' := by
    rw [hD, mul_assoc]
    exact sum_sum_not_cellsNodup_le_of K hc'
  set cst := ((s + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + n)) +
    ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + c)) + i with hcst
  calc ideal / D + cst
      ≤ (ideal' + D * c') / D + cst :=
        add_le_add (ENNReal.div_le_div_right (hsplit.trans (add_le_add le_rfl hcount)) _) le_rfl
    _ = ideal' / D + (cst + c') := by
        rw [ENNReal.add_div, ENNReal.mul_div_right_comm, ENNReal.div_self hD0 hDtop, one_mul,
          add_assoc, add_comm c' cst]

end SufCma

end leanSphincs.Quantum

end
