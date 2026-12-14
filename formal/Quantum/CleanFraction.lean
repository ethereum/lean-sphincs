module

public import Quantum.CleanCoins
public import Quantum.RateCollisions
public import Quantum.AdmissibleFraction

@[expose] public section

/-!
# The coins that are not clean

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)). The hybrid with the counted
parts of the admissibility condition peeled off (`rpow_inv_two_avg_gameLaw_le_of_rates`,
`Quantum/AdmissibleFraction.lean`) keeps the laws at the coins that are not clean or without
distinct indices. This file counts them, up to the two structural conditions of
`Quantum/CleanCoins.lean`.

By the bridge `clean_of_cellsNodup`, coins with distinct indices, sequential occurrences and an
ideal history with distinct cells are clean. So the coins that are not clean or without distinct
indices are among

* the coins without distinct indices or without sequential occurrences (kept as a law term:
  `ite_clean_le`),
* the coins failing the fibre condition (`sum_sum_not_goodHonestFibers_le`, a second time), and
* the coins with distinct indices and good fibres whose ideal history repeats a cell
  (`fraction_not_cellsNodup_le` of `Quantum/RateCollisions.lean`, summed over the decomposed
  tables: `sum_sum_not_cellsNodup_le_of`, at the rate `cellsRate`).

**`rpow_inv_two_avg_gameLaw_le_of_cells`** is the hybrid with that split, at any bounds on the
three rates. **`rpow_inv_two_avg_gameLaw_le_of_structure`** drops the structural law term under
the hypothesis that the honest calls have distinct indices and sequential occurrences under
every choice of coins: then the only law term left is the ideal one, and the bad set of the
hiding step is counted completely. That hypothesis is a deterministic property of the signer
(every address is computed with one payload, the SHAKE inputs are read at one length, the
counter search tries `0, 1, 2, …`); it is not proved here.

Status: no security theorem is proved here.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

/-! ## The repeated cells summed over the decomposed tables -/

/-- **The rate of the coins with distinct indices and good fibres whose ideal history repeats a
cell**, as an expression in the honest rounds (`fraction_not_cellsNodup_le`):
`honestRoundBound² (K + 1) / 2^capacityBits + (2 honestRoundBound² + honestRoundBound +
honestRoundBound · 2^(rateBits - 8 · hashBytes)) / 2^rateBits`. -/
noncomputable def cellsRate : ℝ≥0∞ :=
  (honestRoundBound ^ 2 * (K + 1) : ℕ) * ((2 : ℝ≥0∞) ^ capacityBits)⁻¹ +
    ((2 * honestRoundBound ^ 2 + honestRoundBound +
      honestRoundBound * 2 ^ (rateBits - 8 * hashBytes) : ℕ) * ((2 : ℝ≥0∞) ^ rateBits)⁻¹)

/-- Under the parameter admits the cells rate is at most `(K + 1) 2^-336 + 2^-55`. -/
theorem cellsRate_le : cellsRate K ≤ (K + 1) * ((2 : ℝ≥0∞) ^ 336)⁻¹ + ((2 : ℝ≥0∞) ^ 55)⁻¹ :=
  cellsNodup_terms_le K

open scoped Classical in
/-- The coins with distinct indices and good fibres whose ideal history repeats a cell, summed
over the decomposed tables: at most a `c` fraction of the pairs for any bound `c` on the cells
rate. -/
theorem sum_sum_not_cellsNodup_le_of {c : ℝ≥0∞} (hc : cellsRate K ≤ c) :
    ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if IndicesNodup θ₀.2.2 coins ∧ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K ∧
          ¬ (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup then (1 : ℝ≥0∞) else 0) ≤
      Fintype.card DecomposedTable * (Fintype.card Coins * c) := by
  calc ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
        (if IndicesNodup θ₀.2.2 coins ∧ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K ∧
          ¬ (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _θ₀ : DecomposedTable, (Fintype.card Coins * c) := by
        refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
        rw [Finset.sum_boole]
        exact (fraction_not_cellsNodup_le θ₀.2.1 θ₀.2.2 K).trans (mul_le_mul' le_rfl hc)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## The hybrid with the coins that are not clean counted -/

open scoped Classical in
/-- Pointwise: a law at coins that are not clean or without distinct indices is at most the law
at coins without distinct indices or without sequential occurrences, plus the indicators of the
fibre condition and of a repeated cell (`clean_of_cellsNodup`). -/
theorem ite_clean_le (θ₀ : DecomposedTable) (coins : Coins) :
    (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins then 0 else
        tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) ≤
      (if IndicesNodup θ₀.2.2 coins ∧ OccurrencesSequential θ₀.2.2 coins then 0 else
          tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ((if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0) +
        (if IndicesNodup θ₀.2.2 coins ∧ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K ∧
            ¬ (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup then (1 : ℝ≥0∞)
          else 0)) := by
  by_cases hclean : Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins
  · rw [ite_eq_left hclean]
    exact zero_le
  rw [ite_eq_right hclean]
  by_cases hstr : IndicesNodup θ₀.2.2 coins ∧ OccurrencesSequential θ₀.2.2 coins
  · refine (tableLaw_apply_le_one A _ _).trans (le_add_left ?_)
    by_cases hfib : GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K
    · have hcells : ¬ (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup := fun h ↦
        hclean ⟨clean_of_cellsNodup θ₀.2.1 θ₀.2.2 coins h hstr.1 hstr.2, hstr.1⟩
      have hone : (if IndicesNodup θ₀.2.2 coins ∧ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K ∧
          ¬ (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup then (1 : ℝ≥0∞)
          else 0) = 1 := ite_eq_left ⟨hstr.1, hfib, hcells⟩
      exact le_add_left hone.symm.le
    · have hone : (if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0) = 1 :=
        ite_eq_left hfib
      exact le_add_right hone.symm.le
  · rw [ite_eq_right hstr]
    exact le_add_right le_rfl

open scoped Classical in
/-- **The average hybrid with the coins that are not clean counted, at any bounds `s`, `n` and
`c` on the separation, non-head and cells rates**: the average game law is at most the square
root of the average, over the decomposed tables and the coins, of the laws at the coins without
distinct indices or without sequential occurrences, plus the ideal laws of the admissible coins,
plus `s + F + n + F + c` (`F = 2^1177 · 2^(-575 (K + 1))` the fibre rate, counted once for the
admissibility condition and once for the clean coins), plus the counted term of
`Quantum/HybridAverage.lean`. -/
theorem rpow_inv_two_avg_gameLaw_le_of_cells {s n c : ℝ≥0∞} (hs : separationRate ≤ s)
    (hn : nonHeadRate ≤ n) (hc : cellsRate K ≤ c) {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins,
          (if IndicesNodup θ₀.2.2 coins ∧ OccurrencesSequential θ₀.2.2 coins then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        ((s + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + n)) +
          ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + c))) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_avg_gameLaw_le_of_rates A K hs hn hsign hN).trans
    (add_le_add (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl)
  set D : ℝ≥0∞ := Fintype.card DecomposedTable * Fintype.card Coins with hD
  have hD0 : D ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hDtop : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  set F : ℝ≥0∞ := (2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ with hF
  set bad := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins then 0 else
      tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) with hbad
  set str := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if IndicesNodup θ₀.2.2 coins ∧ OccurrencesSequential θ₀.2.2 coins then 0 else
      tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) with hstr
  set ideal := ∑ θ₀ : DecomposedTable, ∑ coins : Coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
    idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true} else 0)
    with hideal
  set fib := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if ¬ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K then (1 : ℝ≥0∞) else 0) with hfib
  set cells := ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
    (if IndicesNodup θ₀.2.2 coins ∧ GoodHonestFibers θ₀.2.1 θ₀.2.2 coins K ∧
        ¬ (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup then (1 : ℝ≥0∞) else 0)
    with hcells
  have hsplit : bad ≤ str + (fib + cells) := by
    rw [hbad, hstr, hfib, hcells, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ₀ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun coins _ ↦ ite_clean_le A K θ₀ coins
  have hcount : fib + cells ≤ D * (F + c) := by
    rw [hD, mul_add, mul_assoc, mul_assoc]
    exact add_le_add (sum_sum_not_goodHonestFibers_le K) (sum_sum_not_cellsNodup_le_of K hc)
  set cst := s + (F + n) with hcst
  calc (bad + ideal) / D + cst
      ≤ (str + ideal + D * (F + c)) / D + cst := by
        refine add_le_add (ENNReal.div_le_div_right ?_ _) le_rfl
        calc bad + ideal ≤ str + (fib + cells) + ideal := add_le_add hsplit le_rfl
          _ = str + ideal + (fib + cells) := by ring
          _ ≤ _ := add_le_add le_rfl hcount
    _ = (str + ideal) / D + (cst + (F + c)) := by
        rw [ENNReal.add_div, ENNReal.mul_div_right_comm, ENNReal.div_self hD0 hDtop, one_mul,
          add_assoc, add_comm (F + c) cst]

open scoped Classical in
/-- **The average hybrid with the bad set counted, under the structural hypothesis** that the
honest calls have distinct indices and sequential occurrences under every choice of coins: the
average game law is at most the square root of the average ideal law of the admissible coins,
plus `s + F + n + F + c`, plus the counted term of `Quantum/HybridAverage.lean`. -/
theorem rpow_inv_two_avg_gameLaw_le_of_structure {s n c : ℝ≥0∞} (hs : separationRate ≤ s)
    (hn : nonHeadRate ≤ n) (hc : cellsRate K ≤ c)
    (hstruct : ∀ (seed : MasterSeed) (coins : Coins),
      IndicesNodup seed coins ∧ OccurrencesSequential seed coins) {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        ((s + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + n)) +
          ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + c))) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) := by
  have hzero : ∑ θ₀ : DecomposedTable, ∑ coins : Coins,
      (if IndicesNodup θ₀.2.2 coins ∧ OccurrencesSequential θ₀.2.2 coins then 0 else
        tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) = 0 :=
    Finset.sum_eq_zero fun θ₀ _ ↦ Finset.sum_eq_zero fun coins _ ↦
      ite_eq_left (hstruct θ₀.2.2 coins)
  refine (rpow_inv_two_avg_gameLaw_le_of_cells A K hs hn hc hsign hN).trans_eq ?_
  rw [hzero, zero_add]

open scoped Classical in
/-- **The hiding step's bad set under the parameter admits**, under the structural hypothesis:
`rpow_inv_two_avg_gameLaw_le_of_structure` at the separation rate `2^-55`, the non-head rate
`2^-56` and the cells rate `(K + 1) 2^-336 + 2^-55`. -/
theorem rpow_inv_two_avg_gameLaw_le_of_structure_counted
    (hstruct : ∀ (seed : MasterSeed) (coins : Coins),
      IndicesNodup seed coins ∧ OccurrencesSequential seed coins) {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        ((((2 : ℝ≥0∞) ^ 55)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
          ((2 : ℝ≥0∞) ^ 56)⁻¹)) +
          ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
            ((K + 1) * ((2 : ℝ≥0∞) ^ 336)⁻¹ + ((2 : ℝ≥0∞) ^ 55)⁻¹)))) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_avg_gameLaw_le_of_structure A K separationRate_le nonHead_le (cellsRate_le K)
    hstruct hsign hN

end SufCma

end leanSphincs.Quantum

end
