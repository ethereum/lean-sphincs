module

public import Quantum.FlipNumbers
public import Quantum.FlipGoodFraction
public import Quantum.LogHitSplit
public import Quantum.IdealSplit

@[expose] public section

/-!
# The ideal laws at the good coins, up to the other cases of a win

Slices S4 and S5 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e)), the chain of
`quantum-security/OPEN-DECISIONS.md` §2. The average hybrid keeps the ideal laws only at the
admissible coins without an intermediate collision and with an ideal history of distinct cells
(`rpow_inv_two_avg_gameLaw_le_ideal_flipGood`). At such coins the ideal law of a win is split
at `H` (`idealLaw_true_le`), the mass of a win outside `H` into a bad read log, `OffPath` and the
other cases (`winFreeMass_le_split`), and the first three are bounded summed over the coins:
`H` at `2^-117` (`sum_hiddenTraceMass_le_numeric`), `OffPath` at `2^-719`
(`sum_offPathMass_le_numeric`) and a bad read log at Keccak sizes
(`sum_logBadMass_le_of_flipGood_numeric`), per coin assignment.

* `otherCaseMass`: the mass of the other cases of a win (the canonical opening and the paired
  WOTS+C cases without a log hit), an event of the outcome.
* `sum_idealLaw_le_of_flipGood`, `sum_idealLaw_flipGood_le`: for a fixed permutation with
  `GoodPermutation π 18` and a fixed seed, the ideal laws of a win over good coins add up to at
  most the masses of the other cases plus `(queryCalls / 2^70 + 2^(2k) / 2^207)² + 2^-495 +
  2^-719 + 2^-117` per coin assignment.
* `card_not_goodPermutation_le`, `sum_not_goodPermutation_le`: the decomposed tables with a bad
  permutation are at most `2^-771` of them (`prob_not_goodPermutation_keccak`).
* `SufCma.sum_sum_idealLaw_flipGood_le`: summed over the decomposed tables, the ideal laws at
  the good coins are at most the masses of the other cases plus `idealTermRate` (the terms above
  and `2^-771`) per table and coin assignment.
* **The average hybrid up to the other cases** (`SufCma.rpow_inv_two_avg_gameLaw_le_otherCase`):
  the average game law over the honest tables is bounded as in
  `rpow_inv_two_avg_gameLaw_le_ideal_flipGood`, with the ideal term replaced by the average mass
  of the other cases plus `idealTermRate`.

**Status.** The other cases are not bounded here; their average mass is the one term left of the
ideal laws. The hypotheses on the game (the call counts, the measurability of `LogBad`,
`0 < keptHeight topLayer`) are not discharged here. No security theorem is proved.
-/

open IPFunctor Finset
open scoped ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

/-- A sum of a function at the points of a predicate is bounded by any bound on its sums over the
sets of points of a weaker predicate. -/
theorem sum_ite_le_of_imp {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    (f : α → ℝ≥0∞) (hPQ : ∀ a, P a → Q a) (B : ℝ≥0∞)
    (h : ∀ G : Finset α, (∀ a ∈ G, Q a) → ∑ a ∈ G, f a ≤ B) :
    ∑ a, (if P a then f a else 0) ≤ B := by
  rw [← sum_filter]
  exact h _ fun a ha ↦ hPQ a (mem_filter.1 ha).2

/-- **The bad permutations, as a count in `ℝ≥0∞`**: at most `2^-771` of the permutations of
the sponge state fail `GoodPermutation π 18`. -/
theorem card_not_goodPermutation_le :
    (#(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π 18) : ℝ≥0∞) ≤
      ((2 : ℝ≥0∞) ^ 771)⁻¹ * Fintype.card (Equiv.Perm SpongeState) := by
  have h := prob_not_goodPermutation_keccak (Rate := RateBits) (Capacity := CapacityBits)
    card_rateBits card_capacityBits
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm SpongeState) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos, one_div] at h
  calc (#(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π 18) : ℝ≥0∞)
      = ENNReal.ofReal
          (#(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π 18) : ℝ) :=
        (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ 771)⁻¹ * Fintype.card (Equiv.Perm SpongeState)) :=
        ENNReal.ofReal_le_ofReal h
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

/-- **The decomposed tables with a bad permutation** are at most `2^-771` of them. -/
theorem sum_not_goodPermutation_le :
    ∑ θ₀ : DecomposedTable, (if ¬ GoodPermutation θ₀.2.1 18 then 1 else 0 : ℝ≥0∞) ≤
      ((2 : ℝ≥0∞) ^ 771)⁻¹ * Fintype.card DecomposedTable := by
  have hsum : ∑ θ₀ : DecomposedTable, (if ¬ GoodPermutation θ₀.2.1 18 then 1 else 0 : ℝ≥0∞) =
      Fintype.card (SpongeKeys RateBits CapacityBits) *
        ((#(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π 18) : ℝ≥0∞) *
          Fintype.card MasterSeed) := by
    have hg : ∀ g : Equiv.Perm SpongeState → ℝ≥0∞, ∑ θ₀ : DecomposedTable, g θ₀.2.1 =
        Fintype.card (SpongeKeys RateBits CapacityBits) *
          ((∑ π, g π) * Fintype.card MasterSeed) := by
      intro g
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine congrArg ((Fintype.card (SpongeKeys RateBits CapacityBits) : ℝ≥0∞) * ·) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [hg fun π ↦ if ¬ GoodPermutation π 18 then 1 else 0, sum_boole]
  rw [hsum]
  calc (Fintype.card (SpongeKeys RateBits CapacityBits) : ℝ≥0∞) *
        ((#(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π 18) : ℝ≥0∞) *
          Fintype.card MasterSeed)
      ≤ Fintype.card (SpongeKeys RateBits CapacityBits) *
        (((2 : ℝ≥0∞) ^ 771)⁻¹ * Fintype.card (Equiv.Perm SpongeState) *
          Fintype.card MasterSeed) := by
        gcongr
        exact card_not_goodPermutation_le
    _ = _ := by
        simp only [DecomposedTable, Fintype.card_prod, Nat.cast_mul]
        ring

variable [Params] (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)

/-- **The mass of the other cases of a win**: the canonical opening or a paired WOTS+C case
without a log hit, at the final states of the ideal game. -/
noncomputable def otherCaseMass (coins : Coins) : ℝ≥0∞ :=
  finalMass (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
    (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
    (fun p ↦ {_a | OtherCase π seed coins p.2.2})

open scoped Classical in
/-- **The ideal laws over good coins, up to the other cases**: over any set of coins good for the
flip count, for a permutation with `GoodPermutation π 18`, and the query, program and classical
calls of the game together below `2^k`, `k ≤ 120`, the ideal laws of a win add up to at most the
masses of the other cases plus `(queryCalls / 2^70 + 2^(2k) / 2^207)² + 2^-495 + 2^-719 + 2^-117`
per coin assignment. -/
theorem sum_idealLaw_le_of_flipGood [MeasurableSpace OutcomeValue]
    (hb : 0 < keptHeight topLayer)
    (hmeas : ∀ coins, MeasurableSet {o | LogBad π seed coins o})
    (hπ : GoodPermutation π 18) {k queryCalls programCalls classicalCalls : ℕ} (hk : k ≤ 120)
    (hsize : queryCalls + programCalls + classicalCalls + 1 ≤ 2 ^ k)
    (hxq : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (hxK : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) classicalCalls)
    (G : Finset Coins) (hgood : ∀ coins ∈ G, FlipGood π seed coins) :
    ∑ coins ∈ G, idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) {true} ≤
      ∑ coins, otherCaseMass π seed A coins +
        Fintype.card Coins * ((queryCalls * ((2 : ℝ≥0∞) ^ 70)⁻¹ +
          (2 : ℝ≥0∞) ^ (2 * k) * ((2 : ℝ≥0∞) ^ 207)⁻¹) ^ 2 + ((2 : ℝ≥0∞) ^ 495)⁻¹ +
          ((2 : ℝ≥0∞) ^ 719)⁻¹ + ((2 : ℝ≥0∞) ^ 117)⁻¹) := by
  calc ∑ coins ∈ G, idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) {true}
      ≤ ∑ coins ∈ G, (finalMass (purifiedHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
            (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
            (logBadSet π seed coins) + offPathMass π seed A coins +
          otherCaseMass π seed A coins + hiddenTraceMass π seed A coins) := by
        refine sum_le_sum fun coins hc ↦ (idealLaw_true_le π seed A coins).trans ?_
        exact add_le_add (winFreeMass_le_split π seed A hb (hgood coins hc).1
          (hgood coins hc).2.1) le_rfl
    _ = ∑ coins ∈ G, finalMass (purifiedHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
            (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
            (logBadSet π seed coins) + ∑ coins ∈ G, offPathMass π seed A coins +
          ∑ coins ∈ G, otherCaseMass π seed A coins +
          ∑ coins ∈ G, hiddenTraceMass π seed A coins := by
        simp only [sum_add_distrib]
    _ ≤ Fintype.card Coins * ((queryCalls * ((2 : ℝ≥0∞) ^ 70)⁻¹ +
          (2 : ℝ≥0∞) ^ (2 * k) * ((2 : ℝ≥0∞) ^ 207)⁻¹) ^ 2 + ((2 : ℝ≥0∞) ^ 495)⁻¹) +
          ((2 : ℝ≥0∞) ^ 719)⁻¹ * Fintype.card Coins + ∑ coins, otherCaseMass π seed A coins +
          ((2 : ℝ≥0∞) ^ 117)⁻¹ * Fintype.card Coins := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact sum_logBadMass_le_of_flipGood_numeric π seed A hmeas hπ hk hsize hxq hxP hxK G
            hgood
        · exact (sum_le_sum_of_subset (f := offPathMass π seed A) (subset_univ G)).trans
            (sum_offPathMass_le_numeric π seed A)
        · exact sum_le_sum_of_subset (f := otherCaseMass π seed A) (subset_univ G)
        · exact (sum_le_sum_of_subset (f := hiddenTraceMass π seed A) (subset_univ G)).trans
            (sum_hiddenTraceMass_le_numeric π seed A)
    _ = _ := by ring

open scoped Classical in
/-- **The ideal laws at the good coins, up to the other cases**: as
`sum_idealLaw_le_of_flipGood` at the coins the average hybrid keeps
(`rpow_inv_two_avg_gameLaw_le_ideal_flipGood`): admissible, without an intermediate collision
and with an ideal history of distinct cells. -/
theorem sum_idealLaw_flipGood_le [MeasurableSpace OutcomeValue] (K : ℕ)
    (hb : 0 < keptHeight topLayer)
    (hmeas : ∀ coins, MeasurableSet {o | LogBad π seed coins o})
    (hπ : GoodPermutation π 18) {k queryCalls programCalls classicalCalls : ℕ} (hk : k ≤ 120)
    (hsize : queryCalls + programCalls + classicalCalls + 1 ≤ 2 ^ k)
    (hxq : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (hxK : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) classicalCalls) :
    ∑ coins, (if Admissible π seed coins K ∧ ¬ IntermediateCollision seed coins ∧
        (History.cells (idealHistory π seed coins)).Nodup then
      idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) {true} else 0) ≤
      ∑ coins, otherCaseMass π seed A coins +
        Fintype.card Coins * ((queryCalls * ((2 : ℝ≥0∞) ^ 70)⁻¹ +
          (2 : ℝ≥0∞) ^ (2 * k) * ((2 : ℝ≥0∞) ^ 207)⁻¹) ^ 2 + ((2 : ℝ≥0∞) ^ 495)⁻¹ +
          ((2 : ℝ≥0∞) ^ 719)⁻¹ + ((2 : ℝ≥0∞) ^ 117)⁻¹) := by
  exact sum_ite_le_of_imp _ (FlipGood π seed) _ (fun _ h ↦ flipGood_of_admissible h.1 h.2.1 h.2.2)
    _ (sum_idealLaw_le_of_flipGood π seed A hb hmeas hπ hk hsize hxq hxP hxK)

/-! ## The average hybrid up to the other cases -/

/-- **The rate of the other terms of the ideal laws**: the bad read log at Keccak sizes, the read
error, `OffPath`, `H` and the bad permutations. -/
noncomputable def idealTermRate (queryCalls k : ℕ) : ℝ≥0∞ :=
  (queryCalls * ((2 : ℝ≥0∞) ^ 70)⁻¹ + (2 : ℝ≥0∞) ^ (2 * k) * ((2 : ℝ≥0∞) ^ 207)⁻¹) ^ 2 +
    ((2 : ℝ≥0∞) ^ 495)⁻¹ + ((2 : ℝ≥0∞) ^ 719)⁻¹ + ((2 : ℝ≥0∞) ^ 117)⁻¹ +
    ((2 : ℝ≥0∞) ^ 771)⁻¹

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- **The ideal laws at the good coins, averaged over the decomposed tables**: at most the
average mass of the other cases of a win plus `idealTermRate`. -/
theorem sum_sum_idealLaw_flipGood_le [MeasurableSpace OutcomeValue]
    (hb : 0 < keptHeight topLayer)
    (hmeas : ∀ π seed coins, MeasurableSet {o | LogBad π seed coins o})
    {k queryCalls programCalls classicalCalls : ℕ} (hk : k ≤ 120)
    (hsize : queryCalls + programCalls + classicalCalls + 1 ≤ 2 ^ k)
    (hxq : ∀ π seed coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : ∀ π seed coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (hxK : ∀ π seed coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) classicalCalls) :
    (∑ θ₀ : DecomposedTable, ∑ coins,
        (if Admissible θ₀.2.1 θ₀.2.2 coins K ∧ ¬ IntermediateCollision θ₀.2.2 coins ∧
            (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
        else 0)) ≤
      ∑ θ₀ : DecomposedTable, ∑ coins, otherCaseMass θ₀.2.1 θ₀.2.2 A coins +
        Fintype.card DecomposedTable * Fintype.card Coins * idealTermRate queryCalls k := by
  set X : ℝ≥0∞ := (queryCalls * ((2 : ℝ≥0∞) ^ 70)⁻¹ +
    (2 : ℝ≥0∞) ^ (2 * k) * ((2 : ℝ≥0∞) ^ 207)⁻¹) ^ 2 + ((2 : ℝ≥0∞) ^ 495)⁻¹ +
    ((2 : ℝ≥0∞) ^ 719)⁻¹ + ((2 : ℝ≥0∞) ^ 117)⁻¹ with hX
  have hper : ∀ θ₀ : DecomposedTable, ∑ coins,
      (if Admissible θ₀.2.1 θ₀.2.2 coins K ∧ ¬ IntermediateCollision θ₀.2.2 coins ∧
          (History.cells (idealHistory θ₀.2.1 θ₀.2.2 coins)).Nodup then
        idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
      else 0) ≤
      ∑ coins, otherCaseMass θ₀.2.1 θ₀.2.2 A coins + Fintype.card Coins * X +
        Fintype.card Coins * (if ¬ GoodPermutation θ₀.2.1 18 then 1 else 0) := by
    intro θ₀
    by_cases hπ : GoodPermutation θ₀.2.1 18
    · rw [ite_eq_right (not_not_intro hπ), mul_zero, add_zero]
      exact sum_idealLaw_flipGood_le θ₀.2.1 θ₀.2.2 A K hb (hmeas θ₀.2.1 θ₀.2.2) hπ hk hsize
        (hxq θ₀.2.1 θ₀.2.2) (hxP θ₀.2.1 θ₀.2.2) (hxK θ₀.2.1 θ₀.2.2)
    · rw [ite_eq_left hπ, mul_one]
      refine le_add_left ?_
      calc _ ≤ ∑ _coins : Coins, (1 : ℝ≥0∞) := sum_le_sum fun coins _ ↦ by
            split_ifs
            · exact idealLaw_apply_le_one A _ _ _ _ _
            · exact zero_le_one
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  refine (sum_le_sum fun θ₀ _ ↦ hper θ₀).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have hbad := sum_not_goodPermutation_le
  calc ∑ θ₀ : DecomposedTable, ∑ coins, otherCaseMass θ₀.2.1 θ₀.2.2 A coins +
        Fintype.card DecomposedTable * (Fintype.card Coins * X) +
        Fintype.card Coins * ∑ θ₀ : DecomposedTable,
          (if ¬ GoodPermutation θ₀.2.1 18 then 1 else 0 : ℝ≥0∞)
      ≤ ∑ θ₀ : DecomposedTable, ∑ coins, otherCaseMass θ₀.2.1 θ₀.2.2 A coins +
        Fintype.card DecomposedTable * (Fintype.card Coins * X) +
        Fintype.card Coins * (((2 : ℝ≥0∞) ^ 771)⁻¹ * Fintype.card DecomposedTable) := by
        gcongr
    _ = _ := by
        rw [idealTermRate]
        ring

open scoped Classical in
/-- **The average hybrid up to the other cases of a win**: the average game law over the honest
tables is bounded as in `rpow_inv_two_avg_gameLaw_le_ideal_flipGood`, with the ideal laws
replaced by the average mass of the other cases of a win (the canonical opening and the paired
WOTS+C cases) plus `idealTermRate`: the bad read log at Keccak sizes, the read error, `OffPath`,
`H` and the bad permutations. -/
theorem rpow_inv_two_avg_gameLaw_le_otherCase [MeasurableSpace OutcomeValue] {s n c i c' : ℝ≥0∞}
    (hs : separationRate ≤ s) (hn : nonHeadRate ≤ n) (hc : cellsRate K ≤ c)
    (hi : intermediateRate ≤ i) (hc' : cellsRate K ≤ c') {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N)
    (hb : 0 < keptHeight topLayer)
    (hmeas : ∀ π seed coins, MeasurableSet {o | LogBad π seed coins o})
    {k queryCalls programCalls classicalCalls : ℕ} (hk : k ≤ 120)
    (hsize : queryCalls + programCalls + classicalCalls + 1 ≤ 2 ^ k)
    (hxq : ∀ π seed coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : ∀ π seed coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (hxK : ∀ π seed coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) classicalCalls) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins, otherCaseMass θ₀.2.1 θ₀.2.2 A coins) /
          (Fintype.card DecomposedTable * Fintype.card Coins) + idealTermRate queryCalls k +
        ((((s + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + n)) +
          ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ + c)) + i) + c')) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_avg_gameLaw_le_ideal_flipGood A K hs hn hc hi hc' hsign hN).trans
    (add_le_add (ENNReal.rpow_le_rpow (add_le_add ?_ le_rfl) (by norm_num)) le_rfl)
  have hD0 : (Fintype.card DecomposedTable * Fintype.card Coins : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hDtop : (Fintype.card DecomposedTable * Fintype.card Coins : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  refine ENNReal.div_le_of_le_mul ?_
  rw [add_mul, ENNReal.div_mul_cancel hD0 hDtop, mul_comm (idealTermRate queryCalls k)]
  exact sum_sum_idealLaw_flipGood_le A K hb hmeas hk hsize hxq hxP hxK

end SufCma

end leanSphincs.Quantum

end
