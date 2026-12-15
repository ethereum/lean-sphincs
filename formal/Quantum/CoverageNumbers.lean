module

public import Quantum.CoverageEvent
public import Quantum.FlipNumbers

@[expose] public section

/-!
# The coverage event in numbers

Slice S5 of `quantum-security/qrpm-design.md` (§3.5, the event `CoverageHit`), step 2 of route
(a) of `quantum-security/OPEN-DECISIONS.md` §2, "The other cases of a win": the bound of
`eventWeight_coverBad_le` in terms of the price of the covered set, and its mean over the walk
coins.

* `natCast_coveredRates_div_card`: the covered rates are the price of the disclosures times all
  rates (the first `256` bits of a rate are uniform, and so is the landing of a hash output).
* `preimageRateBound_cover_le`: at Keccak sizes, the fresh-cell rate of `CoverBad` is at most the
  price plus `2^-143`.
* `sum_sqrt_cover_le`: so the coverage weight of a program with `queryCalls` sponge and read
  calls is at most `8 queryCalls² (price + 2^-143)`.
* `walkCover` and `mean_ofReal_price_walkCover_le`: the covered set of the walk coins, and its
  mean price over the coins, at most the coverage probability of the pruning profile.

**Status.** Numbers only. The game with programmed walk digests and the reduction of a canonical
opening to `CoverBad` are later parts.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable [Params]

/-- **The covered rates are the price times all rates.** -/
theorem natCast_coveredRates_div_card (S : Disclosures Index FTree FLeaf) :
    (coveredRates S : ℚ) / Fintype.card RateBits = price S := by
  have hcount := card_filter_covered_outputLanding S
  have hcard := equalFibers_rateOutput.card_mul
  rw [coveredRates, equalFibers_rateOutput.card_filter_comp
    (fun first ↦ Covered S (outputLanding first)), ← hcard]
  have hh : (Fintype.card (BitVec hashOutputBits) : ℚ) = 2 ^ hashOutputBits := by
    rw [Fintype.card_bitVec]
    push_cast
    rfl
  push_cast
  rw [hcount, hh]
  have hsuffix : (0 : ℚ) < Fintype.card PrfSuffix := by exact_mod_cast Fintype.card_pos
  field_simp

theorem price_nonneg' (S : Disclosures Index FTree FLeaf) : 0 ≤ price S := by
  rw [price]
  positivity

/-- **The covered rates over all rates, as an extended real**: the price. -/
theorem coveredRates_div_card_eq (S : Disclosures Index FTree FLeaf) :
    (coveredRates S : ℝ≥0∞) / Fintype.card RateBits = ENNReal.ofReal (price S : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card RateBits := by exact_mod_cast Fintype.card_pos
  rw [← natCast_coveredRates_div_card, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- The fresh-cell rate at a fiber bound: the hash-value part plus the capacity parts, which at
Keccak sizes are at most `2^-144`. -/
theorem preimageRateBound_le_add_numeric {k size : ℕ} (hk : k ≤ 120) (hsize : size + 1 ≤ 2 ^ k)
    (fiberBound : ℕ) :
    preimageRateBound RateBits CapacityBits size 18 fiberBound ≤
      (fiberBound : ℝ≥0∞) / Fintype.card RateBits + ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
  have hcap : preimageRateBound RateBits CapacityBits size 18 fiberBound ≤
      max ((fiberBound : ℕ) / Fintype.card RateBits : ℝ≥0∞)
        (preimageRateBound RateBits CapacityBits size 18 (2 ^ 944)) :=
    max_le_max le_rfl (le_max_right _ _)
  refine hcap.trans (max_le (le_self_add) ?_)
  exact (preimageRateBound_le_numeric hk hsize).trans le_add_self

/-- **The fresh-cell rate of the coverage event at Keccak sizes**: at most the price of the
disclosures plus `2^-143`. -/
theorem preimageRateBound_cover_le {k size : ℕ} (hk : k ≤ 120) (hsize : size + 1 ≤ 2 ^ k)
    (S : Disclosures Index FTree FLeaf) :
    preimageRateBound RateBits CapacityBits size 18 (max (coveredRates S) 1) ≤
      ENNReal.ofReal (price S : ℝ) + ((2 : ℝ≥0∞) ^ 143)⁻¹ := by
  refine (preimageRateBound_le_add_numeric hk hsize _).trans ?_
  have hmax : ((max (coveredRates S) 1 : ℕ) : ℝ≥0∞) ≤ (coveredRates S : ℝ≥0∞) + 1 := by
    exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hrate : ((Fintype.card RateBits : ℝ≥0∞))⁻¹ ≤ ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
    rw [card_rateBits, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num)
      (by rw [show rateBits = 1088 from rfl]; norm_num))
  have htwo : ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 144)⁻¹ = ((2 : ℝ≥0∞) ^ 143)⁻¹ := by
    rw [← two_mul, pow_succ', ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  calc ((max (coveredRates S) 1 : ℕ) : ℝ≥0∞) / Fintype.card RateBits + ((2 : ℝ≥0∞) ^ 144)⁻¹
      ≤ ((coveredRates S : ℝ≥0∞) + 1) / Fintype.card RateBits + ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
        gcongr
    _ = (coveredRates S : ℝ≥0∞) / Fintype.card RateBits +
          ((Fintype.card RateBits : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0∞) ^ 144)⁻¹) := by
        rw [ENNReal.add_div, one_div, add_assoc]
    _ ≤ ENNReal.ofReal (price S : ℝ) + ((2 : ℝ≥0∞) ^ 143)⁻¹ := by
        rw [coveredRates_div_card_eq, ← htwo]
        gcongr

/-- **The coverage weight at Keccak sizes**: at most `8 queryCalls² (price + 2^-143)`. -/
theorem sum_sqrt_cover_le {k queryCalls programCalls : ℕ} (hk : k ≤ 120)
    (hsize : queryCalls + programCalls + 1 ≤ 2 ^ k) (S : Disclosures Index FTree FLeaf) :
    (∑ n ∈ Finset.range queryCalls, (8 * preimageRateBound RateBits CapacityBits
        (n + programCalls + 1) 18 (max (coveredRates S) 1)) ^ (2⁻¹ : ℝ)) ^ 2 ≤
      8 * (queryCalls : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (price S : ℝ) + ((2 : ℝ≥0∞) ^ 143)⁻¹) := by
  set x := 8 * (ENNReal.ofReal (price S : ℝ) + ((2 : ℝ≥0∞) ^ 143)⁻¹) with hx
  have hterm : ∀ n ∈ Finset.range queryCalls, (8 * preimageRateBound RateBits CapacityBits
      (n + programCalls + 1) 18 (max (coveredRates S) 1)) ^ (2⁻¹ : ℝ) ≤ x ^ (2⁻¹ : ℝ) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hn' : n + programCalls + 1 + 1 ≤ 2 ^ k := by omega
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [hx]
    gcongr
    exact preimageRateBound_cover_le hk hn' S
  calc (∑ n ∈ Finset.range queryCalls, (8 * preimageRateBound RateBits CapacityBits
        (n + programCalls + 1) 18 (max (coveredRates S) 1)) ^ (2⁻¹ : ℝ)) ^ 2
      ≤ (queryCalls * x ^ (2⁻¹ : ℝ)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (queryCalls : ℝ≥0∞) ^ 2 * x := by
        rw [mul_pow, ← ENNReal.rpow_natCast (x ^ (2⁻¹ : ℝ)), ← ENNReal.rpow_mul]
        norm_num
    _ = 8 * (queryCalls : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (price S : ℝ) + ((2 : ℝ≥0∞) ^ 143)⁻¹) := by
        rw [hx]
        ring

/-- **The covered set of the walk coins**: the kept landings of the attempts the coins program
for the signer's walks. -/
def walkCover (coins : Coins) : Disclosures Index FTree FLeaf :=
  keptDisclosures (disclosedSome fun i ↦ walkValue attemptLanding (streamOf (walkSlotsOf coins) i))

/-- **The mean price of the walk coins' covered set** is at most the coverage probability. -/
theorem mean_ofReal_price_walkCover_le (hlimit : signatureLimit ≤ 2 ^ 32) :
    (∑ coins : Coins, ENNReal.ofReal (price (walkCover coins) : ℝ)) / Fintype.card Coins ≤
      ENNReal.ofReal (coverageProbability : ℝ) := by
  have hmean := mean_price_walkSlotsOf_le hlimit
  have hpos : (0 : ℝ) < Fintype.card Coins := by exact_mod_cast Fintype.card_pos
  rw [← ENNReal.ofReal_sum_of_nonneg fun coins _ ↦ by exact_mod_cast price_nonneg' _,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq : ((∑ coins : Coins, price (walkCover coins)) / Fintype.card Coins : ℚ) ≤
      coverageProbability := hmean
  exact_mod_cast hq

end leanSphincs.Quantum

end
