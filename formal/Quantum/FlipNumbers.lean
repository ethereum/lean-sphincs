module

public import Quantum.FlipAssembly
public import Quantum.KeccakBounds
public import Quantum.OffPathMass

@[expose] public section

/-!
# The mass of a bad read log at Keccak sizes

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the numbers of the event bound of
`TargetBad` (`quantum-security/OPEN-DECISIONS.md` §2). `sum_logBadMass_le_of_flipGood`
(`Quantum/FlipAssembly.lean`) bounds the mass of a bad read log over good coins by
`(∑ √(8 ε_n) + √(3 · maxRounds · M · flipRate))²` plus the read error, per coin assignment. At
Keccak sizes, with `G = 18` and all calls together (`queryCalls + programCalls + classicalCalls`)
fewer than `2^k`, `k ≤ 120`:

* `preimageRateBound_le_numeric`: the fresh-cell rate `ε_n` is at most `2^-144` (the hash value
  dominates the capacity term `54 · 2^(3k) / 2^512`), so each sponge or read call costs at most
  `2^-70` in amplitude.
* `flipCount_le` and `flipTerm_le_numeric`: the flip count is at most `108 (s + 1)³` with `s` the
  database size, so the program flips cost at most `2^(2k) / 2^207` in amplitude (with
  `maxRounds ≤ 2^89`).
* `readError_le_numeric`: the read error `3 · verifyRoundBound · 2 / 2^512` is at most `2^-495`.
* `sum_logBadMass_le_of_flipGood_numeric`: over good coins, the mass of a bad read log is at most
  `(queryCalls / 2^70 + 2^(2k) / 2^207)² + 2^-495` per coin assignment.

**Status.** Numbers only. The bound `maxRounds ≤ 2^89` comes from the admits of `Params`
(`honestRoundBound ≤ 2^88`); it enters only the program flips, which stay far below the
sponge term for `k ≤ 100`.
-/

open IPFunctor Finset
open scoped ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-- A square root is at most `y` when the square of `y` bounds the radicand. -/
theorem rpow_inv_two_le_of_le_sq {x y : ℝ≥0∞} (h : x ≤ y ^ 2) : x ^ (2⁻¹ : ℝ) ≤ y := by
  calc x ^ (2⁻¹ : ℝ) ≤ (y ^ 2) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = y := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- The square of `a / 2^b` is `a² / 2^(2b)`. -/
theorem mul_inv_two_pow_sq (a : ℝ≥0∞) (b : ℕ) :
    (a * ((2 : ℝ≥0∞) ^ b)⁻¹) ^ 2 = a ^ 2 * ((2 : ℝ≥0∞) ^ (2 * b))⁻¹ := by
  rw [mul_pow, ← ENNReal.inv_pow, ← pow_mul, mul_comm b 2]

omit [Params] in
/-- **The fresh-cell rate at Keccak sizes**: for databases of size below `2^k`, `k ≤ 120`, the
rate of `TargetBad` is at most `2^-144`. -/
theorem preimageRateBound_le_numeric {k size : ℕ} (hk : k ≤ 120) (hsize : size + 1 ≤ 2 ^ k) :
    preimageRateBound RateBits CapacityBits size 18 (2 ^ 944) ≤ ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
  refine (preimageRateBound_le_cube (by norm_num) size (2 ^ 944)).trans ?_
  have hone : ((2 : ℝ≥0∞) ^ 144)⁻¹ = ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 144 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]
  rw [hone, card_rateBits, card_capacityBits]
  refine max_le (natCast_div_le_natCast_div (by positivity) ?_)
    (natCast_div_le_natCast_div (by positivity) ?_)
  · rw [show rateBits = 1088 from rfl, ← pow_add, mul_one]
  · have hcube : (size + 1) ^ 3 ≤ 2 ^ (3 * k) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left hsize 3
    have hle : 3 * 18 * (size + 1) ^ 3 * 2 ^ 144 ≤ 2 ^ (6 + 3 * k + 144) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) hcube)
    refine hle.trans ?_
    rw [mul_one]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [show capacityBits = 512 from rfl]; omega)

/-- **The sponge and read term at Keccak sizes**: each of the `queryCalls` calls costs at most
`2^-70` in amplitude. -/
theorem sum_sqrt_preimageRateBound_le_numeric {k queryCalls programCalls classicalCalls : ℕ}
    (hk : k ≤ 120) (hsize : queryCalls + programCalls + classicalCalls + 1 ≤ 2 ^ k) :
    ∑ n ∈ Finset.range queryCalls,
        (8 * preimageRateBound RateBits CapacityBits (n + programCalls + 1 + classicalCalls)
          18 (2 ^ 944)) ^ (2⁻¹ : ℝ) ≤
      queryCalls * ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
  have hterm : ∀ n ∈ Finset.range queryCalls,
      (8 * preimageRateBound RateBits CapacityBits (n + programCalls + 1 + classicalCalls)
        18 (2 ^ 944)) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
    intro n hn
    rw [Finset.mem_range] at hn
    refine rpow_inv_two_le_of_le_sq ?_
    have heps := preimageRateBound_le_numeric hk
      (show n + programCalls + 1 + classicalCalls + 1 ≤ 2 ^ k by omega)
    calc 8 * preimageRateBound RateBits CapacityBits (n + programCalls + 1 + classicalCalls)
          18 (2 ^ 944) ≤ 8 * ((2 : ℝ≥0∞) ^ 144)⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ 141)⁻¹ := by
          rw [show (2 : ℝ≥0∞) ^ 144 = 8 * 2 ^ 141 by norm_num,
            ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ ((2 : ℝ≥0∞) ^ 140)⁻¹ :=
          ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by norm_num))
      _ = (((2 : ℝ≥0∞) ^ 70)⁻¹) ^ 2 := by rw [← ENNReal.inv_pow, ← pow_mul]
  calc _ ≤ ∑ _n ∈ Finset.range queryCalls, ((2 : ℝ≥0∞) ^ 70)⁻¹ := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The flip count is cubic**: at most `6 G (s + 1)³` with `s` the database size. -/
theorem flipCount_le {bound : ℕ} (hbound : 2 ≤ bound) (classicalCalls M : ℕ) :
    flipCount classicalCalls M bound ≤ 6 * bound * (classicalCalls + M + 1) ^ 3 := by
  have h1 := capacityKeyIn_count_le (classicalCalls + M) bound
  have h2 := capacityKeyOut_count_le hbound (classicalCalls + M)
  have h3 : 6 * bound * (classicalCalls + M + 1) ^ 3 =
      3 * bound * (classicalCalls + M + 1) ^ 3 + 3 * bound * (classicalCalls + M + 1) ^ 3 := by
    ring
  rw [h3]
  unfold flipCount
  omega

/-- **The program-flip term at Keccak sizes**: with all calls below `2^k`, the radicand
`3 · maxRounds · M · flipRate` is at most `(2^(2k) / 2^207)²`. -/
theorem flipTerm_le_numeric {k M classicalCalls : ℕ} (hsize : M + classicalCalls + 1 ≤ 2 ^ k) :
    ((3 * maxRounds * M : ℕ) : ℝ≥0∞) * flipRate classicalCalls M 18 ≤
      ((2 : ℝ≥0∞) ^ (2 * k) * ((2 : ℝ≥0∞) ^ 207)⁻¹) ^ 2 := by
  rw [mul_inv_two_pow_sq, ← pow_mul]
  have htarget : (2 : ℝ≥0∞) ^ (2 * k * 2) * ((2 : ℝ≥0∞) ^ (2 * 207))⁻¹ =
      ((2 ^ (4 * k) : ℕ) : ℝ≥0∞) / ((2 ^ 414 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv,
      show 2 * k * 2 = 4 * k by ring]
  rw [htarget, flipRate, ← div_eq_mul_inv, card_capacityBits]
  refine natCast_mul_div_le_natCast_div (by positivity) ?_
  have hrounds : maxRounds ≤ 2 ^ 89 := by
    have := honestRoundBound_le
    unfold maxRounds
    omega
  have hM : M ≤ 2 ^ k := by omega
  have hcount : flipCount classicalCalls M 18 ≤ 2 ^ 7 * 2 ^ (3 * k) := by
    refine (flipCount_le (by norm_num) classicalCalls M).trans ?_
    have hcube : (classicalCalls + M + 1) ^ 3 ≤ 2 ^ (3 * k) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left (by omega) 3
    exact Nat.mul_le_mul (by norm_num) hcube
  rw [show capacityBits = 512 from rfl]
  calc 3 * maxRounds * M * flipCount classicalCalls M 18 * 2 ^ 414
      ≤ 2 ^ 2 * 2 ^ 89 * 2 ^ k * (2 ^ 7 * 2 ^ (3 * k)) * 2 ^ 414 := by
        gcongr
        norm_num
    _ = 2 ^ 512 * 2 ^ (4 * k) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring

/-- **The read error at Keccak sizes**: `3 · verifyRoundBound · 2 / 2^512 ≤ 2^-495`. -/
theorem readError_le_numeric :
    ((3 * verifyRoundBound : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 / 2 ^ 512) ≤
      ((2 : ℝ≥0∞) ^ 495)⁻¹ := by
  have hofReal : ENNReal.ofReal (2 / 2 ^ 512) = ((2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hone : ((2 : ℝ≥0∞) ^ 495)⁻¹ = ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 495 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]
  rw [hofReal, hone]
  refine natCast_mul_div_le_natCast_div (by positivity) ?_
  have := verifyRoundBound_le
  calc 3 * verifyRoundBound * 2 * 2 ^ 495 ≤ 2 ^ 2 * 2 ^ 14 * 2 ^ 1 * 2 ^ 495 := by
        gcongr <;> norm_num
    _ = 2 ^ 512 * 1 := by rw [← pow_add, ← pow_add, ← pow_add, mul_one]

section mass

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)

open scoped Classical in
/-- **The mass of a bad read log over good coins at Keccak sizes**: with `G = 18` and the
query, program and classical calls together below `2^k`, `k ≤ 120`, at most
`(queryCalls / 2^70 + 2^(2k) / 2^207)² + 2^-495` per coin assignment. -/
theorem sum_logBadMass_le_of_flipGood_numeric [MeasurableSpace OutcomeValue]
    (hmeas : ∀ coins, MeasurableSet {o | LogBad π seed coins o})
    (hπ : GoodPermutation π 18) {k queryCalls programCalls classicalCalls : ℕ} (hk : k ≤ 120)
    (hsize : queryCalls + programCalls + classicalCalls + 1 ≤ 2 ^ k)
    (hxq : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (hxK : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) classicalCalls)
    (G : Finset Coins) (hG : ∀ coins ∈ G, FlipGood π seed coins) :
    ∑ coins ∈ G, finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      Fintype.card Coins * ((queryCalls * ((2 : ℝ≥0∞) ^ 70)⁻¹ +
          (2 : ℝ≥0∞) ^ (2 * k) * ((2 : ℝ≥0∞) ^ 207)⁻¹) ^ 2 + ((2 : ℝ≥0∞) ^ 495)⁻¹) := by
  refine (sum_logBadMass_le_of_flipGood π seed A hmeas hπ hxq hxP hxK G hG).trans ?_
  gcongr
  · exact sum_sqrt_preimageRateBound_le_numeric hk hsize
  · exact rpow_inv_two_le_of_le_sq (flipTerm_le_numeric (by omega))
  · exact readError_le_numeric

end mass

end leanSphincs.Quantum

end
