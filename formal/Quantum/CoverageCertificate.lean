module

public import Proof.Scheme.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-!
# The FORS coverage certificates

Slice S5 of `quantum-security/qrpm-design.md` (§3.5, §3.8), part 1: the coverage rates of the
two keys, certified by the kernel.

**The coverage probability.** The signer's randomizer walk lands every signed message
uniformly in the kept subtree, so the load of one kept FORS instance is binomial,
`Bin(signatureLimit, 2^-subtreeHeight)`, and a signature on an instance opens one uniform leaf
of each of its `forsTrees` trees. A forger's digest of an unsigned message is a fresh uniform
value: it lands in the kept subtree with probability `2^(subtreeHeight - totalHeight)` and then
on an instance of load `m`, where its leaf selectors are all opened with probability
`coveredFraction forsTrees forsHeight m = (1 - (1 - 2^-forsHeight)^m)^forsTrees`. The
*coverage probability* `coverageProbability` is the mean of this over the loads, and the
*coverage rate* is the probability in units of `2^-144`, the probability of a hit on one hidden
144-bit target (the per-cell probability `coverage_rate · 2^-144` of the event `CoverageHit` of
§3.5; that the event has this probability is a later part of S5).

**The certificate.** `binomialMean_le` bounds the mean of a function with values in `[0, 1]`
under `Bin(N, p)` by three exact rationals: the loads below a cut `M₀`, with the factor
`(1 - p)^(N - M₀)` common to them bounded by the reciprocal of the first `I` terms of
`(1 + p)^(N - M₀)` (`one_sub_pow_le_inv_expansion`, since `(1 - p)^K (1 + p)^K ≤ 1`), and the
loads from the cut on by a geometric tail with ratio `N p / (M₀ + 1)`
(`sum_choose_mul_pow_Ico_le`). At the cut `40` and `24` expansion terms the kernel checks the
two keys (`coverageProbability_standardUsersKey_le`, `coverageProbability_automatedUsersKey_le`):

| key | kept index bits | limit | rate |
|---|---|---|---|
| standard users | 20 | 340,000 | `0.6198` |
| automated users | 28 | 32,610,000 | `1.3343` |

The limits of `Scheme/Spec.lean` sit just below the lifetimes at which the rates reach `2`
(`420,714` and `35,719,745`), so the certificates are stated at the exact limits and a change of
a limit needs a new certificate. `quantum-security/analysis/coverage.py` computes the rates,
the certificates' rationals and the lifetimes, and must agree with the constants named here.

**Status.** This file bounds two rational numbers: no security bound is stated. No theorem
concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset

namespace leanSphincs.Quantum

/-! ## The coverage probability -/

/-- `c(m)`: the probability that a fresh digest's `trees` leaf selectors, one per FORS tree of
height `height`, are all opened on an instance that `m` signatures have landed on. -/
def coveredFraction (trees height m : ℕ) : ℚ := (1 - (1 - 1 / 2 ^ height) ^ m) ^ trees

theorem one_div_two_pow_le_one (height : ℕ) : (1 : ℚ) / 2 ^ height ≤ 1 := by
  rw [← one_div_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem coveredFraction_nonneg (trees height m : ℕ) : 0 ≤ coveredFraction trees height m := by
  have h0 : (0 : ℚ) ≤ 1 - 1 / 2 ^ height := sub_nonneg.2 (one_div_two_pow_le_one height)
  have h1 : (1 : ℚ) - 1 / 2 ^ height ≤ 1 := sub_le_self 1 (by positivity)
  exact pow_nonneg (sub_nonneg.2 (pow_le_one₀ h0 h1)) _

theorem coveredFraction_le_one (trees height m : ℕ) : coveredFraction trees height m ≤ 1 := by
  have h0 : (0 : ℚ) ≤ 1 - 1 / 2 ^ height := sub_nonneg.2 (one_div_two_pow_le_one height)
  have h1 : (1 : ℚ) - 1 / 2 ^ height ≤ 1 := sub_le_self 1 (by positivity)
  exact pow_le_one₀ (sub_nonneg.2 (pow_le_one₀ h0 h1)) (sub_le_self 1 (pow_nonneg h0 m))

/-- The mean of `c` under the binomial distribution `Bin(N, p)`. -/
def binomialMean (N : ℕ) (p : ℚ) (c : ℕ → ℚ) : ℚ :=
  ∑ m ∈ range (N + 1), (N.choose m : ℚ) * p ^ m * (1 - p) ^ (N - m) * c m

/-- The coverage probability of a key: a fresh digest lands in the kept subtree, on an instance
whose load is binomial in the signature limit, and its leaf selectors are all opened. -/
def coverageProbability [Params] : ℚ :=
  2 ^ subtreeHeight / 2 ^ totalHeight *
    binomialMean signatureLimit (1 / 2 ^ subtreeHeight) (coveredFraction forsTrees forsHeight)

/-! ## The certificate's three parts -/

/-- `(1 - p)^K` is at most the reciprocal of the first `I` terms of `(1 + p)^K`. -/
theorem one_sub_pow_le_inv_expansion (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K I : ℕ)
    (hI0 : 0 < I) (hIK : I ≤ K + 1) :
    (1 - p) ^ K ≤ 1 / ∑ i ∈ range I, (K.choose i : ℚ) * p ^ i := by
  set S := ∑ i ∈ range I, (K.choose i : ℚ) * p ^ i with hS
  have hS1 : 1 ≤ S := by
    have h1 : (1 : ℚ) = ∑ i ∈ range 1, (K.choose i : ℚ) * p ^ i := by simp
    rw [h1, hS]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ mem_range.2 (lt_of_lt_of_le (mem_range.1 hi) hI0)) fun i _ _ ↦ by positivity
  have hSle : S ≤ (1 + p) ^ K := by
    rw [add_comm, add_pow]
    calc S ≤ ∑ i ∈ range (K + 1), (K.choose i : ℚ) * p ^ i :=
          sum_le_sum_of_subset_of_nonneg
            (fun i hi ↦ mem_range.2 (lt_of_lt_of_le (mem_range.1 hi) hIK)) fun i _ _ ↦ by positivity
      _ = ∑ m ∈ range (K + 1), p ^ m * 1 ^ (K - m) * (K.choose m : ℚ) :=
          sum_congr rfl fun m _ ↦ by ring
  have hprod : (1 - p) ^ K * (1 + p) ^ K ≤ 1 := by
    rw [← mul_pow]
    have h : (1 - p) * (1 + p) = 1 - p ^ 2 := by ring
    rw [h]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [le_div_iff₀ (by linarith)]
  calc (1 - p) ^ K * S ≤ (1 - p) ^ K * (1 + p) ^ K :=
        mul_le_mul_of_nonneg_left hSle (pow_nonneg (by linarith) _)
    _ ≤ 1 := hprod

/-- One step of the geometric tail: from a load `m ≥ M₀` on, the next term of
`C(N, m) p^m` is at most the current one times `N p / (M₀ + 1)`. -/
theorem choose_mul_pow_succ_le (N M₀ m : ℕ) (p : ℚ) (hp : 0 ≤ p) (hm : M₀ ≤ m) :
    (N.choose (m + 1) : ℚ) * p ^ (m + 1) ≤
      (N.choose m : ℚ) * p ^ m * (N * p / (M₀ + 1)) := by
  have hcast : (N.choose (m + 1) : ℚ) * (m + 1) = (N.choose m : ℚ) * ((N - m : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq N m
  have hNm : ((N - m : ℕ) : ℚ) ≤ N := by exact_mod_cast Nat.sub_le N m
  have hm1 : (M₀ : ℚ) + 1 ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ hm
  have hpos : (0 : ℚ) < m + 1 := by positivity
  have hc : (N.choose (m + 1) : ℚ) = (N.choose m : ℚ) * ((N - m : ℕ) : ℚ) / (m + 1) := by
    rw [← hcast]
    field_simp
  have hfrac : ((N - m : ℕ) : ℚ) / (m + 1) ≤ N / (M₀ + 1) :=
    div_le_div₀ (by positivity) hNm (by positivity) hm1
  have hpm : (0 : ℚ) ≤ p ^ m := pow_nonneg hp m
  rw [hc, pow_succ]
  calc (N.choose m : ℚ) * ((N - m : ℕ) : ℚ) / (m + 1) * (p ^ m * p)
      = (N.choose m : ℚ) * p ^ m * p * (((N - m : ℕ) : ℚ) / (m + 1)) := by ring
    _ ≤ (N.choose m : ℚ) * p ^ m * p * (N / (M₀ + 1)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (N.choose m : ℚ) * p ^ m * (N * p / (M₀ + 1)) := by ring

theorem choose_mul_pow_add_le (N M₀ j : ℕ) (p : ℚ) (hp : 0 ≤ p) :
    (N.choose (M₀ + j) : ℚ) * p ^ (M₀ + j) ≤
      (N.choose M₀ : ℚ) * p ^ M₀ * (N * p / (M₀ + 1)) ^ j := by
  have hr : (0 : ℚ) ≤ N * p / (M₀ + 1) := by positivity
  induction j with
  | zero => simp
  | succ j ih =>
    calc (N.choose (M₀ + (j + 1)) : ℚ) * p ^ (M₀ + (j + 1))
        = (N.choose (M₀ + j + 1) : ℚ) * p ^ (M₀ + j + 1) := by rw [add_assoc]
      _ ≤ (N.choose (M₀ + j) : ℚ) * p ^ (M₀ + j) * (N * p / (M₀ + 1)) :=
          choose_mul_pow_succ_le N M₀ (M₀ + j) p hp (Nat.le_add_right _ _)
      _ ≤ (N.choose M₀ : ℚ) * p ^ M₀ * (N * p / (M₀ + 1)) ^ j * (N * p / (M₀ + 1)) :=
          mul_le_mul_of_nonneg_right ih hr
      _ = (N.choose M₀ : ℚ) * p ^ M₀ * (N * p / (M₀ + 1)) ^ (j + 1) := by ring

/-- The geometric tail: the loads from `M₀` on weigh at most `C(N, M₀) p^M₀ / (1 - r)` with
the ratio `r = N p / (M₀ + 1)`. -/
theorem sum_choose_mul_pow_Ico_le (N M₀ : ℕ) (p : ℚ) (hp : 0 ≤ p)
    (hr : N * p / (M₀ + 1) < 1) :
    ∑ m ∈ Ico M₀ (N + 1), (N.choose m : ℚ) * p ^ m ≤
      (N.choose M₀ : ℚ) * p ^ M₀ / (1 - N * p / (M₀ + 1)) := by
  have hr0 : (0 : ℚ) ≤ N * p / (M₀ + 1) := by positivity
  have hgeom : ∑ j ∈ range (N + 1 - M₀), (N * p / (M₀ + 1)) ^ j ≤ 1 / (1 - N * p / (M₀ + 1)) := by
    rw [le_div_iff₀ (sub_pos.2 hr), geom_sum_mul_neg]
    exact sub_le_self 1 (pow_nonneg hr0 _)
  rw [sum_Ico_eq_sum_range]
  calc ∑ j ∈ range (N + 1 - M₀), (N.choose (M₀ + j) : ℚ) * p ^ (M₀ + j)
      ≤ ∑ j ∈ range (N + 1 - M₀), (N.choose M₀ : ℚ) * p ^ M₀ * (N * p / (M₀ + 1)) ^ j :=
        sum_le_sum fun j _ ↦ choose_mul_pow_add_le N M₀ j p hp
    _ = (N.choose M₀ : ℚ) * p ^ M₀ * ∑ j ∈ range (N + 1 - M₀), (N * p / (M₀ + 1)) ^ j := by
        rw [mul_sum]
    _ ≤ (N.choose M₀ : ℚ) * p ^ M₀ * (1 / (1 - N * p / (M₀ + 1))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (N.choose M₀ : ℚ) * p ^ M₀ / (1 - N * p / (M₀ + 1)) := by rw [mul_one_div]

/-- The certificate: the mean of a function with values in `[0, 1]` under `Bin(N, p)` is at
most the loads below the cut `M₀`, their common factor `(1 - p)^(N - M₀)` replaced by the
reciprocal of the first `I` terms of `(1 + p)^(N - M₀)`, plus the geometric tail. -/
theorem binomialMean_le (N M₀ I : ℕ) (p : ℚ) (c : ℕ → ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hM : M₀ ≤ N) (hI0 : 0 < I) (hIK : I ≤ N - M₀ + 1) (hr : N * p / (M₀ + 1) < 1)
    (hc0 : ∀ m, 0 ≤ c m) (hc1 : ∀ m, c m ≤ 1) :
    binomialMean N p c ≤
      (1 / ∑ i ∈ range I, ((N - M₀).choose i : ℚ) * p ^ i) *
          ∑ m ∈ range M₀, (N.choose m : ℚ) * p ^ m * c m +
        (N.choose M₀ : ℚ) * p ^ M₀ / (1 - N * p / (M₀ + 1)) := by
  have h0 : (0 : ℚ) ≤ 1 - p := sub_nonneg.2 hp1
  have h1 : (1 : ℚ) - p ≤ 1 := sub_le_self 1 hp0
  have hexp := one_sub_pow_le_inv_expansion p hp0 hp1 (N - M₀) I hI0 hIK
  have hlow : ∑ m ∈ range M₀, (N.choose m : ℚ) * p ^ m * (1 - p) ^ (N - m) * c m ≤
      (1 / ∑ i ∈ range I, ((N - M₀).choose i : ℚ) * p ^ i) *
        ∑ m ∈ range M₀, (N.choose m : ℚ) * p ^ m * c m := by
    rw [mul_sum]
    refine sum_le_sum fun m hm ↦ ?_
    have hm' : m < M₀ := mem_range.1 hm
    have hpow : (1 - p) ^ (N - m) ≤ (1 - p) ^ (N - M₀) :=
      pow_le_pow_of_le_one h0 h1 (Nat.sub_le_sub_left hm'.le N)
    have hnn : (0 : ℚ) ≤ (N.choose m : ℚ) * p ^ m * c m :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp0 m)) (hc0 m)
    calc (N.choose m : ℚ) * p ^ m * (1 - p) ^ (N - m) * c m
        = (N.choose m : ℚ) * p ^ m * c m * (1 - p) ^ (N - m) := by ring
      _ ≤ (N.choose m : ℚ) * p ^ m * c m *
            (1 / ∑ i ∈ range I, ((N - M₀).choose i : ℚ) * p ^ i) :=
          mul_le_mul_of_nonneg_left (hpow.trans hexp) hnn
      _ = (1 / ∑ i ∈ range I, ((N - M₀).choose i : ℚ) * p ^ i) *
            ((N.choose m : ℚ) * p ^ m * c m) := by ring
  have htail : ∑ m ∈ Ico M₀ (N + 1), (N.choose m : ℚ) * p ^ m * (1 - p) ^ (N - m) * c m ≤
      (N.choose M₀ : ℚ) * p ^ M₀ / (1 - N * p / (M₀ + 1)) := by
    refine (sum_le_sum fun m _ ↦ ?_).trans (sum_choose_mul_pow_Ico_le N M₀ p hp0 hr)
    calc (N.choose m : ℚ) * p ^ m * (1 - p) ^ (N - m) * c m
        = (N.choose m : ℚ) * p ^ m * ((1 - p) ^ (N - m) * c m) := by ring
      _ ≤ (N.choose m : ℚ) * p ^ m * 1 :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul (pow_le_one₀ h0 h1) (hc1 m) (hc0 m) zero_le_one).trans_eq (mul_one 1))
            (mul_nonneg (by positivity) (pow_nonneg hp0 m))
      _ = (N.choose m : ℚ) * p ^ m := mul_one _
  unfold binomialMean
  rw [← sum_range_add_sum_Ico _ (Nat.le_succ_of_le hM)]
  exact add_le_add hlow htail

/-! ## The two keys -/

/-- The certified coverage rate of the standard users' key, in units of `2^-144`. -/
def coverageRateStandardUsers : ℚ := 6198 / 10 ^ 4

/-- The certified coverage rate of the automated users' key, in units of `2^-144`. -/
def coverageRateAutomatedUsers : ℚ := 13343 / 10 ^ 4

/-- The standard users' key (`2^20` kept instances, `340,000` signatures) is covered with
probability at most `0.6198 · 2^-144`. -/
theorem coverageProbability_standardUsersKey_le :
    @coverageProbability standardUsersKey ≤ coverageRateStandardUsers / 2 ^ 144 := by
  have hsub : @subtreeHeight standardUsersKey = 20 := rfl
  have htot : @totalHeight standardUsersKey = 28 := rfl
  have hN : @signatureLimit standardUsersKey = 340000 := rfl
  have hk : @forsTrees standardUsersKey = 16 := rfl
  have ha : @forsHeight standardUsersKey = 10 := rfl
  unfold coverageProbability
  rw [hsub, htot, hN, hk, ha]
  have hmean := binomialMean_le 340000 40 24 (1 / 2 ^ 20) (coveredFraction 16 10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (coveredFraction_nonneg 16 10) (coveredFraction_le_one 16 10)
  refine (mul_le_mul_of_nonneg_left hmean (by positivity)).trans ?_
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- The automated users' key (`2^28` kept instances, `32,610,000` signatures) is covered with
probability at most `1.3343 · 2^-144`. -/
theorem coverageProbability_automatedUsersKey_le :
    @coverageProbability automatedUsersKey ≤ coverageRateAutomatedUsers / 2 ^ 144 := by
  have hsub : @subtreeHeight automatedUsersKey = 28 := rfl
  have htot : @totalHeight automatedUsersKey = 28 := rfl
  have hN : @signatureLimit automatedUsersKey = 32610000 := rfl
  have hk : @forsTrees automatedUsersKey = 16 := rfl
  have ha : @forsHeight automatedUsersKey = 10 := rfl
  unfold coverageProbability
  rw [hsub, htot, hN, hk, ha]
  have hmean := binomialMean_le 32610000 40 24 (1 / 2 ^ 28) (coveredFraction 16 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (coveredFraction_nonneg 16 10) (coveredFraction_le_one 16 10)
  refine (mul_le_mul_of_nonneg_left hmean (by positivity)).trans ?_
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

end leanSphincs.Quantum
