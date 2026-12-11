module

public import Proof.CoverPotential.OneCoin
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The cap on the landed pairs at budget `q`, `LmaxOf q = 65 ⌈q / (64 M)⌉ + 2^15`, where `M = scanM` is
the inverse of the landing probability, and the cap term at the start of the run:
`lam (LmaxOf q) 0 q ≤ (64/65)^(2^15) ≤ 2^-512` (`lam_start`, `lam_start_le_pow`). -/

open ENNReal

namespace leanSphincs.Security.H0

variable [Params]

open Concrete ForsPrice ForsPotential

set_option exponentiation.threshold 512

/-- The inverse of the landing probability. -/
def scanM : ℕ := 2 ^ (totalHeight - subtreeHeight)

/-- The cap on the cached landed pairs of unsigned messages at budget `q`: `65 ⌈q / (64 M)⌉ + 2^15`. -/
def LmaxOf (q : ℕ) : ℕ := 65 * ((q + 64 * scanM - 1) / (64 * scanM)) + 2 ^ 15

theorem landing_eq : landing = ENNReal.ofReal (1 / 2 ^ (totalHeight - subtreeHeight)) := by
  unfold landing
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  rw [← ENNReal.ofReal_natCast]
  congr 1
  push_cast
  rfl

theorem scanM_pos : 0 < scanM := Nat.two_pow_pos _

theorem landing_eq_M : landing = ENNReal.ofReal (1 / (scanM : ℝ)) := by
  rw [landing_eq]
  congr 2
  unfold scanM
  push_cast
  rfl

/-! ### The cap is monotone in the budget -/

theorem LmaxOf_mono {q q' : ℕ} (h : q ≤ q') : LmaxOf q ≤ LmaxOf q' := by
  unfold LmaxOf
  have : (q + 64 * scanM - 1) / (64 * scanM) ≤ (q' + 64 * scanM - 1) / (64 * scanM) :=
    Nat.div_le_div_right (by omega)
  omega

/-! ### The cap term at the start -/

theorem pow_le_cap (n : ℕ) (hn : 0 < n) : (1 + 1 / (n : ℝ)) ^ n ≤ (65 / 64 : ℝ) ^ 65 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    have := Real.add_one_le_exp (1 / (n : ℝ)); linarith
  have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / (n : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have h3 : Real.exp 1 ≤ (65 / 64 : ℝ) ^ 65 := by
    refine le_trans Real.exp_one_lt_d9.le ?_
    norm_num
  exact h2.trans h3

theorem lam_start (q : ℕ) : lam (LmaxOf q) 0 q ≤ ENNReal.ofReal ((64 / 65 : ℝ) ^ (2 ^ 15 : ℕ)) := by
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  set n := 64 * scanM with hn
  have hn0 : 0 < n := by have := scanM_pos; omega
  set A := (q + n - 1) / n with hA
  have hqA : q ≤ n * A := by
    have h1 := Nat.div_add_mod (q + n - 1) n
    have h2 := Nat.mod_lt (q + n - 1) hn0
    rw [← hA] at h1
    omega
  have hx : (1 : ℝ) ≤ 1 + 1 / (n : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hreal : (1 + 1 / (n : ℝ)) ^ q * (64 / 65 : ℝ) ^ (65 * A + 2 ^ 15) ≤ (64 / 65 : ℝ) ^ (2 ^ 15 : ℕ) := by
    have h1 : (1 + 1 / (n : ℝ)) ^ q ≤ ((65 / 64 : ℝ) ^ 65) ^ A := by
      calc (1 + 1 / (n : ℝ)) ^ q ≤ (1 + 1 / (n : ℝ)) ^ (n * A) := pow_le_pow_right₀ hx hqA
        _ = ((1 + 1 / (n : ℝ)) ^ n) ^ A := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (pow_le_cap n hn0) A
    calc (1 + 1 / (n : ℝ)) ^ q * (64 / 65 : ℝ) ^ (65 * A + 2 ^ 15)
        ≤ ((65 / 64 : ℝ) ^ 65) ^ A * (64 / 65 : ℝ) ^ (65 * A + 2 ^ 15) := by gcongr
      _ = ((65 / 64 : ℝ) * (64 / 65)) ^ (65 * A) * (64 / 65 : ℝ) ^ (2 ^ 15 : ℕ) := by
          rw [← pow_mul, pow_add, mul_pow, mul_assoc]
      _ = _ := by norm_num
  have hland : (1 : ℝ≥0∞) + landing / 64 = ENNReal.ofReal (1 + 1 / (n : ℝ)) := by
    rw [landing_eq_M, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]
    congr 1
    rw [show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1
    rw [hn]
    push_cast
    field_simp
  have h64 : ((64 : ℝ≥0∞) / 65) = ENNReal.ofReal (64 / 65) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  unfold lam LmaxOf
  rw [pow_zero, one_mul, hland, h64, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

theorem lam_start_le_pow (q n : ℕ) (hn : n ≤ 512) : lam (LmaxOf q) 0 q ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  refine le_trans (lam_start q) ?_
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ n = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [h2]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (64 / 65 : ℝ) ^ (2 ^ 15 : ℕ) = ((64 / 65 : ℝ) ^ 64) ^ 512 := by rw [← pow_mul]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ 512 := pow_le_pow_left₀ (by norm_num) (by norm_num) 512
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn

end leanSphincs.Security.H0
