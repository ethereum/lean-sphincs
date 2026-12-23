module

public import Proof.Quantum.Multi.Population
public import Proof.Quantum.Parallel.Certificate

/-! # Rational price bounds for each population tier and signing policy -/

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open Spec Stopped Curves Parallel.Certificate
open scoped ENNReal

/-- The seven depths of the multi-user tables: the six rows of `Parallel.depth`, then
`Parallel.depth72`. -/
def tableDepth (i : Fin 7) : ℕ :=
  if h : i.val < 6 then Parallel.depth ⟨i.val, h⟩ else Parallel.depth72

namespace Tables

/-- A nonnegative rational with natural numerator and denominator. -/
noncomputable def frac (a b : ℕ) : ℝ≥0∞ := (a : ℝ≥0∞) / (b : ℝ≥0∞)

theorem frac_le_frac {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    frac a b ≤ frac c d ↔ a * d ≤ c * b := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
  unfold frac
  rw [ENNReal.div_le_iff hb' (ENNReal.natCast_ne_top b), mul_comm _ (b : ℝ≥0∞), ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl hd') (Or.inl (ENNReal.natCast_ne_top d)),
    mul_comm (b : ℝ≥0∞)]
  norm_cast

theorem frac_add {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    frac a b + frac c d = frac (a*d + c*b) (b*d) := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
  unfold frac
  rw [← ENNReal.mul_div_mul_right (a : ℝ≥0∞) b hd' (ENNReal.natCast_ne_top d),
    ← ENNReal.mul_div_mul_left (c : ℝ≥0∞) d hb' (ENNReal.natCast_ne_top b),
    ENNReal.div_add_div_same]
  push_cast
  congr 1
  ring

theorem natCast_mul_frac (k a b : ℕ) : (k : ℝ≥0∞) * frac a b = frac (k*a) b := by
  rw [frac, frac, Nat.cast_mul, mul_div_assoc]

theorem dyad_eq_frac (n e : ℕ) : dyad n e = frac n (2^e) := by
  rw [dyad, frac, Nat.cast_pow, Nat.cast_ofNat]

theorem inv_pow_eq_frac (e : ℕ) : ((2 : ℝ≥0∞)^e)⁻¹ = frac 1 (2^e) := by
  rw [frac, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]

theorem natCast_div_pow (a e : ℕ) : (a : ℝ≥0∞) / 2^e = frac a (2^e) := by
  rw [frac, Nat.cast_pow, Nat.cast_ofNat]

/-- `x` lies in the `2^-208` cell starting at `k`. -/
def Bracket (x : ℝ≥0∞) (k : ℕ) : Prop := dyad k 208 ≤ x ∧ x ≤ dyad (k+1) 208

/-- `isqrt(floor(2^416 a / b))`, as two cleared-denominator comparisons. -/
def fits (a b v : ℕ) : Bool := decide (v^2 * b ≤ a * 2^416) && decide (a * 2^416 ≤ (v+1)^2 * b)

theorem root_bracket {a b v : ℕ} (hb : b ≠ 0) (h : fits a b v = true) :
    Bracket (frac a b ^ (2⁻¹ : ℝ)) v := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  have h416 : (2 : ℕ)^416 ≠ 0 := by positivity
  constructor
  · apply sq_le_root
    rw [dyad_sq, show 2 * 208 = 416 from rfl, dyad_eq_frac, frac_le_frac h416 hb]
    exact h.1
  · apply root_le_of_le_sq
    rw [dyad_sq, show 2 * 208 = 416 from rfl, dyad_eq_frac, frac_le_frac hb h416]
    exact h.2

/-! ### Rows -/

/-- The endpoint cap of a row. -/
def rowCap (p : Profile) (l : Policy) (k : Fin 4) : ℕ := cap p (users k) l

def priceNum : Profile → Policy → Fin 4 → ℕ
  | .standard, .shared => fun _ => 4242
  | .automated, .shared => fun _ => 15668
  | p, .perUser => tierNum p

def priceDen : Profile → Policy → Fin 4 → ℕ
  | .standard, .shared => fun _ => 10000 * 2^160
  | .automated, .shared => fun _ => 10000 * 2^160
  | p, .perUser => fun k => 1000 * 2^tierExp p k

theorem priceDen_ne_zero (p : Profile) (l : Policy) (k : Fin 4) : priceDen p l k ≠ 0 := by
  cases p <;> cases l <;> simp [priceDen]

/-- The price of a row: `d₁` for the shared cap, the `2^ν` tier for the `n * s` total cap. -/
noncomputable def rowPrice (p : Profile) (l : Policy) (k : Fin 4) : ℝ≥0∞ :=
  frac (priceNum p l k) (priceDen p l k)

theorem root_users (k : Fin 4) : (users k : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 ^ (5 * (k.val + 1)) := by
  have h : (users k : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ (5 * (k.val + 1))) ^ 2 := by
    rw [users, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    ring
  rw [h, Grades.rpow_inv_two_sq]

theorem users_pos (k : Fin 4) : 0 < users k := by
  unfold users
  positivity

theorem rowPrice_shared (p : Profile) (k : Fin 4) : rowPrice p .shared k = priceBound p := by
  cases p <;> simp only [rowPrice, priceNum, priceDen, frac, priceBound] <;>
    apply le_antisymm <;> ennreal_num

theorem rowPrice_perUser (p : Profile) (k : Fin 4) : rowPrice p .perUser k = tierPrice p k := by
  simp only [rowPrice, frac, priceNum, priceDen, tierPrice, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

theorem certPrice_le_row (p : Profile) (l : Policy) (k : Fin 4) {n : ℕ} (hn : 0 < n)
    (hu : n ≤ users k) : certPrice p n (cap p n l) ≤ rowPrice p l k := by
  cases l
  · rw [cap, certPrice_shared p hn, rowPrice_shared]
  · rw [rowPrice_perUser]
    exact certPrice_le_tierPrice p k hu _

/-- Cauchy-Schwarz with the weights `3/8, 3/8, 1/4`: `(a + b + c)² ≤ 8/3 a² + 8/3 b² + 4 c²`. -/
theorem sq_add_three_le_weighted {a b c x y z : ℝ≥0∞} (hx : 8 * a^2 ≤ 3 * x)
    (hy : 8 * b^2 ≤ 3 * y) (hz : 4 * c^2 ≤ z) : (a+b+c)^2 ≤ x + y + z := by
  by_cases hfin : x = ⊤ ∨ y = ⊤ ∨ z = ⊤
  · rcases hfin with h | h | h <;> simp [h]
  push Not at hfin
  obtain ⟨hxt, hyt, hzt⟩ := hfin
  have fin_of {u v : ℝ≥0∞} {k : ℝ≥0∞} (hk : k ≠ 0) (hv : v ≠ ⊤) (h : k * u^2 ≤ v) : u ≠ ⊤ := by
    rintro rfl
    simp [hk] at h
    exact hv h
  have ha := fin_of (by norm_num) (by finiteness) hx
  have hb := fin_of (by norm_num) (by finiteness) hy
  have hc := fin_of (by norm_num) hzt hz
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  lift x to NNReal using hxt
  lift y to NNReal using hyt
  lift z to NNReal using hzt
  norm_cast at hx hy hz ⊢
  rw [← NNReal.coe_le_coe] at hx hy hz ⊢
  push_cast at hx hy hz ⊢
  nlinarith [sq_nonneg ((a:ℝ) - b), sq_nonneg ((a:ℝ) + b - 3 * c)]

end Tables

end leanSphincs.QuantumGame.Multi
