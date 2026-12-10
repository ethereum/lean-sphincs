module

public import Proof.V2.Cert.Defs
public import Proof.V2.Lib.Gain

@[expose] public section

/-!
# The directed roundings of the checker (PHASE2-v2 §2.8)

`fxR a = a/2^128` reads a value at scale `2^128` as a real number. The fixed-point operations of
`Proof/V2/Cert/Defs.lean` round in the directions their names say:
- `mulDn`, `divDn` and the truncating `/` round down; `mulUp`, `divUp` and `(a + k − 1)/k` round up;
- `expDn x ≤ e^x ≤ expUp x` (`expDn_le`, `expUp_ge`): `taylorDn`/`taylorUp` bound the Taylor polynomial of degree
  `19` from below and the series from above (remainder `2y^20/20!`, `Real.exp_bound'`), and
  `squareDn`/`squareUp` bound the `2^k`-th powers; `halvings` brings the argument to `≤ 2^-6`;
- `expNegDn x ≤ e^{−x} ≤ expNegUp x`.
-/

open Finset

namespace leanSphincs.V2

open Cert

/-- A value at scale `2^128` as a real number. -/
noncomputable def fxR (a : ℕ) : ℝ := a / 2 ^ 128

theorem fxR_nonneg (a : ℕ) : 0 ≤ fxR a := by unfold fxR; positivity

/-! ## `fxR` -/

theorem cast_Fx : ((Fx : ℕ) : ℝ) = 2 ^ 128 := by
  unfold Fx
  push_cast
  ring

theorem Fx_pos : 0 < Fx := by unfold Fx; positivity

theorem fxR_Fx : fxR Fx = 1 := by
  unfold fxR
  rw [cast_Fx]
  norm_num

theorem fxR_zero : fxR 0 = 0 := by simp [fxR]

theorem fxR_add (a b : ℕ) : fxR (a + b) = fxR a + fxR b := by
  unfold fxR
  push_cast
  ring

theorem fxR_le_fxR {a b : ℕ} (h : a ≤ b) : fxR a ≤ fxR b :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

theorem fxR_lt_fxR {a b : ℕ} : fxR a < fxR b ↔ a < b := by
  unfold fxR
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_lt

theorem fxR_natMul (n a : ℕ) : fxR (n * a) = n * fxR a := by
  unfold fxR
  push_cast
  ring

theorem fxR_le_one {a : ℕ} (h : a ≤ Fx) : fxR a ≤ 1 := by
  have := fxR_le_fxR h
  rwa [fxR_Fx] at this

theorem pos_of_fxR_pos {a : ℕ} (h : 0 < fxR a) : 0 < a :=
  Nat.pos_of_ne_zero fun ha => by rw [ha, fxR_zero] at h; exact lt_irrefl 0 h

theorem fxR_sub {a b : ℕ} (h : b ≤ a) : fxR (a - b) = fxR a - fxR b := by
  unfold fxR
  rw [Nat.cast_sub h]
  ring

/-- The truncated subtraction is at least the real one. -/
theorem sub_le_fxR_sub (a b : ℕ) : fxR a - fxR b ≤ fxR (a - b) := by
  rcases le_total b a with h | h
  · rw [fxR_sub h]
  · rw [Nat.sub_eq_zero_of_le h, fxR_zero]
    linarith [fxR_le_fxR h]

/-- An upper bound of the real difference bounds the truncated one, if it is `≥ 0`. -/
theorem fxR_sub_le {a b : ℕ} {r : ℝ} (h : fxR a - fxR b ≤ r) (hr : 0 ≤ r) : fxR (a - b) ≤ r := by
  rcases le_total b a with hb | hb
  · rwa [fxR_sub hb]
  · rw [Nat.sub_eq_zero_of_le hb, fxR_zero]
    exact hr

theorem fxR_min (a b : ℕ) : fxR (min a b) = min (fxR a) (fxR b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (fxR_le_fxR h)]
  · rw [min_eq_right h, min_eq_right (fxR_le_fxR h)]

theorem fxR_max (a b : ℕ) : fxR (max a b) = max (fxR a) (fxR b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (fxR_le_fxR h)]
  · rw [max_eq_left h, max_eq_left (fxR_le_fxR h)]

/-! ## Division by a natural number -/

/-- `(a + b − 1)/b ≥ a/b`: the rounded-up quotient. -/
theorem le_natCast_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ ((a + b - 1) / b : ℕ) := by
  have h : a ≤ (a + b - 1) / b * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm]
    generalize (a + b - 1) / b = q at h1 ⊢
    generalize (a + b - 1) % b = r at h1 h2
    generalize b * q = p at h1 ⊢
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast h

theorem fxR_div_le (a k : ℕ) : fxR (a / k) ≤ fxR a / k := by
  unfold fxR
  calc ((a / k : ℕ) : ℝ) / 2 ^ 128 ≤ ((a : ℝ) / k) / 2 ^ 128 :=
        div_le_div_of_nonneg_right Nat.cast_div_le (by positivity)
    _ = (a : ℝ) / 2 ^ 128 / k := by ring

theorem le_fxR_ceilDiv (a : ℕ) {k : ℕ} (hk : 0 < k) : fxR a / k ≤ fxR ((a + k - 1) / k) := by
  unfold fxR
  calc (a : ℝ) / 2 ^ 128 / k = ((a : ℝ) / k) / 2 ^ 128 := by ring
    _ ≤ (((a + k - 1) / k : ℕ) : ℝ) / 2 ^ 128 :=
        div_le_div_of_nonneg_right (le_natCast_ceilDiv a hk) (by positivity)

theorem fxR_mul_div_Fx (a b : ℕ) : fxR (a * b) / (Fx : ℕ) = fxR a * fxR b := by
  unfold fxR
  rw [cast_Fx]
  push_cast
  ring

theorem fxR_mulDn_le (a b : ℕ) : fxR (mulDn a b) ≤ fxR a * fxR b :=
  (fxR_div_le _ _).trans (fxR_mul_div_Fx a b).le

theorem le_fxR_mulUp (a b : ℕ) : fxR a * fxR b ≤ fxR (mulUp a b) :=
  (fxR_mul_div_Fx a b).symm.le.trans (le_fxR_ceilDiv _ Fx_pos)

theorem fxR_mul_Fx_div (a b : ℕ) (hb : 0 < b) : fxR (a * Fx) / b = fxR a / fxR b := by
  unfold fxR
  rw [Nat.cast_mul, cast_Fx]
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

theorem fxR_divDn_le (a : ℕ) {b : ℕ} (hb : 0 < b) : fxR (divDn a b) ≤ fxR a / fxR b :=
  (fxR_div_le _ _).trans (fxR_mul_Fx_div a b hb).le

theorem le_fxR_divUp (a : ℕ) {b : ℕ} (hb : 0 < b) : fxR a / fxR b ≤ fxR (divUp a b) :=
  (fxR_mul_Fx_div a b hb).symm.le.trans (le_fxR_ceilDiv _ hb)

/-! ## Taylor sums and squarings -/

/-- `taylorDn` accumulates the Taylor terms `y^j/j!`, each rounded down. -/
theorem fxR_taylorDn_le (y : ℕ) : ∀ (n j t acc : ℕ), j + n = 20 →
    fxR t ≤ fxR y ^ j / j.factorial → fxR acc ≤ ∑ i ∈ range j, fxR y ^ i / i.factorial →
    fxR (taylorDn n y t acc) ≤ ∑ i ∈ range 20, fxR y ^ i / i.factorial
  | 0, j, t, acc, hj, _, hacc => by
    obtain rfl : j = 20 := by omega
    exact hacc
  | n + 1, j, t, acc, hj, ht, hacc => by
    have hd : 20 - n = j + 1 := by omega
    simp only [taylorDn]
    rw [hd]
    refine fxR_taylorDn_le y n (j + 1) _ _ (by omega) ?_ ?_
    · calc fxR (mulDn t y / (j + 1)) ≤ fxR (mulDn t y) / ((j + 1 : ℕ) : ℝ) := fxR_div_le _ _
        _ ≤ fxR y ^ j / j.factorial * fxR y / ((j + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right ((fxR_mulDn_le t y).trans
            (mul_le_mul_of_nonneg_right ht (fxR_nonneg y))) (by positivity)
        _ = fxR y ^ (j + 1) / (j + 1).factorial := by
          rw [Nat.factorial_succ]
          push_cast
          field_simp
          ring
    · rw [fxR_add, sum_range_succ]
      linarith

/-- `taylorUp` accumulates the Taylor terms `y^j/j!`, each rounded up, and the remainder `2y^20/20!`. -/
theorem le_fxR_taylorUp (y : ℕ) : ∀ (n j t acc : ℕ), j + n = 20 →
    fxR y ^ j / j.factorial ≤ fxR t → ∑ i ∈ range j, fxR y ^ i / i.factorial ≤ fxR acc →
    ∑ i ∈ range 20, fxR y ^ i / i.factorial + 2 * (fxR y ^ 20 / (20 : ℕ).factorial) ≤
      fxR (taylorUp n y t acc)
  | 0, j, t, acc, hj, ht, hacc => by
    obtain rfl : j = 20 := by omega
    have : fxR (acc + 2 * t) = fxR acc + 2 * fxR t := by
      unfold fxR
      push_cast
      ring
    simp only [taylorUp]
    rw [this]
    linarith
  | n + 1, j, t, acc, hj, ht, hacc => by
    have hd : 20 - n = j + 1 := by omega
    simp only [taylorUp]
    rw [hd]
    refine le_fxR_taylorUp y n (j + 1) _ _ (by omega) ?_ ?_
    · calc fxR y ^ (j + 1) / (j + 1).factorial = fxR y ^ j / j.factorial * fxR y / ((j + 1 : ℕ) : ℝ) := by
            rw [Nat.factorial_succ]
            push_cast
            field_simp
            ring
        _ ≤ fxR (mulUp t y) / ((j + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right ht (fxR_nonneg y)).trans
            (le_fxR_mulUp t y)) (by positivity)
        _ ≤ fxR ((mulUp t y + (j + 1) - 1) / (j + 1)) := le_fxR_ceilDiv _ (by omega)
    · rw [fxR_add, sum_range_succ]
      linarith

theorem fxR_squareDn_le : ∀ (k v : ℕ) {E : ℝ}, 0 ≤ E → fxR v ≤ E → fxR (squareDn k v) ≤ E ^ 2 ^ k
  | 0, v, E, _, h => by simpa [squareDn] using h
  | k + 1, v, E, hE, h => by
    simp only [squareDn]
    have h2 : fxR (mulDn v v) ≤ E ^ 2 :=
      (fxR_mulDn_le v v).trans (by rw [sq]; exact mul_le_mul h h (fxR_nonneg v) hE)
    calc fxR (squareDn k (mulDn v v)) ≤ (E ^ 2) ^ 2 ^ k := fxR_squareDn_le k _ (by positivity) h2
      _ = E ^ 2 ^ (k + 1) := by rw [pow_succ' (2 : ℕ) k, pow_mul E 2 (2 ^ k)]

/-! ## Unfolding `squareUp`

The step `squareUp (k + 1) v = squareUp k (mulUp v v)` holds by definition, but checking it as one definitional
equation makes the kernel compare `v` with `mulUp v v`, and unfolding the latter runs through the `2^128`
successors of `v * v + 2^128 - 1`. The lemmas below take the step through `Nat.brecOn`, where every comparison is
between syntactically matching arguments. -/

theorem squareUp_eq_brecOn (k v : ℕ) :
    squareUp k v = Nat.brecOn (motive := fun _ => ℕ → ℕ) k squareUp._f v := by
  delta squareUp
  rfl

theorem brecOn_succ_apply {F : (x : ℕ) → Nat.below (motive := fun _ => ℕ → ℕ) x → ℕ → ℕ} (k v : ℕ) :
    Nat.brecOn (motive := fun _ => ℕ → ℕ) (k + 1) F v = F (k + 1) (Nat.brecOn.go k F) v :=
  rfl

theorem squareUp_f_succ (k v : ℕ) (b : Nat.below (motive := fun _ => ℕ → ℕ) (k + 1)) :
    squareUp._f (k + 1) b v = b.1 (mulUp v v) :=
  rfl

theorem brecOn_go_fst_apply {F : (x : ℕ) → Nat.below (motive := fun _ => ℕ → ℕ) x → ℕ → ℕ} (k w : ℕ) :
    (Nat.brecOn.go k F).1 w = Nat.brecOn (motive := fun _ => ℕ → ℕ) k F w :=
  rfl

theorem squareUp_succ (k v : ℕ) : squareUp (k + 1) v = squareUp k (mulUp v v) := by
  rw [squareUp_eq_brecOn, brecOn_succ_apply, squareUp_f_succ, brecOn_go_fst_apply, ← squareUp_eq_brecOn]

theorem le_fxR_squareUp : ∀ (k v : ℕ) {E : ℝ}, 0 ≤ E → E ≤ fxR v → E ^ 2 ^ k ≤ fxR (squareUp k v)
  | 0, v, E, _, h => by
    rw [pow_zero, pow_one]
    exact h
  | k + 1, v, E, hE, h => by
    rw [squareUp_succ]
    have h2 : E ^ 2 ≤ fxR (mulUp v v) :=
      (show E ^ 2 ≤ fxR v * fxR v by rw [sq]; exact mul_le_mul h h hE (fxR_nonneg v)).trans
        (le_fxR_mulUp v v)
    calc E ^ 2 ^ (k + 1) = (E ^ 2) ^ 2 ^ k := by rw [pow_succ' (2 : ℕ) k, pow_mul E 2 (2 ^ k)]
      _ ≤ fxR (squareUp k (mulUp v v)) := le_fxR_squareUp k _ (by positivity) h2

/-- `taylorDn` never drops below its accumulator. -/
theorem le_taylorDn : ∀ (n y t acc : ℕ), acc ≤ taylorDn n y t acc
  | 0, _, _, _ => le_rfl
  | n + 1, y, t, acc => by
    simp only [taylorDn]
    exact (Nat.le_add_right acc t).trans (le_taylorDn n y _ _)

theorem le_squareDn : ∀ (k v : ℕ), Fx ≤ v → Fx ≤ squareDn k v
  | 0, _, h => h
  | k + 1, v, h => by
    simp only [squareDn]
    refine le_squareDn k _ ?_
    unfold mulDn
    rw [Nat.le_div_iff_mul_le Fx_pos]
    exact Nat.mul_le_mul h h

/-! ## `e^x` and `e^{−x}` -/

/-- The halvings bring the argument to at most `2^-6`: `⌈x/2^k⌉ ≤ 2^122` at `k = halvings x`. -/
theorem ceilDiv_halvings_le (x : ℕ) : (x + 2 ^ halvings x - 1) / 2 ^ halvings x ≤ 2 ^ 122 := by
  have hP : 0 < 2 ^ halvings x := by positivity
  have hx : x ≤ 2 ^ 122 * 2 ^ halvings x := by
    have h1 := Nat.lt_log2_self (n := x - 1)
    have h2 : 2 ^ (Nat.log2 (x - 1) + 1) ≤ 2 ^ 122 * 2 ^ halvings x := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by unfold halvings; omega)
    generalize 2 ^ 122 * 2 ^ halvings x = Q at h2 ⊢
    generalize 2 ^ (Nat.log2 (x - 1) + 1) = R at h1 h2
    omega
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hP, Nat.succ_mul]
  generalize 2 ^ 122 * 2 ^ halvings x = Q at hx ⊢
  generalize 2 ^ halvings x = P at hP ⊢
  omega

/-- `expUp` is an upper bound for `exp` (PHASE2-v2 §2.8). -/
theorem expUp_ge (x : ℕ) : Real.exp (fxR x) ≤ fxR (expUp x) := by
  show _ ≤ fxR (squareUp (halvings x) (taylorUp 20 ((x + 2 ^ halvings x - 1) / 2 ^ halvings x) Fx 0))
  have hy1 : fxR ((x + 2 ^ halvings x - 1) / 2 ^ halvings x) ≤ 1 := by
    have h := ceilDiv_halvings_le x
    unfold fxR
    rw [div_le_one (by positivity)]
    exact_mod_cast h.trans (by norm_num)
  have hP : 0 < 2 ^ halvings x := by positivity
  have hxy := le_natCast_ceilDiv x hP
  generalize (x + 2 ^ halvings x - 1) / 2 ^ halvings x = y at hy1 hxy ⊢
  generalize halvings x = k at hP hxy ⊢
  -- `e^y ≤ Σ_{i<20} y^i/i! + 2y^20/20! ≤ taylorUp`
  have hT : Real.exp (fxR y) ≤ fxR (taylorUp 20 y Fx 0) := by
    refine le_trans ?_ (le_fxR_taylorUp y 20 0 Fx 0 rfl (by simp [fxR_Fx]) (by simp [fxR_zero]))
    refine (Real.exp_bound' (fxR_nonneg y) hy1 (n := 20) (by norm_num)).trans (add_le_add le_rfl ?_)
    have hZ : 0 ≤ fxR y ^ 20 / ((20 : ℕ).factorial : ℝ) := by
      have := fxR_nonneg y
      positivity
    have e : fxR y ^ 20 * ((20 : ℕ) + 1 : ℝ) / (((20 : ℕ).factorial : ℝ) * (20 : ℕ)) =
        fxR y ^ 20 / ((20 : ℕ).factorial : ℝ) * (21 / 20) := by
      push_cast
      field_simp
      ring
    exact (le_of_eq e).trans (by nlinarith)
  refine le_trans ?_ (le_fxR_squareUp k _ (Real.exp_pos _).le hT)
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  rw [div_le_iff₀ (by exact_mod_cast hP)] at hxy
  unfold fxR
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by push_cast at hxy ⊢; linarith) (by positivity)

/-- `expDn` is a lower bound for `exp` (PHASE2-v2 §2.8). -/
theorem expDn_le (x : ℕ) : fxR (expDn x) ≤ Real.exp (fxR x) := by
  show fxR (squareDn (halvings x) (taylorDn 20 (x / 2 ^ halvings x) Fx 0)) ≤ _
  have hT : fxR (taylorDn 20 (x / 2 ^ halvings x) Fx 0) ≤ Real.exp (fxR (x / 2 ^ halvings x)) :=
    (fxR_taylorDn_le _ 20 0 Fx 0 rfl (by simp [fxR_Fx]) (by simp [fxR_zero])).trans
      (Real.sum_le_exp_of_nonneg (fxR_nonneg _) 20)
  refine (fxR_squareDn_le _ _ (Real.exp_pos _).le hT).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h : ((x / 2 ^ halvings x : ℕ) : ℝ) * ((2 ^ halvings x : ℕ) : ℝ) ≤ x := by
    exact_mod_cast Nat.div_mul_le_self x (2 ^ halvings x)
  unfold fxR
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem add_le_taylorDn (n y t acc : ℕ) : acc + t ≤ taylorDn (n + 1) y t acc := by
  simp only [taylorDn]
  exact le_taylorDn n y _ _

theorem Fx_le_expDn (x : ℕ) : Fx ≤ expDn x :=
  le_squareDn _ _ ((Nat.le_add_left Fx 0).trans (add_le_taylorDn 19 _ _ _))

theorem fxR_expNegDn_le (x : ℕ) : fxR (expNegDn x) ≤ Real.exp (-fxR x) := by
  unfold expNegDn
  split_ifs with h
  · rw [fxR_zero]
    exact (Real.exp_pos _).le
  have hE := expUp_ge x
  have hpos : 0 < fxR (expUp x) := (Real.exp_pos _).trans_le hE
  calc fxR (divDn Fx (expUp x)) ≤ fxR Fx / fxR (expUp x) := fxR_divDn_le _ (pos_of_fxR_pos hpos)
    _ = 1 / fxR (expUp x) := by rw [fxR_Fx]
    _ ≤ 1 / Real.exp (fxR x) := one_div_le_one_div_of_le (Real.exp_pos _) hE
    _ = Real.exp (-fxR x) := by rw [Real.exp_neg, one_div]

/-- `e^{−256} ≤ 2^-128`. -/
theorem exp_neg_256_le : Real.exp (-256) ≤ fxR 1 := by
  have h2 : (2 : ℝ) ^ 128 ≤ Real.exp 128 := by
    rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) 128
  calc Real.exp (-256) ≤ Real.exp (-128) := Real.exp_le_exp.2 (by norm_num)
    _ = 1 / Real.exp 128 := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / 2 ^ 128 := one_div_le_one_div_of_le (by positivity) h2
    _ = fxR 1 := by simp [fxR]

theorem le_fxR_expNegUp (x : ℕ) : Real.exp (-fxR x) ≤ fxR (expNegUp x) := by
  unfold expNegUp
  split_ifs with h
  · have hx : 256 ≤ fxR x := by
      unfold fxR
      rw [le_div_iff₀ (by positivity)]
      have h' : ((256 * Fx : ℕ) : ℝ) ≤ x := Nat.cast_le.2 h
      rw [Nat.cast_mul, cast_Fx] at h'
      exact_mod_cast h'
    exact (Real.exp_le_exp.2 (by linarith)).trans exp_neg_256_le
  have hE := expDn_le x
  have hpos : 0 < fxR (expDn x) := by
    have := fxR_le_fxR (Fx_le_expDn x)
    rw [fxR_Fx] at this
    linarith
  calc Real.exp (-fxR x) = 1 / Real.exp (fxR x) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / fxR (expDn x) := one_div_le_one_div_of_le hpos hE
    _ = fxR Fx / fxR (expDn x) := by rw [fxR_Fx]
    _ ≤ fxR (divUp Fx (expDn x)) := le_fxR_divUp _ (pos_of_fxR_pos hpos)

end leanSphincs.V2
