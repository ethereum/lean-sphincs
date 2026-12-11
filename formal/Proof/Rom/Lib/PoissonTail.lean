module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-!
# The lower Poisson tail

Real-variable facts behind the lower-tail bound `pUp` that the de-Poissonization of the load law uses
(`Proof/Rom/LoadLaw/Sound.lean`), written for the Poisson weights `e^{−Λ}Λ^j/j!`:
- `one_add_le_exp_cubic`: `1 + z ≤ e^{z − z²/2 + z³/3}` for `z ≥ 0`;
- `sum_poisson_le`: `P(Pois(Λ) ≤ k) ≤ pmf(k)·Λ/(Λ − k)` for `k < Λ`;
- `poisson_pmf_le`: `pmf(k) ≤ e^{−k(z²/2 − z³/3)}/√(2πk)` at `Λ = k + d`, `z = d/k` (Stirling's lower bound
  `k! ≥ √(2πk)(k/e)^k` and `one_add_le_exp_cubic`).
-/

namespace leanSphincs.Rom

open Real

/-- `1 + z ≤ e^{z − z²/2 + z³/3}` for `z ≥ 0`: `z − z²/2 + z³/3 − log(1 + z)` vanishes at `0` and has derivative
`z³/(1 + z) ≥ 0`. -/
theorem one_add_le_exp_cubic {z : ℝ} (hz : 0 ≤ z) : 1 + z ≤ exp (z - z ^ 2 / 2 + z ^ 3 / 3) := by
  have hd : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - log (1 + x)) (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx1 : (0 : ℝ) < 1 + x := by linarith
    have h := (((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub (((hasDerivAt_id' x).const_add 1).log hx1.ne')
    refine h.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - log (1 + x)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x ^ 3 / (1 + x)) (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ici] at hx
      exact (hd x (le_of_lt hx)).hasDerivWithinAt
    · rw [interior_Ici] at hx
      have hx0 : (0 : ℝ) < x := hx
      exact div_nonneg (pow_nonneg hx0.le 3) (by linarith)
  have h := hmono Set.self_mem_Ici hz hz
  simp only [add_zero, log_one] at h
  rw [← log_le_iff_le_exp (by linarith)]
  linarith

/-- `P(Pois(Λ) ≤ k) ≤ pmf(k)·Λ/(Λ − k)` for `k < Λ`: going down from `k`, each weight shrinks by the ratio
`j/Λ ≤ k/Λ`, so the tail is at most a geometric series. -/
theorem sum_poisson_le {Λ : ℝ} : ∀ k : ℕ, (k : ℝ) < Λ →
    ∑ j ∈ Finset.range (k + 1), exp (-Λ) * Λ ^ j / j.factorial ≤
      exp (-Λ) * Λ ^ k / k.factorial * (Λ / (Λ - k))
  | 0, h => by
    have hΛ : (0 : ℝ) < Λ := by simpa using h
    simp [div_self hΛ.ne']
  | k + 1, h => by
    push_cast at h
    have hk : (k : ℝ) < Λ := by linarith
    have hΛ : (0 : ℝ) < Λ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
    rw [Finset.sum_range_succ]
    refine (add_le_add (sum_poisson_le k hk) le_rfl).trans ?_
    set w := exp (-Λ) * Λ ^ (k + 1) / ((k + 1).factorial : ℝ) with hw
    have hw0 : 0 ≤ w := by positivity
    have hstep : exp (-Λ) * Λ ^ k / k.factorial * (Λ / (Λ - k)) = w * ((k + 1) / (Λ - k)) := by
      rw [hw, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    have hfrac : ((k : ℝ) + 1) / (Λ - k) + 1 ≤ Λ / (Λ - (k + 1)) := by
      rw [div_add_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    push_cast
    calc exp (-Λ) * Λ ^ k / k.factorial * (Λ / (Λ - k)) + w = w * (((k : ℝ) + 1) / (Λ - k) + 1) := by
          rw [hstep]
          ring
      _ ≤ w * (Λ / (Λ - (k + 1))) := mul_le_mul_of_nonneg_left hfrac hw0

/-- `pmf(k) ≤ e^{−R}/√(2πk)` with `R = k(z²/2 − z³/3)`, `z = d/k`, at `Λ = k + d` (`k ≥ 1`, `d ≥ 0`): Stirling's
`k! ≥ √(2πk)(k/e)^k` gives `pmf(k) ≤ e^{k − Λ}(1 + z)^k/√(2πk)`, and `(1 + z)^k ≤ e^{k(z − z²/2 + z³/3)}`
(`one_add_le_exp_cubic`) with `kz = d`. -/
theorem poisson_pmf_le {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 ≤ d) :
    exp (-(k + d)) * (k + d) ^ k / k.factorial ≤
      exp (-(k * ((d / k) ^ 2 / 2 - (d / k) ^ 3 / 3))) / √(2 * π * k) := by
  have hK : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hS : 0 < √(2 * π * k) := sqrt_pos.2 (by positivity)
  set φ := d / k - (d / k) ^ 2 / 2 + (d / k) ^ 3 / 3 with hφ
  have hpow : ((k : ℝ) + d) ^ k ≤ (k : ℝ) ^ k * exp (k * φ) := by
    rw [show (k : ℝ) + d = k * (1 + d / k) by field_simp, mul_pow, exp_nat_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (one_add_le_exp_cubic (by positivity)) k) (by positivity)
  have hexp : exp (-(k + d)) * exp (k * φ) * exp k = exp (-(k * ((d / k) ^ 2 / 2 - (d / k) ^ 3 / 3))) := by
    rw [← exp_add, ← exp_add, hφ]
    congr 1
    field_simp
    ring
  calc exp (-(k + d)) * (k + d) ^ k / k.factorial
      ≤ exp (-(k + d)) * (k + d) ^ k / (√(2 * π * k) * (k / exp 1) ^ k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (Stirling.le_factorial_stirling k)
    _ ≤ exp (-(k + d)) * ((k : ℝ) ^ k * exp (k * φ)) / (√(2 * π * k) * (k / exp 1) ^ k) := by
        gcongr
    _ = exp (-(k * ((d / k) ^ 2 / 2 - (d / k) ^ 3 / 3))) / √(2 * π * k) := by
        rw [← hexp, div_pow, exp_one_pow]
        field_simp

end leanSphincs.Rom
