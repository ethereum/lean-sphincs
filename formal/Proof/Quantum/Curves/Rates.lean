module

public import Proof.Quantum.Curves.Budget
public import Statements.QuantumBounds.Common

@[expose] public section

/-!
# Per-call rates below the budget components

Scalar lemmas for the cores: each Gate 0 per-call amplitude rate, with its certified inputs as
hypotheses, is at most the corresponding coefficient of `budget p q`. Here `u = 2^-144`, the price
bound `priceBound p` is the certified expected FORS price (`Expectation.streamPrice_*_le_of_le`:
`1.3343 · 2^-144` automated, `1.2395 · 2^-145` standard), `ε` the permutation-envelope density and
`κ` a per-call mismatch allowance.

* QRPM fresh: `6 √6 (√(u + 2ε) + √price) ≤ freshCoeff p / 2^72` for `ε ≤ 2^-160`
  (`32` automated, `27` standard), hence `6q √6 (…) ≤ (budget p q).fresh`.
* QRPM hidden with capacity load eight inside the root: `2 · 6 · √((1 + 8) u + κ) ≤ 37 / 2^72`
  for `κ ≤ 2^-200`, hence `2 (6q) √(…) ≤ (budget p q).hidden`.
* The same fresh rate in the event analysis' per-sponge-call shape `(6k)^(1/2) + 6^(1/2) √price`
  with fixed-target density `k ≤ u + 2^-160` (`freshK_le` covers `u + 2 · 2^-302`), and the final
  verifier's `v ≤ 2^12` reads and linear mass.
* QRPM scan: `T = 8 (6q + K + P)` with `K + P ≤ 2^47`.
* QROM fresh `√(6 (u + price)) ≤ 4 / 2^72`, hidden `2 √(u + κ) ≤ 3 / 2^72` for `κ ≤ u`, scan
  `T = q + K + P` with `K + P ≤ 2^46`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Curves

open Spec Stopped

theorem mul_rate_le {r c : ℝ≥0∞} (q : ℕ) (h : r ≤ c / 2 ^ 72) : (q : ℝ≥0∞) * r ≤ c * q / 2 ^ 72 :=
  calc (q : ℝ≥0∞) * r ≤ q * (c / 2 ^ 72) := by gcongr
    _ = c * q / 2 ^ 72 := by rw [← mul_div_assoc, mul_comm (q : ℝ≥0∞) c]

theorem root_six_le : (6 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 4899 / 2000 :=
  root_le_of_le_sq (by ennreal_num)

namespace Qrpm

theorem target_root_le {ε : ℝ≥0∞} (hε : ε ≤ (2 ^ 160)⁻¹) :
    ((2 ^ 144)⁻¹ + 2 * ε) ^ (2⁻¹ : ℝ) ≤ 10001 / 10000 / 2 ^ 72 := by
  refine root_le_of_le_sq (le_trans ?_ (show (2 ^ 144)⁻¹ + 2 * (2 ^ 160)⁻¹ ≤
    (10001 / 10000 / 2 ^ 72 : ℝ≥0∞) ^ 2 by ennreal_num))
  gcongr

theorem freshRate_le (p : Profile) {ε c : ℝ≥0∞} (hε : ε ≤ (2 ^ 160)⁻¹) (hc : c ≤ priceBound p) :
    6 * (6 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (((2 ^ 144)⁻¹ + 2 * ε) ^ (2⁻¹ : ℝ) + c ^ (2⁻¹ : ℝ)) ≤
      freshCoeff p / 2 ^ 72 := by
  cases p
  · have hc' : c ^ (2⁻¹ : ℝ) ≤ 7873 / 10000 / 2 ^ 72 :=
      root_le_of_le_sq (hc.trans (by simp only [priceBound]; ennreal_num))
    calc _ ≤ 6 * (4899 / 2000) * (10001 / 10000 / 2 ^ 72 + 7873 / 10000 / 2 ^ 72 : ℝ≥0∞) := by
          gcongr
          · exact root_six_le
          · exact target_root_le hε
      _ ≤ _ := by simp only [freshCoeff]; ennreal_num
  · have hc' : c ^ (2⁻¹ : ℝ) ≤ 11552 / 10000 / 2 ^ 72 :=
      root_le_of_le_sq (hc.trans (by simp only [priceBound]; ennreal_num))
    calc _ ≤ 6 * (4899 / 2000) * (10001 / 10000 / 2 ^ 72 + 11552 / 10000 / 2 ^ 72 : ℝ≥0∞) := by
          gcongr
          · exact root_six_le
          · exact target_root_le hε
      _ ≤ _ := by simp only [freshCoeff]; ennreal_num

/-- `n = 6q` ports at the fresh rate. -/
theorem fresh_le (p : Profile) (q : ℕ) {ε c : ℝ≥0∞} (hε : ε ≤ (2 ^ 160)⁻¹)
    (hc : c ≤ priceBound p) :
    6 * (q : ℝ≥0∞) * (6 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (((2 ^ 144)⁻¹ + 2 * ε) ^ (2⁻¹ : ℝ) + c ^ (2⁻¹ : ℝ)) ≤
      (budget p q).fresh := by
  refine le_of_eq_of_le (by ring) (mul_rate_le q (freshRate_le p hε hc))

/-- A small dyadic allowance written with a large exponent. -/
theorem two_div_pow_le {n : ℕ} (h : 201 ≤ n) : (2 : ℝ≥0∞) / 2 ^ n ≤ (2 ^ 200)⁻¹ :=
  (ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) h) _).trans (by ennreal_num)

/-- The event analysis' fixed-target density `(2^144)⁻¹ + 2 (2^302)⁻¹`. -/
theorem freshK_le : (2 ^ 144)⁻¹ + 2 * (2 ^ 302)⁻¹ ≤ ((2 ^ 144)⁻¹ + (2 ^ 160)⁻¹ : ℝ≥0∞) := by
  gcongr
  calc 2 * ((2 : ℝ≥0∞) ^ 302)⁻¹ ≤ 2 * (2 ^ 161)⁻¹ := by
        gcongr 2 * ?_
        exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
    _ ≤ _ := by ennreal_num

theorem fixed_root_le {k : ℝ≥0∞} (hk : k ≤ (2 ^ 144)⁻¹ + (2 ^ 160)⁻¹) :
    k ^ (2⁻¹ : ℝ) ≤ 10001 / 10000 / 2 ^ 72 :=
  root_le_of_le_sq (hk.trans (by ennreal_num))

theorem price_root_le (p : Profile) {c : ℝ≥0∞} (hc : c ≤ priceBound p) :
    c ^ (2⁻¹ : ℝ) ≤ 11552 / 10000 / 2 ^ 72 :=
  root_le_of_le_sq (hc.trans (by cases p <;> (simp only [priceBound]; ennreal_num)))

/-- The fresh rate in the event analysis' shape `(6 k)^(1/2) + 6^(1/2) price^(1/2)` per sponge call,
six sponge calls per direct call. -/
theorem freshRate_le' (p : Profile) {k c : ℝ≥0∞} (hk : k ≤ (2 ^ 144)⁻¹ + (2 ^ 160)⁻¹)
    (hc : c ≤ priceBound p) :
    6 * ((6 * k) ^ (2⁻¹ : ℝ) + (6 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * c ^ (2⁻¹ : ℝ)) ≤ freshCoeff p / 2 ^ 72 := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_add, ← mul_assoc]
  cases p
  · have hc' : c ^ (2⁻¹ : ℝ) ≤ 7873 / 10000 / 2 ^ 72 :=
      root_le_of_le_sq (hc.trans (by simp only [priceBound]; ennreal_num))
    calc _ ≤ 6 * (4899 / 2000) * (10001 / 10000 / 2 ^ 72 + 7873 / 10000 / 2 ^ 72 : ℝ≥0∞) := by
          gcongr
          · exact root_six_le
          · exact fixed_root_le hk
      _ ≤ _ := by simp only [freshCoeff]; ennreal_num
  · calc _ ≤ 6 * (4899 / 2000) * (10001 / 10000 / 2 ^ 72 + 11552 / 10000 / 2 ^ 72 : ℝ≥0∞) := by
          gcongr
          · exact root_six_le
          · exact fixed_root_le hk
          · exact price_root_le .automated hc
      _ ≤ _ := by simp only [freshCoeff]; ennreal_num

/-- The adversary's fresh amplitude over `6q` sponge calls. -/
theorem fresh_le' (p : Profile) (q : ℕ) {k c : ℝ≥0∞} (hk : k ≤ (2 ^ 144)⁻¹ + (2 ^ 160)⁻¹)
    (hc : c ≤ priceBound p) :
    6 * (q : ℝ≥0∞) * ((6 * k) ^ (2⁻¹ : ℝ) + (6 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * c ^ (2⁻¹ : ℝ)) ≤
      (budget p q).fresh :=
  le_of_eq_of_le (by ring) (mul_rate_le q (freshRate_le' p hk hc))

/-- The final verifier's `v ≤ 2^12` reads at rate `k^(1/2) + price^(1/2)`. -/
theorem verifier_le (p : Profile) (q : ℕ) {v : ℕ} {k c : ℝ≥0∞} (hv : v ≤ 2 ^ 12)
    (hk : k ≤ (2 ^ 144)⁻¹ + (2 ^ 160)⁻¹) (hc : c ≤ priceBound p) :
    (v : ℝ≥0∞) * (k ^ (2⁻¹ : ℝ) + c ^ (2⁻¹ : ℝ)) ≤ (budget p q).verifier := by
  have hv' : (v : ℝ≥0∞) ≤ 2 ^ 12 := by exact_mod_cast hv
  calc _ ≤ 2 ^ 12 * (10001 / 10000 / 2 ^ 72 + 11552 / 10000 / 2 ^ 72 : ℝ≥0∞) := by
        gcongr
        · exact fixed_root_le hk
        · exact price_root_le p hc
    _ ≤ _ := by simp only [budget]; ennreal_num

/-- The final verifier's linear mass `v (k + e₁ + e₂ + price)`, `v ≤ 2^12`. -/
theorem linear_le (p : Profile) (q : ℕ) {v : ℕ} {k e₁ e₂ c : ℝ≥0∞} (hv : v ≤ 2 ^ 12)
    (hk : k ≤ (2 ^ 144)⁻¹ + (2 ^ 160)⁻¹) (h₁ : e₁ ≤ (2 ^ 200)⁻¹) (h₂ : e₂ ≤ (2 ^ 200)⁻¹)
    (hc : c ≤ priceBound p) :
    (v : ℝ≥0∞) * (k + e₁ + e₂ + c) ≤ (budget p q).linear := by
  have hv' : (v : ℝ≥0∞) ≤ 2 ^ 12 := by exact_mod_cast hv
  have hc' : c ≤ 13343 / 10000 / 2 ^ 144 :=
    hc.trans (by cases p <;> (simp only [priceBound]; ennreal_num))
  calc _ ≤ 2 ^ 12 * ((2 ^ 144)⁻¹ + (2 ^ 160)⁻¹ + (2 ^ 200)⁻¹ + (2 ^ 200)⁻¹ +
        13343 / 10000 / 2 ^ 144 : ℝ≥0∞) := by gcongr
    _ ≤ _ := by simp only [budget]; ennreal_num

/-- Capacity load eight inside the square root. -/
theorem hiddenRate_le {κ : ℝ≥0∞} (hκ : κ ≤ (2 ^ 200)⁻¹) :
    2 * 6 * ((1 + 8) / 2 ^ 144 + κ) ^ (2⁻¹ : ℝ) ≤ 37 / 2 ^ 72 := by
  have h : ((1 + 8) / 2 ^ 144 + κ) ^ (2⁻¹ : ℝ) ≤ 37 / 12 / 2 ^ 72 := by
    refine root_le_of_le_sq (le_trans ?_ (show (1 + 8) / 2 ^ 144 + (2 ^ 200)⁻¹ ≤
      (37 / 12 / 2 ^ 72 : ℝ≥0∞) ^ 2 by ennreal_num))
    gcongr
  calc _ ≤ 2 * 6 * (37 / 12 / 2 ^ 72 : ℝ≥0∞) := by gcongr
    _ ≤ _ := by ennreal_num

/-- `n = 6q` ports, two hybrid amplitudes each, at the hidden rate. -/
theorem hidden_le (p : Profile) (q : ℕ) {κ : ℝ≥0∞} (hκ : κ ≤ (2 ^ 200)⁻¹) :
    2 * (6 * (q : ℝ≥0∞)) * ((1 + 8) / 2 ^ 144 + κ) ^ (2⁻¹ : ℝ) ≤ (budget p q).hidden :=
  le_of_eq_of_le (by ring) (mul_rate_le q (hiddenRate_le hκ))

theorem scan_le_of (p : Profile) {q T : ℕ} (hT : T ≤ 48 * q + 2 ^ 50) :
    Grades.priorBudget p.limit T (limit p) ≤ (budget p q).scan :=
  Grades.priorBudget_mono le_rfl hT le_rfl

/-- Incidence eight over the `6q` ports, the honest reads `K` and the programmed points `P`. -/
theorem scan_le (p : Profile) {q K P : ℕ} (hKP : K + P ≤ 2 ^ 47) :
    Grades.priorBudget p.limit (8 * (6 * q + K + P)) (limit p) ≤ (budget p q).scan :=
  scan_le_of p (by norm_num at hKP ⊢; omega)

end Qrpm

namespace Qrom

theorem freshRate_le (p : Profile) {c : ℝ≥0∞} (hc : c ≤ priceBound p) :
    (6 * ((2 ^ 144)⁻¹ + c)) ^ (2⁻¹ : ℝ) ≤ 4 / 2 ^ 72 := by
  have hc' : c ≤ 13343 / 10000 / 2 ^ 144 :=
    hc.trans (by cases p <;> (simp only [priceBound]; ennreal_num))
  refine root_le_of_le_sq (le_trans ?_ (show 6 * ((2 ^ 144)⁻¹ + 13343 / 10000 / 2 ^ 144) ≤
    (4 / 2 ^ 72 : ℝ≥0∞) ^ 2 by ennreal_num))
  gcongr

theorem fresh_le (p : Profile) (q : ℕ) {c : ℝ≥0∞} (hc : c ≤ priceBound p) :
    (q : ℝ≥0∞) * (6 * ((2 ^ 144)⁻¹ + c)) ^ (2⁻¹ : ℝ) ≤ (budget p q).fresh :=
  mul_rate_le q (freshRate_le p hc)

theorem hiddenRate_le {κ : ℝ≥0∞} (hκ : κ ≤ (2 ^ 144)⁻¹) :
    2 * ((2 ^ 144)⁻¹ + κ) ^ (2⁻¹ : ℝ) ≤ 3 / 2 ^ 72 := by
  have h : ((2 ^ 144)⁻¹ + κ) ^ (2⁻¹ : ℝ) ≤ 3 / 2 / 2 ^ 72 := by
    refine root_le_of_le_sq (le_trans ?_ (show (2 ^ 144)⁻¹ + (2 ^ 144)⁻¹ ≤
      (3 / 2 / 2 ^ 72 : ℝ≥0∞) ^ 2 by ennreal_num))
    gcongr
  calc _ ≤ 2 * (3 / 2 / 2 ^ 72 : ℝ≥0∞) := by gcongr
    _ ≤ _ := by ennreal_num

theorem hidden_le (p : Profile) (q : ℕ) {κ : ℝ≥0∞} (hκ : κ ≤ (2 ^ 144)⁻¹) :
    2 * (q : ℝ≥0∞) * ((2 ^ 144)⁻¹ + κ) ^ (2⁻¹ : ℝ) ≤ (budget p q).hidden :=
  le_of_eq_of_le (by ring) (mul_rate_le q (hiddenRate_le hκ))

theorem scan_le_of (p : Profile) {q T : ℕ} (hT : T ≤ q + 2 ^ 46) :
    Grades.priorBudget p.limit T (limit p) ≤ (budget p q).scan :=
  Grades.priorBudget_mono le_rfl hT le_rfl

/-- Incidence one over the `q` direct calls, the honest reads `K` and the programmed points `P`. -/
theorem scan_le (p : Profile) {q K P : ℕ} (hKP : K + P ≤ 2 ^ 46) :
    Grades.priorBudget p.limit (q + K + P) (limit p) ≤ (budget p q).scan :=
  scan_le_of p (by norm_num at hKP ⊢; omega)

end Qrom

end leanSphincs.QuantumGame.Curves
