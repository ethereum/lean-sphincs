module

public import Proof.Qrpm.Multi.Curve
public import Proof.Qrom.Multi.Tables.Enclosure

@[expose] public section

/-!
# The depth coefficient of the sixteen evaluated rows

A row is a profile, a signing policy and a population `users k`, at the endpoint cap and the row
price `Multi.Tables.rowPrice p l k` (the single-key certificate for the shared cap, the `2^ν` tier
for per-user caps). `radix` is `⌊2^208 √(6 (1 + 2^144 d + 2^-16))⌋` at that price, checked by a
cleared-denominator comparison; `aLo`, `aHi = aLo + 6` bracket `2^208 · coeffAt d`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec Stopped Curves Parallel.Certificate
open Multi.Tables (frac fits Bracket root_bracket frac_add natCast_mul_frac inv_pow_eq_frac
  rowPrice priceNum priceDen priceDen_ne_zero)
open scoped ENNReal

/-- `⌊2^208 √(6 (1 + 2^144 d + 2^-16))⌋` at the row price. -/
def radix : Profile → Policy → Fin 4 → ℕ
  | .standard, .shared => ![1282450948873836835032687536779343507277084600406823454553454038, 1282450948873836835032687536779343507277084600406823454553454038, 1282450948873836835032687536779343507277084600406823454553454038, 1282450948873836835032687536779343507277084600406823454553454038]
  | .standard, .perUser => ![5844438801039750427941758149737456102830517211819290611677064523, 30827069013874398466573359655687481308850603349031529060978916514, 118778612557767600385832581578739264290265648033816834909698643241, 372396110101338514380257504592558003397646000642112031010307476309]
  | .automated, .shared => ![1539552409483346968664741932548414941168407470019589484012800233, 1539552409483346968664741932548414941168407470019589484012800233, 1539552409483346968664741932548414941168407470019589484012800233, 1539552409483346968664741932548414941168407470019589484012800233]
  | .automated, .perUser => ![3426051815763142990970087127349448648347101108619189490350162855, 13077259196113822972639436084051205422280438114479349862409438694, 45315385229902815978690879319780343707580334546565721205462478682, 124522224229191946220792625680625806622350456939058184121991814508]

/-- Numerator of `6 (1 + 2^144 d + 2^-16)` over `radDen`. -/
def radNum (p : Profile) (l : Policy) (k : Fin 4) : ℕ :=
  6 * ((priceDen p l k + 2^144 * priceNum p l k) * 2^16 + priceDen p l k)

def radDen (p : Profile) (l : Policy) (k : Fin 4) : ℕ := priceDen p l k * 2^16

theorem radixTest (p : Profile) (l : Policy) :
    ∀ k : Fin 4, fits (radNum p l k) (radDen p l k) (radix p l k) = true := by
  cases p <;> cases l <;> decide +kernel

theorem radDen_ne_zero (p : Profile) (l : Policy) (k : Fin 4) : radDen p l k ≠ 0 :=
  Nat.mul_ne_zero (priceDen_ne_zero p l k) (by positivity)

theorem rad_eq (p : Profile) (l : Policy) (k : Fin 4) :
    6 * (1 + 2^144 * rowPrice p l k + (2^16)⁻¹) = frac (radNum p l k) (radDen p l k) := by
  have hd := priceDen_ne_zero p l k
  have h1 : (1 : ℝ≥0∞) = frac 1 1 := by simp [frac]
  have h2 : (2 : ℝ≥0∞) ^ 144 = ((2^144 : ℕ) : ℝ≥0∞) := by norm_cast
  rw [rowPrice, h1, h2, natCast_mul_frac, frac_add one_ne_zero hd, inv_pow_eq_frac,
    frac_add (Nat.mul_ne_zero one_ne_zero hd) (by positivity),
    show (6 : ℝ≥0∞) = ((6 : ℕ) : ℝ≥0∞) from Nat.cast_ofNat.symm, natCast_mul_frac]
  unfold radNum radDen
  simp only [one_mul, mul_one]

/-- Lower endpoint of `2^208 · coeffAt d` at the row price. -/
def aLo (p : Profile) (l : Policy) (k : Fin 4) : ℕ := 12 * 2^208 + 2^178 + 6 * radix p l k

def aHi (p : Profile) (l : Policy) (k : Fin 4) : ℕ := aLo p l k + 6

theorem coeff_bracket (p : Profile) (l : Policy) (k : Fin 4) :
    dyad (aLo p l k) 208 ≤ coeffAt (rowPrice p l k) ∧
      coeffAt (rowPrice p l k) ≤ dyad (aHi p l k) 208 := by
  have h12 : (12 : ℝ≥0∞) = dyad (12 * 2^208) 208 := by
    apply le_antisymm <;> unfold dyad <;> ennreal_num
  have h30 : ((2 : ℝ≥0∞)^30)⁻¹ = dyad (2^178) 208 := by
    apply le_antisymm <;> unfold dyad <;> ennreal_num
  have h (r : ℕ) : 12 + ((2 : ℝ≥0∞)^30)⁻¹ + 6 * dyad r 208 =
      dyad (12 * 2^208 + 2^178 + 6 * r) 208 := by
    rw [h12, h30, ← Nat.cast_ofNat (n := 6), dyad_mul, dyad_add, dyad_add]
  obtain ⟨hl, hu⟩ := root_bracket (radDen_ne_zero p l k) (radixTest p l k)
  rw [coeffAt, rad_eq]
  constructor
  · rw [aLo, ← h]
    gcongr
  · rw [aHi, aLo, show 12 * 2^208 + 2^178 + 6 * radix p l k + 6 =
      12 * 2^208 + 2^178 + 6 * (radix p l k + 1) by ring, ← h]
    gcongr

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
