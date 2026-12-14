module

public import Proof.Qrom.Multi.Tables.Coefficients
public import Proof.Qrom.Parallel.Tables.Enclosure

@[expose] public section

/-!
# Two-sided integer enclosure of a row of `rawAt`

`slope` and `offset` underestimate `2^208 α` and `2^208 β` by less than `1` and `4100`. With
`Certificate.low`/`high` this encloses `rawAt` at every width and depth of a row between two squares
of integers over `2^416`.
-/

namespace leanSphincs.QuantumGame.Multi.Tables

open Spec Stopped Curves Parallel.Certificate
open scoped ENNReal

theorem root_users (k : Fin 4) : (users k : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 ^ (5 * (k.val + 1)) := by
  have h : (users k : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ (5 * (k.val + 1))) ^ 2 := by
    rw [users, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    ring
  rw [h, Grades.rpow_inv_two_sq]

theorem two_div_pow80 : (2 : ℝ≥0∞) / 2^80 = dyad (2^129) 208 := by
  apply le_antisymm <;> unfold dyad <;> ennreal_num

theorem inv_pow44 : ((2 : ℝ≥0∞)^44)⁻¹ = dyad (2^164) 208 := by
  apply le_antisymm <;> unfold dyad <;> ennreal_num

theorem key_term (m : ℕ) :
    2 * ((2 : ℝ≥0∞)^m + 1) / 2^128 = dyad (2 * (2^m * 2^80 + 2^80)) 208 := by
  rw [dyad, show 2 * (2^m * 2^80 + 2^80) = 2 * (2^m + 1) * 2^80 by ring,
    show 208 = 128 + 80 from rfl, pow_add]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]

def slope (p : Profile) (l : Policy) (k : Fin 4) : ℕ :=
  (coeff p l k).fresh + 2^129 + 2 * (2^(5 * (k.val + 1)) * 2^80 + 2^80)

def offset (p : Profile) (l : Policy) (k : Fin 4) : ℕ :=
  let c := coeff p l k
  4096 * c.fresh + 2^164 + c.read + c.static + c.seed + c.pair

theorem alpha_bracket (p : Profile) (l : Policy) (k : Fin 4) :
    Bracket (alpha (users k) (rowPrice p l k)) (slope p l k) := by
  have h (n : ℕ) : dyad n 208 + 2 / 2^80 + 2 * ((users k : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 1) / 2^128 =
      dyad (n + 2^129 + 2 * (2^(5 * (k.val + 1)) * 2^80 + 2^80)) 208 := by
    rw [root_users, two_div_pow80, key_term, dyad_add, dyad_add]
  obtain ⟨hl, hu⟩ := fresh_bracket p l k
  constructor
  · rw [slope, ← h, alpha]
    gcongr
  · rw [slope, show (coeff p l k).fresh + 2^129 + 2 * (2^(5 * (k.val + 1)) * 2^80 + 2^80) + 1 =
      (coeff p l k).fresh + 1 + 2^129 + 2 * (2^(5 * (k.val + 1)) * 2^80 + 2^80) by ring,
      ← h, alpha]
    gcongr

theorem beta_bracket (p : Profile) (l : Policy) (k : Fin 4) :
    dyad (offset p l k) 208 ≤ beta p (users k) (rowCap p l k) (rowPrice p l k) ∧
      beta p (users k) (rowCap p l k) (rowPrice p l k) ≤ dyad (offset p l k + 4100) 208 := by
  have h (f r c s t : ℕ) : 4096 * dyad f 208 + (2^44)⁻¹ + dyad r 208 + dyad c 208 +
      dyad s 208 + dyad t 208 = dyad (4096 * f + 2^164 + r + c + s + t) 208 := by
    rw [inv_pow44, ← Nat.cast_ofNat (n := 4096), dyad_mul, dyad_add, dyad_add, dyad_add,
      dyad_add, dyad_add]
  obtain ⟨fl, fu⟩ := fresh_bracket p l k
  obtain ⟨rl, ru⟩ := read_bracket p l k
  obtain ⟨cl, cu⟩ := static_bracket p l k
  obtain ⟨sl, su⟩ := seed_bracket p l k
  obtain ⟨tl, tu⟩ := pair_bracket p l k
  constructor
  · rw [offset, ← h, beta]
    gcongr
  · have e : offset p l k + 4100 = 4096 * ((coeff p l k).fresh + 1) + 2^164 +
        ((coeff p l k).read + 1) + ((coeff p l k).static + 1) + ((coeff p l k).seed + 1) +
        ((coeff p l k).pair + 1) := by
      unfold offset; ring
    rw [e, ← h, beta]
    gcongr

/-- Integer lower amplitude in units of `2^-208`. -/
def loAmp (p : Profile) (l : Policy) (k : Fin 4) (P q : ℕ) : ℕ :=
  low q (P * slope p l k ^ 2) (window p P q) (offset p l k)

/-- Integer upper amplitude in units of `2^-208`. -/
def hiAmp (p : Profile) (l : Policy) (k : Fin 4) (P q : ℕ) : ℕ :=
  high q (P * (slope p l k + 1) ^ 2) (window p P q) (offset p l k + 4100)

/-- The row value of `rawAt`: endpoint population, cap and price. -/
noncomputable def rowRaw (p : Profile) (l : Policy) (k : Fin 4) (P q : ℕ) : ℝ≥0∞ :=
  rawAt p (users k) (rowCap p l k) P q (rowPrice p l k)

theorem enclose (p : Profile) (l : Policy) (k : Fin 4) (P q : ℕ) :
    dyad (loAmp p l k P q ^ 2) 416 ≤ rowRaw p l k P q ∧
      rowRaw p l k P q ≤ dyad (hiAmp p l k P q ^ 2) 416 := by
  obtain ⟨al, au⟩ := alpha_bracket p l k
  obtain ⟨bl, bu⟩ := beta_bracket p l k
  obtain ⟨sl, su⟩ := radical (window p P q) 208
  have tl := (radical (P * slope p l k ^ 2) 208).1
  have tu := (radical (P * (slope p l k + 1) ^ 2) 208).2
  rw [← products] at tl tu
  have ml := tl.trans (mul_le_mul_right al _)
  have mu := (mul_le_mul_right au ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ))).trans tu
  rw [rowRaw, rawAt_eq, scanAmp, window_eq, show 416 = 2*208 by rfl, ← dyad_sq, ← dyad_sq]
  unfold loAmp low hiAmp high
  constructor <;> rw [← dyad_add, ← dyad_add, ← dyad_mul] <;> gcongr

theorem rowRaw_le {p : Profile} {l : Policy} {k : Fin 4} {P q n e : ℕ}
    (h : hiAmp p l k P q ^ 2 * 2^e ≤ n * 2^416) : rowRaw p l k P q ≤ dyad n e :=
  (enclose p l k P q).2.trans (dyad_le.mpr h)

theorem lt_rowRaw {p : Profile} {l : Policy} {k : Fin 4} {P q n e : ℕ}
    (h : n * 2^416 < loAmp p l k P q ^ 2 * 2^e) : dyad n e < rowRaw p l k P q :=
  lt_of_lt_of_le (dyad_lt.mpr h) (enclose p l k P q).1

/-! ### Rows of the certified curve -/

theorem users_pos (k : Fin 4) : 0 < users k := by
  unfold users
  positivity

theorem rowPrice_shared (p : Profile) (k : Fin 4) : rowPrice p .shared k = priceBound p := by
  cases p <;> simp only [rowPrice, priceNum, priceDen, frac, priceBound] <;>
    apply le_antisymm <;> ennreal_num

theorem rowPrice_perUser (p : Profile) (k : Fin 4) : rowPrice p .perUser k = tierPrice p k := by
  simp only [rowPrice, frac, priceNum, priceDen, tierPrice, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

theorem cap_mono (p : Profile) (l : Policy) {n n' : ℕ} (h : n ≤ n') : cap p n l ≤ cap p n' l := by
  cases l
  · exact le_rfl
  · exact Nat.mul_le_mul_right _ h

/-- At the endpoint population and cap, the certified curve is the row value. -/
theorem raw_row (p : Profile) (l : Policy) (k : Fin 4) (P q : ℕ) :
    raw p (users k) (cap p (users k) l) P q = rowRaw p l k P q := by
  cases l
  · rw [raw, rowRaw, rowCap, cap, certPrice_shared p (users_pos k), rowPrice_shared]
  · rw [raw, rowRaw, rowCap, cap, rowPrice_perUser]
    exact congrArg (rawAt p _ _ P q) (certPrice_perUser p k)

theorem certPrice_le_row (p : Profile) (l : Policy) (k : Fin 4) {n : ℕ} (hn : 0 < n)
    (hu : n ≤ users k) : certPrice p n (cap p n l) ≤ rowPrice p l k := by
  cases l
  · rw [cap, certPrice_shared p hn, rowPrice_shared]
  · rw [rowPrice_perUser]
    exact certPrice_le_tierPrice p k hu _

/-- Every smaller positive population, at its own cap under the same policy, is below the row. -/
theorem raw_le_row (p : Profile) (l : Policy) (k : Fin 4) {n P q : ℕ} (hn : 0 < n)
    (hu : n ≤ users k) : raw p n (cap p n l) P q ≤ rowRaw p l k P q :=
  rawAt_mono p hu (cap_mono p l hu) le_rfl le_rfl (certPrice_le_row p l k hn hu)

theorem rowRaw_mono (p : Profile) (l : Policy) (k : Fin 4) {P q P' q' : ℕ} (hw : P*q ≤ P'*q')
    (hq : q ≤ q') : rowRaw p l k P q ≤ rowRaw p l k P' q' :=
  rawAt_mono p le_rfl le_rfl hw hq le_rfl

end leanSphincs.QuantumGame.Multi.Tables
