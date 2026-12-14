module

public import Proof.Qrom.Multi.Curve
public import Proof.Quantum.Parallel.Certificate

@[expose] public section

/-!
# Integer brackets for the sixteen evaluated rows

A row is a profile, a signing policy and a population `users k`, at the endpoint cap
`cap p (users k) l` and the row price `rowPrice p l k` (the single-key certificate `d₁` for the
shared cap, the `2^ν` tier for per-user caps). Every radical of `alpha` and `beta` is bracketed in
units of `2^-208` by a cleared-denominator natural-number comparison checked by `decide +kernel`.
-/

namespace leanSphincs.QuantumGame.Multi.Tables

open Spec Stopped StaticWave Curves Parallel.Certificate
open scoped ENNReal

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
  | .standard, .shared => fun _ => 12395
  | .automated, .shared => fun _ => 13343
  | p, .perUser => tierNum p

def priceDen : Profile → Policy → Fin 4 → ℕ
  | .standard, .shared => fun _ => 10000 * 2^145
  | .automated, .shared => fun _ => 10000 * 2^144
  | p, .perUser => fun k => 1000 * 2^tierExp p k

theorem priceDen_ne_zero (p : Profile) (l : Policy) (k : Fin 4) : priceDen p l k ≠ 0 := by
  cases p <;> cases l <;> simp [priceDen]

/-- The price of a row: `d₁` for the shared cap, the `2^ν` tier for per-user caps. -/
noncomputable def rowPrice (p : Profile) (l : Policy) (k : Fin 4) : ℝ≥0∞ :=
  frac (priceNum p l k) (priceDen p l k)

/-- `c + W + D₀` over the common denominator `2^199`. -/
def staticNum : Profile → ℕ
  | .standard => 2 + 2^35 + (2^20 + 2^15 + 2^10) * 2^91
  | .automated => 2 * 2^8 + (2^28 + 2^23 + 2^18) * 2^91

theorem static_eq (p : Profile) :
    Parallel.commitment p + Parallel.truncation p = frac (staticNum p) (2^199) := by
  cases p <;>
    simp only [Parallel.commitment, Parallel.truncation, Wots.qromWotsLoss, Parallel.keys,
      windowLoss, staticNum, frac] <;>
    apply le_antisymm <;> ennreal_num

/-- Lower endpoints, in units of `2^-208`, of `f(d)`, `√(r x)`, `√(n (c+W+D₀))`, `√(C/2^256)`
and `√(C x)`. -/
structure Radicals where
  fresh : ℕ
  read : ℕ
  static : ℕ
  seed : ℕ
  pair : ℕ

def coeff : Profile → Policy → Fin 4 → Radicals
  | .standard, .shared => ![⟨271568272587493669336029042896962126918457, 48654481927171855000003185883026357116863485998, 760250619219682649128616268763193429981868970816725, 874928272257006795420482614, 63045226254601082834404524784395295173925902⟩,
    ⟨271568272587493669336029042896962126918457, 48654481927171855000003185883026357116863485998, 24328019815029844772115720600422189759419807066135208, 896363908176653833319751028044, 64589826605643835141932295044240847755425650887⟩,
    ⟨271568272587493669336029042896962126918457, 48654481927171855000003185883026357116863485998, 778496634080955032707703059213510072301433826116326684, 917877079223476293828483035954847, 66140013951404273165972474810565722568171646319131⟩,
    ⟨271568272587493669336029042896962126918457, 48654481927171855000003185883026357116863485998, 24911892290590561046646497894832322313645882435722453903, 939906129562090203400287571949172608, 67727374317745193196034006603552357875088283723883390⟩]
  | .standard, .perUser => ![⟨1237607774989404009421705100448659056653087, 1556943419602757867318743640166431206376915399882, 760250619219682649128616268763193429981868970816725, 874928272257006795420482614, 63045226254601082834404524784395295173925902⟩,
    ⟨6527885727294229828665040983389893762303067, 49822189427223666082510595529401925432341292407790, 24328019815029844772115720600422189759419807066135208, 896363908176653833319751028044, 64589826605643835141932295044240847755425650887⟩,
    ⟨25152349552584747531867554192918368370761074, 1594310061671155296338098768101525221647739548824056, 778496634080955032707703059213510072301433826116326684, 917877079223476293828483035954847, 66140013951404273165972474810565722568171646319131⟩,
    ⟨78857943666888332791637431451303085064639259, 51017921973476969419747215570222537868808878134503327, 24911892290590561046646497894832322313645882435722453903, 939906129562090203400287571949172608, 67727374317745193196034006603552357875088283723883390⟩]
  | .automated, .shared => ![⟨326011838183345801857899726066575278647595, 441149380981993292232826124912049488664887667047, 12164009907514922386057782318624246116235927750732477, 874928272257006795420482614, 63045226254601082834404524784395295173925902⟩,
    ⟨326011838183345801857899726066575278647595, 441149380981993292232826124912049488664887667047, 389248317040477516353849034195975875719549688023439279, 896363908176653833319751028044, 64589826605643835141932295044240847755425650887⟩,
    ⟨326011838183345801857899726066575278647595, 441149380981993292232826124912049488664887667047, 12455946145295280523323169094271228023025590016750056951, 917877079223476293828483035954847, 66140013951404273165972474810565722568171646319131⟩,
    ⟨326011838183345801857899726066575278647595, 441149380981993292232826124912049488664887667047, 398590276649448976746341411016679296736818880536001822463, 939906129562090203400287571949172608, 67727374317745193196034006603552357875088283723883390⟩]
  | .automated, .perUser => ![⟨725494212924823040005827127849213929762154, 14116780191195843885650268196251889017038163562555, 12164009907514922386057782318624246116235927750732477, 874928272257006795420482614, 63045226254601082834404524784395295173925902⟩,
    ⟨2769217224281132734877971385208439080811085, 451736966118259881170002269471752247908129928611268, 389248317040477516353849034195975875719549688023439279, 896363908176653833319751028044, 64589826605643835141932295044240847755425650887⟩,
    ⟨9595906040611677487236314833576698706885380, 14455582915784315974840984925819055571778541745720751, 12455946145295280523323169094271228023025590016750056951, 917877079223476293828483035954847, 66140013951404273165972474810565722568171646319131⟩,
    ⟨26368606633704467818226180121475445507804724, 462578653305098111187955296135669871482012139987209252, 398590276649448976746341411016679296736818880536001822463, 939906129562090203400287571949172608, 67727374317745193196034006603552357875088283723883390⟩]

theorem pairCount_eq (n : ℕ) : pairCount n = n * (n - 1) / 2 := Nat.choose_two_right n

/-- All five radical brackets of a row, as natural-number comparisons. -/
def coeffTest (p : Profile) (l : Policy) (k : Fin 4) : Bool :=
  let c := coeff p l k
  let n := users k
  fits (6 * (1 * priceDen p l k + priceNum p l k * 2^144)) (2^144 * priceDen p l k) c.fresh &&
  fits (readCount p n (rowCap p l k)) (2^144) c.read &&
  fits (n * staticNum p) (2^199) c.static &&
  fits (n * (n - 1) / 2) (2^256) c.seed &&
  fits (n * (n - 1) / 2) (2^144) c.pair

theorem coeffTest_valid (p : Profile) (l : Policy) : ∀ k : Fin 4, coeffTest p l k = true := by
  cases p <;> cases l <;> decide +kernel

theorem fresh_bracket (p : Profile) (l : Policy) (k : Fin 4) :
    Bracket (freshAmp (rowPrice p l k)) (coeff p l k).fresh := by
  have h := coeffTest_valid p l k
  simp only [coeffTest, Bool.and_eq_true] at h
  have hd := priceDen_ne_zero p l k
  rw [freshAmp, rowPrice, inv_pow_eq_frac, frac_add (by positivity) hd,
    show (6 : ℝ≥0∞) = ((6 : ℕ) : ℝ≥0∞) from Nat.cast_ofNat.symm, natCast_mul_frac]
  exact root_bracket (Nat.mul_ne_zero (by positivity) hd) h.1.1.1.1

theorem read_bracket (p : Profile) (l : Policy) (k : Fin 4) :
    Bracket (((readCount p (users k) (rowCap p l k) : ℝ≥0∞) / 2^144) ^ (2⁻¹ : ℝ))
      (coeff p l k).read := by
  have h := coeffTest_valid p l k
  simp only [coeffTest, Bool.and_eq_true] at h
  rw [natCast_div_pow]
  exact root_bracket (by positivity) h.1.1.1.2

theorem static_bracket (p : Profile) (l : Policy) (k : Fin 4) :
    Bracket (staticAmp p (users k)) (coeff p l k).static := by
  have h := coeffTest_valid p l k
  simp only [coeffTest, Bool.and_eq_true] at h
  rw [staticAmp, static_eq, natCast_mul_frac]
  exact root_bracket (by positivity) h.1.1.2

theorem seed_bracket (p : Profile) (l : Policy) (k : Fin 4) :
    Bracket (((pairCount (users k) : ℝ≥0∞) / 2^256) ^ (2⁻¹ : ℝ)) (coeff p l k).seed := by
  have h := coeffTest_valid p l k
  simp only [coeffTest, Bool.and_eq_true] at h
  rw [natCast_div_pow, pairCount_eq]
  exact root_bracket (by positivity) h.1.2

theorem pair_bracket (p : Profile) (l : Policy) (k : Fin 4) :
    Bracket (((pairCount (users k) : ℝ≥0∞) / 2^144) ^ (2⁻¹ : ℝ)) (coeff p l k).pair := by
  have h := coeffTest_valid p l k
  simp only [coeffTest, Bool.and_eq_true] at h
  rw [natCast_div_pow, pairCount_eq]
  exact root_bracket (by positivity) h.2

end leanSphincs.QuantumGame.Multi.Tables
