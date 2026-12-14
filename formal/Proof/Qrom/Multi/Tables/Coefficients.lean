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
  | .standard, .shared => fun _ => 4242
  | .automated, .shared => fun _ => 15668
  | p, .perUser => tierNum p

def priceDen : Profile → Policy → Fin 4 → ℕ
  | .standard, .shared => fun _ => 10000 * 2^160
  | .automated, .shared => fun _ => 10000 * 2^160
  | p, .perUser => fun k => 1000 * 2^tierExp p k

theorem priceDen_ne_zero (p : Profile) (l : Policy) (k : Fin 4) : priceDen p l k ≠ 0 := by
  cases p <;> cases l <;> simp [priceDen]

/-- The price of a row: `d₁` for the shared cap, the `2^ν` tier for per-user caps. -/
noncomputable def rowPrice (p : Profile) (l : Policy) (k : Fin 4) : ℝ≥0∞ :=
  frac (priceNum p l k) (priceDen p l k)

/-- `c + W + D₀ = 2 W + Kₚ J² x + D₀` over the common denominator `2^800`:
`2^(801 - w) + Kₚ 2^678 + 1[standard]` with `W = 2^-w`. -/
def staticNum : Profile → ℕ
  | .standard => 2^454 + (2^20 + 2^15 + 2^10) * 2^678 + 1
  | .automated => 2^464 + (2^30 + 2^25 + 2^20) * 2^678

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 20000 in
/-- The tiny losses `2^-347`, `2^-337` and `2^-800` are evaluated exactly. -/
theorem static_eq (p : Profile) :
    Parallel.commitment p + Parallel.truncation p = frac (staticNum p) (2^800) := by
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
  | .standard, .shared => ![⟨994719337778608963307640446198162790672, 199170769300526876928467793897808852440863198, 5939457962653770696317276522765742957573321759667, 874928272257006795420482614, 246270415057035479821892674939044121773148⟩,
    ⟨994719337778608963307640446198162790672, 199170769300526876928467793897808852440863198, 190062654804920662282152848728503774642346296309356, 896363908176653833319751028044, 252304010178296231023173027516565811544631448⟩,
    ⟨994719337778608963307640446198162790672, 199170769300526876928467793897808852440863198, 6082004953757461193028891159312120788555081481899406, 917877079223476293828483035954847, 258359429497672942054579979728772353781920493434⟩,
    ⟨994719337778608963307640446198162790672, 199170769300526876928467793897808852440863198, 194624158520238758176924517097987865233762607420781019, 939906129562090203400287571949172608, 264560055928692160922007838295126397949563608296419⟩]
  | .standard, .perUser => ![⟨5750188054828651796203053197732018300814, 6373464609067437626819185651259487209837012833, 5939457962653770696317276522765742957573321759667, 874928272257006795420482614, 246270415057035479821892674939044121773148⟩,
    ⟨42079972957041117975253182425338802109734, 203950867489890834606944205860355854725205519366, 190062654804920662282152848728503774642346296309356, 896363908176653833319751028044, 252304010178296231023173027516565811544631448⟩,
    ⟨180935626692708203756384966064445502410644, 6526427759676498358376862402839425547792307149163, 6082004953757461193028891159312120788555081481899406, 917877079223476293828483035954847, 258359429497672942054579979728772353781920493434⟩,
    ⟨640995448859254477621750971783855912286434, 208845688309647947207151929635089826674704998093596, 194624158520238758176924517097987865233762607420781019, 939906129562090203400287571949172608, 264560055928692160922007838295126397949563608296419⟩]
  | .automated, .shared => ![⟨1335399119337009021707223750688179359983, 2487754910569641592944003416479352983070505344, 190062654804920662282152848728503774642346296309356, 874928272257006795420482614, 246270415057035479821892674939044121773148⟩,
    ⟨1335399119337009021707223750688179359983, 2487754910569641592944003416479352983070505344, 6082004953757461193028891159312120788555081481899406, 896363908176653833319751028044, 252304010178296231023173027516565811544631448⟩,
    ⟨1335399119337009021707223750688179359983, 2487754910569641592944003416479352983070505344, 194624158520238758176924517097987865233762607420781019, 917877079223476293828483035954847, 258359429497672942054579979728772353781920493434⟩,
    ⟨1335399119337009021707223750688179359983, 2487754910569641592944003416479352983070505344, 6227973072647640261661584547135611687480403437464992633, 939906129562090203400287571949172608, 264560055928692160922007838295126397949563608296419⟩]
  | .automated, .perUser => ![⟨3976501943448273941386818553638004328307, 79608157137544060395911501572738292717154687784, 190062654804920662282152848728503774642346296309356, 874928272257006795420482614, 246270415057035479821892674939044121773148⟩,
    ⟨15913867984016927785229272208039724827269, 2547461028401388542963596189291198645137582295453, 6082004953757461193028891159312120788555081481899406, 896363908176653833319751028044, 252304010178296231023173027516565811544631448⟩,
    ⟨58198671383460296751613641391286567688901, 81518752908844432706406778936658159346472454364686, 194624158520238758176924517097987865233762607420781019, 917877079223476293828483035954847, 258359429497672942054579979728772353781920493434⟩,
    ⟨191688433654455603547810418437742825204289, 2608600093083021846584128541625540467835835477628890, 6227973072647640261661584547135611687480403437464992633, 939906129562090203400287571949172608, 264560055928692160922007838295126397949563608296419⟩]

theorem pairCount_eq (n : ℕ) : pairCount n = n * (n - 1) / 2 := Nat.choose_two_right n

/-- All five radical brackets of a row, as natural-number comparisons. -/
def coeffTest (p : Profile) (l : Policy) (k : Fin 4) : Bool :=
  let c := coeff p l k
  let n := users k
  fits (6 * (1 * priceDen p l k + priceNum p l k * 2^160)) (2^160 * priceDen p l k) c.fresh &&
  fits (readCount p n (rowCap p l k)) (2^160) c.read &&
  fits (n * staticNum p) (2^800) c.static &&
  fits (n * (n - 1) / 2) (2^256) c.seed &&
  fits (n * (n - 1) / 2) (2^160) c.pair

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
    Bracket (((readCount p (users k) (rowCap p l k) : ℝ≥0∞) / 2^160) ^ (2⁻¹ : ℝ))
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
    Bracket (((pairCount (users k) : ℝ≥0∞) / 2^160) ^ (2⁻¹ : ℝ)) (coeff p l k).pair := by
  have h := coeffTest_valid p l k
  simp only [coeffTest, Bool.and_eq_true] at h
  rw [natCast_div_pow, pairCount_eq]
  exact root_bracket (by positivity) h.2

end leanSphincs.QuantumGame.Multi.Tables
