module

public import Proof.Qrpm.Multi.FloorSwitch

@[expose] public section

/-!
# The closed square-root ledger of the joint game, before rounding

Scalar arithmetic only. `u = 2^-144`, `W = m q`, `x = q √m`, `L = limit p`,
`t = attempts p n B`, `Kp = reads p n B`; all counts at their majorants `R = roundBound n`,
`N = trialBound n`, `D₀ = labelBound n`, `#Single = singleBound n`, `M_n = edgeBound n`,
`N_n = requestBound n`. The rows of `ledger p n B m q d` are the §8 table, in order:

| stage | amplitude |
|---|---|
| two switches and public fields | `H(δS, βS) + H(δR, βR) + √(C u)` (`switchRow`) |
| static truncation and change of variables | `√E_stat` (`staticRow`) |
| projection | `√E_proj` (`projectionRow`) |
| grouped hidden graph | `12 x / 2^72 + √(Kp u)` (`groupedRow`, `grouped_le`) |
| physical cut, both comparisons | `2 S + √E_cut`, `S = √((96 W + 16 Kp + 18 t) L u)` (`cutRow`) |
| contact | `√((6 W + Kp) u)` (`contactRow`) |
| joint sectors | `√E_book` (`sectorRow`) |
| surviving bank and judge | `(6 x + 4096) √(6 (u + d + 2^-160)) + 2^-42 + t fSign` (`bankRow`) |

`ledger_le_ampAt`: at `0 < n ≤ 2^40` and `d ≤ certPrice p n B` the sum is at most
`ampAt p n m q d = a(d) x / 2^72 + 23 √(W L u) + 2^-28 √n`, for every width and depth. The depth
coefficient is exactly `12 + 2^-30 + 6 · 2^72 √(6 (u + d + 2^-160))` (`depth_split`), the work
coefficient `2 √96 + √6 ≤ 23` with `L ≥ 1`, and the fixed terms are below `2^-28 √n`.
`ledger_sq_le_rawAt`, `le_rawAt`, `le_curve`: the squared forms, across both guards of `rawAt`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 600
set_option maxRecDepth 20000

/-- `√(W L u)`: the work amplitude of `ampAt` without its coefficient `23`. -/
def workAmp (p : Profile) (m q : ℕ) : ℝ≥0∞ :=
  (((m * q * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹) ^ (2⁻¹ : ℝ)

/-- `√(Kp u)`. -/
def readsAmp (p : Profile) (n B : ℕ) : ℝ≥0∞ :=
  ((reads p n B : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹) ^ (2⁻¹ : ℝ)

/-- `S = √((96 W + 16 Kp + 18 t) L u)`, one physical scan comparison. -/
def scanAmp (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  ((((96 * (m * q) + 16 * reads p n B + 18 * attempts p n B) * limit p : ℕ) : ℝ≥0∞) *
    ((2 : ℝ≥0∞) ^ 144)⁻¹) ^ (2⁻¹ : ℝ)

/-- Static truncation and change of variables: `√E_stat`. -/
def staticRow (p : Profile) (n : ℕ) : ℝ≥0∞ := staticCost p n (roundBound n) ^ (2⁻¹ : ℝ)

/-- Projection: `√E_proj`. -/
def projectionRow (p : Profile) (n : ℕ) : ℝ≥0∞ :=
  projectionCost p n (singleBound n) ^ (2⁻¹ : ℝ)

/-- Grouped hidden graph: `12 q √m / 2^72 + √(Kp u)`. -/
def groupedRow (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  12 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) / 2 ^ 72 + readsAmp p n B

/-- Physical cut, both comparisons: `2 S + √E_cut`. -/
def cutRow (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  2 * scanAmp p n B m q + cutCeiling n (roundBound n) (labelBound n) ^ (2⁻¹ : ℝ)

/-- Contact: `√((6 W + Kp) u)`. -/
def contactRow (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  ((6 * ((m * q : ℕ) : ℝ≥0∞) + reads p n B) * ((2 : ℝ≥0∞) ^ 144)⁻¹) ^ (2⁻¹ : ℝ)

/-- Joint sectors: `√E_book`. -/
def sectorRow (p : Profile) (n : ℕ) : ℝ≥0∞ :=
  bookCost p n (roundBound n) (trialBound n) (labelBound n) (singleBound n) ^ (2⁻¹ : ℝ)

/-- Surviving bank and judge: `(6 q √m + 4096) √(6 (u + d + 2^-160)) + 2^-42 + t fSign`. -/
def bankRow (p : Profile) (n B m q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  (6 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) + 4096) * Parallel.Qrpm.portRateAt d +
    ((2 : ℝ≥0∞) ^ 42)⁻¹ + attempts p n B * fSign p

/-- **The §8 square-root ledger.** -/
def ledger (p : Profile) (n B m q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  switchRow p n B m q (edgeBound n) (requestBound n) + staticRow p n + projectionRow p n +
    groupedRow p n B m q + cutRow p n B m q + contactRow p n B m q + sectorRow p n +
    bankRow p n B m q d

/-! ## Row estimates -/

section rows

variable (p : Profile) {n : ℕ} (B m q : ℕ)

theorem staticRow_le (hn : n ≤ 2 ^ 40) :
    staticRow p n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 39)⁻¹ :=
  (ENNReal.rpow_le_rpow (staticCost_le p le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

theorem projectionRow_le (hn : n ≤ 2 ^ 40) :
    projectionRow p n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 33)⁻¹ :=
  (ENNReal.rpow_le_rpow (projectionCost_le p le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

theorem sectorRow_le (h0 : 0 < n) (hn : n ≤ 2 ^ 40) :
    sectorRow p n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 30)⁻¹ :=
  (ENNReal.rpow_le_rpow (bookCost_le p h0 le_rfl le_rfl le_rfl le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

theorem cutCeiling_root_le (hn : n ≤ 2 ^ 40) :
    cutCeiling n (roundBound n) (labelBound n) ^ (2⁻¹ : ℝ) ≤
      (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 33)⁻¹ :=
  (ENNReal.rpow_le_rpow (cutCeiling_le le_rfl le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

/-- `√(Kp u) ≤ 2^-48 √n`. -/
theorem readsAmp_le (h0 : 0 < n) :
    readsAmp p n B ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 48)⁻¹ := by
  have h : (reads p n B : ℝ≥0∞) ≤ n * 2 ^ 47 := by exact_mod_cast reads_le p B h0
  unfold readsAmp
  calc _ ≤ ((n : ℝ≥0∞) * (2 ^ 47 * ((2 : ℝ≥0∞) ^ 144)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [← mul_assoc]; gcongr
    _ ≤ _ := root_users_le (by ennreal_num)

/-- **The grouped hidden comparison**: `√(4 · 6 q · μ) + √ν` with quantum weight `μ ≤ 6 W u` and
classical read weight `ν ≤ Kp u` is the grouped row `12 q √m / 2^72 + √(Kp u)`. -/
theorem grouped_le {μ ν : ℝ≥0∞} (hμ : μ ≤ 6 * ((m * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹)
    (hν : ν ≤ (reads p n B : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹) :
    (4 * (6 * (q : ℝ≥0∞)) * μ) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) ≤ groupedRow p n B m q := by
  unfold groupedRow readsAmp
  refine add_le_add (root_le_of_le_sq ?_) (ENNReal.rpow_le_rpow hν (by norm_num))
  have hm : ((m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ 2 = m := Grades.sq_rpow_inv_two _
  have hu : ((2 : ℝ≥0∞) ^ 144)⁻¹ = (((2 : ℝ≥0∞) ^ 72)⁻¹) ^ 2 := by
    rw [← ENNReal.inv_pow, ← pow_mul]
  calc 4 * (6 * (q : ℝ≥0∞)) * μ ≤
        4 * (6 * (q : ℝ≥0∞)) * (6 * ((m * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹) := by gcongr
    _ = _ := by
        simp only [div_eq_mul_inv, mul_pow, hm, hu]
        push_cast
        ring

/-- `S ≤ √96 √(W L u) + 2^-41 √n`, using `(16 Kp + 18 t) L ≤ n 2^62`. -/
theorem scanAmp_le (h0 : 0 < n) :
    scanAmp p n B m q ≤ 49 / 5 * workAmp p m q + (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 41)⁻¹ := by
  have hK := reads_mul_limit_le p B h0
  have ht := attempts_mul_limit_le p n B
  have hc : ((96 * (m * q) + 16 * reads p n B + 18 * attempts p n B) * limit p : ℕ) ≤
      96 * (m * q * limit p) + n * 2 ^ 62 := by
    have e : (96 * (m * q) + 16 * reads p n B + 18 * attempts p n B) * limit p =
        96 * (m * q * limit p) + (16 * (reads p n B * limit p) +
          18 * (attempts p n B * limit p)) := by ring
    rw [e]
    have : 16 * (reads p n B * limit p) + 18 * (attempts p n B * limit p) ≤ n * 2 ^ 62 := by
      have e2 : n * 2 ^ 62 = 16 * (n * 2 ^ 57) + 18 * (n * 2 ^ 36) +
          (n * 2 ^ 62 - (16 * (n * 2 ^ 57) + 18 * (n * 2 ^ 36))) := by
        have : 16 * (n * 2 ^ 57) + 18 * (n * 2 ^ 36) ≤ n * 2 ^ 62 := by
          have : 16 * (n * 2 ^ 57) + 18 * (n * 2 ^ 36) = n * (16 * 2 ^ 57 + 18 * 2 ^ 36) := by ring
          rw [this]; gcongr; norm_num
        omega
      omega
    omega
  have hc' : ((((96 * (m * q) + 16 * reads p n B + 18 * attempts p n B) * limit p : ℕ)) :
      ℝ≥0∞) ≤ 96 * ((m * q * limit p : ℕ) : ℝ≥0∞) + n * 2 ^ 62 := by
    exact_mod_cast hc
  unfold scanAmp
  calc _ ≤ ((96 * ((m * q * limit p : ℕ) : ℝ≥0∞) + n * 2 ^ 62) *
          ((2 : ℝ≥0∞) ^ 144)⁻¹) ^ (2⁻¹ : ℝ) := by gcongr
    _ ≤ (96 * (((m * q * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹)) ^ (2⁻¹ : ℝ) +
          ((n : ℝ≥0∞) * (2 ^ 62 * ((2 : ℝ≥0∞) ^ 144)⁻¹)) ^ (2⁻¹ : ℝ) := by
        have e : (96 * ((m * q * limit p : ℕ) : ℝ≥0∞) + n * 2 ^ 62) * ((2 : ℝ≥0∞) ^ 144)⁻¹ =
            96 * (((m * q * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹) +
              (n : ℝ≥0∞) * (2 ^ 62 * ((2 : ℝ≥0∞) ^ 144)⁻¹) := by ring
        rw [e]; exact root_add_le _ _
    _ ≤ _ := by
        rw [root_mul]
        exact add_le_add (mul_le_mul' (root_le_of_le_sq (by ennreal_num)) le_rfl)
          (root_users_le (by ennreal_num))

/-- `√((6 W + Kp) u) ≤ √6 √(W L u) + 2^-48 √n`, as `L ≥ 1`. -/
theorem contactRow_le (h0 : 0 < n) :
    contactRow p n B m q ≤
      4899 / 2000 * workAmp p m q + (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 48)⁻¹ := by
  have hW : ((m * q : ℕ) : ℝ≥0∞) ≤ ((m * q * limit p : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (one_le_limit p)
  unfold contactRow
  rw [add_mul]
  refine (root_add_le _ _).trans (add_le_add ?_ (readsAmp_le p B h0))
  calc _ ≤ (6 * (((m * q * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [← mul_assoc]; gcongr
    _ = (6 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * workAmp p m q := root_mul _ _
    _ ≤ _ := by gcongr; exact root_six_le

/-- `t fSign ≤ 2^-45 √n` below `2^40` keys. -/
theorem fee_le (hn : n ≤ 2 ^ 40) :
    (attempts p n B : ℝ≥0∞) * fSign p ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 45)⁻¹ :=
  calc _ ≤ (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 65)⁻¹ := attempts_mul_fSign_le p n B
    _ ≤ ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * 2 ^ 20) * ((2 : ℝ≥0∞) ^ 65)⁻¹ := by
        gcongr; exact natCast_le_root hn
    _ = (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2 ^ 20 * ((2 : ℝ≥0∞) ^ (20 + 45))⁻¹) := by ring
    _ = _ := by rw [pow_mul_inv_pow]

end rows

/-! ## The ledger against the curve's amplitude -/

/-- **§8: the ledger is at most `ampAt`** at `0 < n ≤ 2^40` and any price `d ≤ certPrice p n B`,
for all widths and depths. -/
theorem ledger_le_ampAt (p : Profile) {n B m q : ℕ} {d : ℝ≥0∞} (h0 : 0 < n) (hn : n ≤ 2 ^ 40)
    (hd : d ≤ certPrice p n B) : ledger p n B m q d ≤ ampAt p n m q d := by
  have hr : 1 ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) := one_le_root h0
  have he := entry_le_certPrice p hn hd
  set x := (q : ℝ≥0∞) * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) with hx
  set w := workAmp p m q with hw
  set r := (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) with hrr
  set ρ := Parallel.Qrpm.portRateAt d with hρ
  have hS := switchRow_le p (B := B) (m := m) (q := q) h0 hn (M := edgeBound n)
    (Nr := requestBound n) le_rfl le_rfl
  have hscan := scanAmp_le p B m q h0
  have hbank : bankRow p n B m q d ≤ 6 * x * ρ + (((2 : ℝ≥0∞) ^ 49)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹) +
      r * ((2 : ℝ≥0∞) ^ 45)⁻¹ := by
    unfold bankRow
    rw [add_mul]
    calc 6 * x * ρ + 4096 * ρ + ((2 : ℝ≥0∞) ^ 42)⁻¹ + attempts p n B * fSign p ≤
        6 * x * ρ + ((2 : ℝ≥0∞) ^ 49)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹ + r * ((2 : ℝ≥0∞) ^ 45)⁻¹ := by
          exact add_le_add (add_le_add (add_le_add le_rfl he) le_rfl) (fee_le p B hn)
      _ = _ := by ring
  have hconst : ((2 : ℝ≥0∞) ^ 49)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹ ≤
      r * (((2 : ℝ≥0∞) ^ 49)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹) :=
    le_mul_of_one_le_left zero_le hr
  unfold ledger cutRow groupedRow
  calc _ ≤ (((2 : ℝ≥0∞) ^ 30)⁻¹ * x / 2 ^ 72 + r * ((2 : ℝ≥0∞) ^ 51)⁻¹) +
        r * ((2 : ℝ≥0∞) ^ 39)⁻¹ + r * ((2 : ℝ≥0∞) ^ 33)⁻¹ +
        (12 * x / 2 ^ 72 + r * ((2 : ℝ≥0∞) ^ 48)⁻¹) +
        (2 * (49 / 5 * w + r * ((2 : ℝ≥0∞) ^ 41)⁻¹) + r * ((2 : ℝ≥0∞) ^ 33)⁻¹) +
        (4899 / 2000 * w + r * ((2 : ℝ≥0∞) ^ 48)⁻¹) + r * ((2 : ℝ≥0∞) ^ 30)⁻¹ +
        (6 * x * ρ + r * (((2 : ℝ≥0∞) ^ 49)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹) +
          r * ((2 : ℝ≥0∞) ^ 45)⁻¹) := by
        refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add hS (staticRow_le p hn)) (projectionRow_le p hn))
          (add_le_add le_rfl (readsAmp_le p B h0)))
          (add_le_add (mul_le_mul' le_rfl hscan) (cutCeiling_root_le hn)))
          (contactRow_le p B m q h0)) (sectorRow_le p h0 hn)) ?_
        exact hbank.trans (by gcongr)
    _ = (12 * x / 2 ^ 72 + ((2 : ℝ≥0∞) ^ 30)⁻¹ * x / 2 ^ 72 + 6 * x * ρ) +
        (2 * (49 / 5) + 4899 / 2000) * w +
        r * (((2 : ℝ≥0∞) ^ 51)⁻¹ + ((2 : ℝ≥0∞) ^ 39)⁻¹ + ((2 : ℝ≥0∞) ^ 33)⁻¹ +
          ((2 : ℝ≥0∞) ^ 48)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 41)⁻¹ + ((2 : ℝ≥0∞) ^ 33)⁻¹ +
          ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 30)⁻¹ +
          (((2 : ℝ≥0∞) ^ 49)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹) + ((2 : ℝ≥0∞) ^ 45)⁻¹) := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ (12 * x / 2 ^ 72 + ((2 : ℝ≥0∞) ^ 30)⁻¹ * x / 2 ^ 72 + 6 * x * ρ) + 23 * w +
        r * ((2 : ℝ≥0∞) ^ 28)⁻¹ := by
        gcongr
        · ennreal_num
        · ennreal_num
    _ = ampAt p n m q d := by
        rw [ampAt, depth_split]
        rfl

/-- **§8: the squared ledger is at most `rawAt`** in the useful range. -/
theorem ledger_sq_le_rawAt (p : Profile) {n B m q : ℕ} {d : ℝ≥0∞} (h0 : 0 < n)
    (hn : n ≤ 2 ^ 40) (hw : m * q ≤ 2 ^ 135) (hd : d ≤ certPrice p n B) :
    ledger p n B m q d ^ 2 ≤ rawAt p n B m q d := by
  rw [rawAt_of_range p B d h0 hn hw]
  exact pow_le_pow_left' (ledger_le_ampAt p h0 hn hd) 2

/-- **The reduction to `rawAt` across both guards**: a probability at most one, zero without
keys, whose square root is at most the ledger in the useful range is at most `rawAt`. -/
theorem le_rawAt (p : Profile) {n B m q : ℕ} {d : ℝ≥0∞} {win : ℝ≥0∞}
    (hd : d ≤ certPrice p n B) (h1 : win ≤ 1) (hzero : n = 0 → win = 0)
    (h : 0 < n → n ≤ 2 ^ 40 → m * q ≤ 2 ^ 135 → win ^ (2⁻¹ : ℝ) ≤ ledger p n B m q d) :
    win ≤ rawAt p n B m q d := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [hzero h0]; exact zero_le
  by_cases hr : n ≤ 2 ^ 40 ∧ m * q ≤ 2 ^ 135
  · exact (le_sq_of_root_le (h h0 hr.1 hr.2)).trans (ledger_sq_le_rawAt p h0 hr.1 hr.2 hd)
  · rcases not_and_or.1 hr with h' | h'
    · rw [rawAt_users p B m q d (not_le.1 h')]; exact h1
    · rw [rawAt_work p B d h0 (not_le.1 h')]; exact h1

/-- **The reduction to the curve**: the same hypotheses give `win ≤ curve p n B m q`. -/
theorem le_curve (p : Profile) {n B m q : ℕ} {d : ℝ≥0∞} {win : ℝ≥0∞}
    (hd : d ≤ certPrice p n B) (h1 : win ≤ 1) (hzero : n = 0 → win = 0)
    (h : 0 < n → n ≤ 2 ^ 40 → m * q ≤ 2 ^ 135 → win ^ (2⁻¹ : ℝ) ≤ ledger p n B m q d) :
    win ≤ curve p n B m q :=
  (le_min h1 (le_rawAt p hd h1 hzero h)).trans (le_curve_of_price p n B m q hd)

end
end leanSphincs.QuantumGame.Multi.Qrpm
