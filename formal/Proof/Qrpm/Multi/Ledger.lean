module

public import Proof.Qrpm.Multi.FloorSwitch

@[expose] public section

/-!
# The closed square-root ledger of the joint game, before rounding

Scalar arithmetic only. `u = 2^-160`, `x = q √m`, `W = m' q'`, `L = limit p`,
`t = attempts p n B`, `Kp = reads p n B`, `G = 1024`; all counts at their majorants
`R = roundBound n`, `Nₜ = trialBound n`, `D = labelBound n`, `S = singleBound n`,
`M = edgeBound n`, `Y = requestBound n`. The rows of `ledger2 p n B m q m' q' d` are the §7 sum,
in order, with the depth rows (switch, grouped, bank) at `(m, q)` and the work rows (cut,
contact) at `(m', q')`:

| stage | amplitude |
|---|---|
| two switches and public fields | `H(δS, βS) + H(δR, βR) + √(C u)` (`switchRow`) |
| static truncation and change of variables | `√E_static` (`staticRow`) |
| projection | `√E_proj` (`projectionRow`) |
| grouped hidden graph | `12 √2 x / 2^80 + √(2 Kp u)` (`groupedRow`, `grouped_le`) |
| physical cut, both comparisons | `2 Sscan + √E_cut`, `Sscan = √((6 G W + G Kp + 38 t) L u)` (`cutRow`) |
| contact | `√(2 (6 W + Kp) u)` (`contactRow`) |
| joint sectors | `√E_book` (`sectorRow`) |
| surviving bank and judge | `(6 x + 4096) √(6 (u + d + 2^-168)) + 2^-100 + t fSign` (`bankRow`) |

`ledger2_le_ampAt2`: at `0 < n ≤ 2^40` and `d ≤ certPrice p n B` the sum is at most
`ampAt2 p n m q m' q' d + extraFee p n B`. The amplitude `ampAt2` charges `a(d) x / 2^80` for depth,
`161 √(W L u)` for work, and `wideFloor p √n` (`2^-37 √n` standard, `2^-39 √n` automated) for
the fixed terms. The depth coefficient is exactly
`17 + 2^-25 + 6 · 2^80 √(6 (u + d + 2^-168))` (`depth_split`; `12 √2 ≤ 17`) and the work
coefficient uses `2 √(6 G) + √12 ≤ 161` with `L ≥ 1`. When `B ≤ n p.limit` the fixed terms
cover all signing fees; otherwise `extraFee` charges `B fSign`.

For a wide adversary with `d` rounds and `W` slots, `wledger` takes the depth rows at `(d W, 1)` and
the work rows at `(W, 1)`; `le_wrawAt` gives the squared bound across both guards of
`wamendedRaw`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 600
set_option maxRecDepth 20000

/-- `√(W L u)`: the work amplitude of `ampAt` without its coefficient `161`. -/
def workAmp (p : Profile) (m q : ℕ) : ℝ≥0∞ :=
  (((m * q * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- `√(2 Kp u)`: the classical reads at hidden mass `κ = 2 u`. -/
def readsAmp (p : Profile) (n B : ℕ) : ℝ≥0∞ :=
  ((reads p n B : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ)

/-- `Sscan = √((6 G W + G Kp + 38 t) L u)`, one physical scan comparison, `G = 1024`. -/
def scanAmp (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  ((((6144 * (m * q) + 1024 * reads p n B + 38 * attempts p n B) * limit p : ℕ) : ℝ≥0∞) *
    ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- Static truncation and change of variables: `√E_static`. -/
def staticRow (p : Profile) (n : ℕ) : ℝ≥0∞ := staticCost p n (roundBound n) ^ (2⁻¹ : ℝ)

/-- Projection: `√E_proj`. -/
def projectionRow (p : Profile) (n : ℕ) : ℝ≥0∞ :=
  projectionCost p n (singleBound n) ^ (2⁻¹ : ℝ)

/-- Grouped hidden graph: `12 √2 q √m / 2^80 + √(2 Kp u)`. -/
def groupedRow (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  12 * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) / 2 ^ 80 + readsAmp p n B

/-- Physical cut, both comparisons: `2 Sscan + √E_cut`. -/
def cutRow (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  2 * scanAmp p n B m q + cutCeiling n (roundBound n) (labelBound n) ^ (2⁻¹ : ℝ)

/-- Contact: `√(2 (6 W + Kp) u)`. -/
def contactRow (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  ((6 * ((m * q : ℕ) : ℝ≥0∞) + reads p n B) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ)

/-- Joint sectors: `√E_book`. -/
def sectorRow (p : Profile) (n : ℕ) : ℝ≥0∞ :=
  bookCost p n (roundBound n) (trialBound n) (labelBound n) (singleBound n) ^ (2⁻¹ : ℝ)

/-- Surviving bank and judge: `(6 q √m + 4096) √(6 (u + d + 2^-168)) + 2^-100 + t fSign`. -/
def bankRow (p : Profile) (n B m q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  (6 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) + 4096) * Parallel.Qrpm.portRateAt d +
    ((2 : ℝ≥0∞) ^ 100)⁻¹ + attempts p n B * fSign p

/-- The ledger with the depth rows (switches, grouped graph, bank) at `(m, q)` and the work rows
(cut, contact) at `(m', q')`. -/
def ledger2 (p : Profile) (n B m q m' q' : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  switchRow p n B m q (edgeBound n) (requestBound n) + staticRow p n + projectionRow p n +
    groupedRow p n B m q + cutRow p n B m' q' + contactRow p n B m' q' + sectorRow p n +
    bankRow p n B m q d

/-- **The ledger of rounds of any width**: `d` rounds and `W` slots in all; the depth rows at
`(d W, 1)`, the work rows at `(W, 1)`. -/
def wledger (p : Profile) (n B d W : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ := ledger2 p n B (d * W) 1 W 1 x

/-- The signing fee outside the range covered by the fixed amplitude. -/
def extraFee (p : Profile) (n B : ℕ) : ℝ≥0∞ :=
  if B ≤ n * p.limit then 0 else (B : ℝ≥0∞) * fSign p

/-- The guarded squared amplitude of rounds of any width, with the extra signing fee: `1`
beyond `2^40` keys or `2^151` slots. -/
def wamendedRaw (p : Profile) (n B d W : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  if n = 0 then 0 else if 2^40 < n ∨ 2^151 < W then 1 else
    (ampAt2 p n (d * W) 1 W 1 x + extraFee p n B) ^ 2

/-! ## Row estimates -/

section rows

variable (p : Profile) {n : ℕ} (B m q : ℕ)

theorem staticRow_le (hn : n ≤ 2 ^ 40) :
    staticRow p n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 47)⁻¹ :=
  (ENNReal.rpow_le_rpow (staticCost_le p le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

theorem projectionRow_le (hn : n ≤ 2 ^ 40) :
    projectionRow p n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 78)⁻¹ :=
  (ENNReal.rpow_le_rpow (projectionCost_le p le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

/-- The exponent of the sector row: `39` (standard) or `40` (automated), `⌊bookExp p / 2⌋`. -/
def sectorExp : Profile → ℕ
  | .standard => 39
  | .automated => 40

theorem sectorRow_le (h0 : 0 < n) (hn : n ≤ 2 ^ 40) :
    sectorRow p n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ sectorExp p)⁻¹ :=
  (ENNReal.rpow_le_rpow (bookCost_le p h0 le_rfl le_rfl le_rfl le_rfl hn) (by norm_num)).trans
    (root_users_le (by cases p <;> simp only [bookExp, sectorExp] <;> ennreal_num))

theorem cutCeiling_root_le (hn : n ≤ 2 ^ 40) :
    cutCeiling n (roundBound n) (labelBound n) ^ (2⁻¹ : ℝ) ≤
      (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 41)⁻¹ :=
  (ENNReal.rpow_le_rpow (cutCeiling_le le_rfl le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

/-- `√(2 Kp u) ≤ 2^-54 √n`. -/
theorem readsAmp_le (h0 : 0 < n) :
    readsAmp p n B ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 54)⁻¹ := by
  have h := cast_le_users (reads_le p B h0)
  unfold readsAmp
  calc _ ≤ ((n : ℝ≥0∞) * (2 ^ 50 * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹))) ^ (2⁻¹ : ℝ) := by
        rw [← mul_assoc (n : ℝ≥0∞)]
        exact rpow_inv_two_mono (mul_le_mul' h le_rfl)
    _ ≤ _ := root_users_le (by ennreal_num)

/-- **The grouped hidden comparison**: `√(4 · 6 q · μ) + √ν` with quantum weight `μ ≤ 6 W κ`,
`κ = 2 u`, and classical read weight `ν ≤ Kp κ` is the grouped row
`12 √2 q √m / 2^80 + √(2 Kp u)`. -/
theorem grouped_le {μ ν : ℝ≥0∞}
    (hμ : μ ≤ 6 * ((m * q : ℕ) : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹))
    (hν : ν ≤ (reads p n B : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) :
    (4 * (6 * (q : ℝ≥0∞)) * μ) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) ≤ groupedRow p n B m q := by
  unfold groupedRow readsAmp
  refine add_le_add (root_le_of_le_sq ?_) (ENNReal.rpow_le_rpow hν (by norm_num))
  have hm : ((m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ 2 = m := Grades.sq_rpow_inv_two _
  have h2 : ((2 : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ 2 = 2 := Grades.sq_rpow_inv_two _
  have hu : ((2 : ℝ≥0∞) ^ 160)⁻¹ = (((2 : ℝ≥0∞) ^ 80)⁻¹) ^ 2 := by
    rw [← ENNReal.inv_pow, ← pow_mul]
  calc 4 * (6 * (q : ℝ≥0∞)) * μ ≤
        4 * (6 * (q : ℝ≥0∞)) * (6 * ((m * q : ℕ) : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) := by
        gcongr
    _ = _ := by
        simp only [div_eq_mul_inv, mul_pow, hm, h2, hu]
        push_cast
        ring

/-- The bits of the classical scan mass `(G Kp + 38 t) L`: `81` (standard, `L = 2^20`) or `61`
(automated, `L = 1`). -/
def scanBits : Profile → ℕ
  | .standard => 81
  | .automated => 61

/-- The exponent of the classical scan amplitude: `39` (standard) or `49` (automated),
`⌊(160 - scanBits p) / 2⌋`. -/
def scanExp : Profile → ℕ
  | .standard => 39
  | .automated => 49

/-- `(G Kp + 38 t) L ≤ n 2^scanBits p`: `Kp L ≤ n 2^70` and `t L ≤ n 2^47` (standard), or
`Kp ≤ n 2^50` and `t ≤ n 2^27` (automated). -/
theorem scanCount_le (h0 : 0 < n) :
    (1024 * reads p n B + 38 * attempts p n B) * limit p ≤ n * 2 ^ scanBits p := by
  have hK := reads_le p B h0
  have ht := attempts_le p n B
  cases p
  · have hK' := reads_mul_limit_le .standard B h0
    have ht' := attempts_mul_limit_le .standard n B
    simp only [scanBits]
    rw [add_mul, Nat.mul_assoc, Nat.mul_assoc]
    omega
  · simp only [scanBits, limit, Nat.mul_one]
    omega

/-- `Sscan ≤ (315 / 4) √(W L u) + 2^-scanExp p √n`, using `(G Kp + 38 t) L ≤ n 2^scanBits p`. -/
theorem scanAmp_le (h0 : 0 < n) :
    scanAmp p n B m q ≤ 315 / 4 * workAmp p m q +
      (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ scanExp p)⁻¹ := by
  have hs := scanCount_le p B h0
  have hc : ((6144 * (m * q) + 1024 * reads p n B + 38 * attempts p n B) * limit p : ℕ) ≤
      6144 * (m * q * limit p) + n * 2 ^ scanBits p := by
    have e : (6144 * (m * q) + 1024 * reads p n B + 38 * attempts p n B) * limit p =
        6144 * (m * q * limit p) + (1024 * reads p n B + 38 * attempts p n B) * limit p := by
      ring
    rw [e]
    omega
  have hc' : ((((6144 * (m * q) + 1024 * reads p n B + 38 * attempts p n B) * limit p : ℕ)) :
      ℝ≥0∞) ≤ 6144 * ((m * q * limit p : ℕ) : ℝ≥0∞) + n * 2 ^ scanBits p := by
    exact_mod_cast hc
  unfold scanAmp
  calc _ ≤ ((6144 * ((m * q * limit p : ℕ) : ℝ≥0∞) + n * 2 ^ scanBits p) *
          ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) := by gcongr
    _ ≤ (6144 * (((m * q * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) +
          ((n : ℝ≥0∞) * (2 ^ scanBits p * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [add_mul, mul_assoc, mul_assoc (n : ℝ≥0∞)]
        exact root_add_le _ _
    _ ≤ _ := by
        rw [root_mul]
        exact add_le_add (mul_le_mul' (root_le_of_le_sq (by ennreal_num)) le_rfl)
          (root_users_le (by cases p <;> simp only [scanBits, scanExp] <;> ennreal_num))

/-- `√((6 W + Kp) 2 u) ≤ (7 / 2) √(W L u) + 2^-54 √n`, as `L ≥ 1`. -/
theorem contactRow_le (h0 : 0 < n) :
    contactRow p n B m q ≤
      7 / 2 * workAmp p m q + (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 54)⁻¹ := by
  have hW : ((m * q : ℕ) : ℝ≥0∞) ≤ ((m * q * limit p : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (one_le_limit p)
  have e : (6 * ((m * q : ℕ) : ℝ≥0∞) + reads p n B) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹) =
      12 * ((m * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
        (reads p n B : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by ring
  unfold contactRow
  rw [e]
  refine (root_add_le _ _).trans (add_le_add ?_ (readsAmp_le p B h0))
  calc _ ≤ (12 * (((m * q * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [← mul_assoc]; gcongr
    _ = (12 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * workAmp p m q := root_mul _ _
    _ ≤ _ := by gcongr; exact root_le_of_le_sq (by ennreal_num)

/-- The `2^20 feeUser √n` fixed allowance covers the signing fee up to `B = n p.limit`. -/
theorem fee_le (hn : n ≤ 2 ^ 40) :
    (attempts p n B : ℝ≥0∞) * fSign p ≤
      (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2 ^ 20 * feeUser p) + extraFee p n B := by
  unfold extraFee
  split
  · rename_i hB
    rw [add_zero]
    calc _ ≤ (n : ℝ≥0∞) * feeUser p := attempts_mul_fSign_le p n B hB
      _ ≤ ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * 2 ^ 20) * feeUser p := by
          gcongr; exact natCast_le_root hn
      _ = _ := by ring
  · refine le_add_left ?_
    have ht : attempts p n B ≤ B := min_le_left _ _
    gcongr

end rows

/-! ## The ledger against the curve's amplitude -/

/-- **§7: the split ledger is at most `ampAt2 + extraFee`** at `0 < n ≤ 2^40` and any certified
price. -/
theorem ledger2_le_ampAt2 (p : Profile) {n B m q m' q' : ℕ} {d : ℝ≥0∞} (h0 : 0 < n)
    (hn : n ≤ 2 ^ 40) (hd : d ≤ certPrice p n B) :
    ledger2 p n B m q m' q' d ≤ ampAt2 p n m q m' q' d + extraFee p n B := by
  have hr : 1 ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) := one_le_root h0
  have he := entry_le_certPrice p hn hd
  set x := (q : ℝ≥0∞) * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) with hx
  set w := workAmp p m' q' with hw
  set r := (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) with hrr
  set ρ := Parallel.Qrpm.portRateAt d with hρ
  have hS := switchRow_le p (B := B) (m := m) (q := q) h0 hn (M := edgeBound n)
    (Y := requestBound n) le_rfl le_rfl
  have hscan := scanAmp_le p B m' q' h0
  have hg : 12 * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * x / 2 ^ 80 ≤ 17 * x / 2 ^ 80 := by
    gcongr
    calc 12 * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 12 * (17 / 12) := by
          gcongr; exact root_le_of_le_sq (by ennreal_num)
      _ = 17 := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hbank : bankRow p n B m q d ≤ 6 * x * ρ +
      r * (((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 100)⁻¹) +
      (r * (2 ^ 20 * feeUser p) + extraFee p n B) := by
    have hconst : ((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 100)⁻¹ ≤
        r * (((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 100)⁻¹) :=
      le_mul_of_one_le_left zero_le hr
    unfold bankRow
    rw [add_mul]
    calc 6 * x * ρ + 4096 * ρ + ((2 : ℝ≥0∞) ^ 100)⁻¹ + attempts p n B * fSign p ≤
        6 * x * ρ + ((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 100)⁻¹ +
          (r * (2 ^ 20 * feeUser p) + extraFee p n B) := by
          exact add_le_add (add_le_add (add_le_add le_rfl he) le_rfl) (fee_le p B hn)
      _ = 6 * x * ρ + (((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 100)⁻¹) +
          (r * (2 ^ 20 * feeUser p) + extraFee p n B) := by ring
      _ ≤ _ := by gcongr
  unfold ledger2 cutRow groupedRow
  calc _ ≤ (((2 : ℝ≥0∞) ^ 25)⁻¹ * x / 2 ^ 80 + 9 * (r * ((2 : ℝ≥0∞) ^ 56)⁻¹)) +
        r * ((2 : ℝ≥0∞) ^ 47)⁻¹ + r * ((2 : ℝ≥0∞) ^ 78)⁻¹ +
        (17 * x / 2 ^ 80 + r * ((2 : ℝ≥0∞) ^ 54)⁻¹) +
        (2 * (315 / 4 * w + r * ((2 : ℝ≥0∞) ^ scanExp p)⁻¹) + r * ((2 : ℝ≥0∞) ^ 41)⁻¹) +
        (7 / 2 * w + r * ((2 : ℝ≥0∞) ^ 54)⁻¹) + r * ((2 : ℝ≥0∞) ^ sectorExp p)⁻¹ +
        (6 * x * ρ + r * (((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 100)⁻¹) +
          (r * (2 ^ 20 * feeUser p) + extraFee p n B)) := by
        refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add hS (staticRow_le p hn)) (projectionRow_le p hn))
          (add_le_add hg (readsAmp_le p B h0)))
          (add_le_add (mul_le_mul' le_rfl hscan) (cutCeiling_root_le hn)))
          (contactRow_le p B m' q' h0)) (sectorRow_le p h0 hn)) hbank
    _ = (17 * x / 2 ^ 80 + ((2 : ℝ≥0∞) ^ 25)⁻¹ * x / 2 ^ 80 + 6 * x * ρ) +
        (2 * (315 / 4) + 7 / 2) * w +
        r * (9 * ((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 47)⁻¹ + ((2 : ℝ≥0∞) ^ 78)⁻¹ +
          ((2 : ℝ≥0∞) ^ 54)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ scanExp p)⁻¹ + ((2 : ℝ≥0∞) ^ 41)⁻¹ +
          ((2 : ℝ≥0∞) ^ 54)⁻¹ + ((2 : ℝ≥0∞) ^ sectorExp p)⁻¹ +
          (((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 100)⁻¹) + 2 ^ 20 * feeUser p) +
        extraFee p n B := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ (17 * x / 2 ^ 80 + ((2 : ℝ≥0∞) ^ 25)⁻¹ * x / 2 ^ 80 + 6 * x * ρ) + 161 * w +
        r * wideFloor p + extraFee p n B := by
        gcongr
        · ennreal_num
        · cases p <;> simp only [wideFloor, feeUser, scanExp, sectorExp] <;> ennreal_num
    _ = ampAt2 p n m q m' q' d + extraFee p n B := by
        rw [ampAt2, depth_split]
        rfl

/-- **Beyond `wcap p` slots the guarded amplitude is trivial**: for the automated profile this is
the guard `2^151` itself, for the standard one the work term `161 √(W L u)` alone is at least
`161 · 2^-7 ≥ 1` once `W > 2^126` (`L = 2^20`). The joint book is therefore only needed at
`W ≤ wcap p`, where its grade ceiling `ceil p` is smaller. -/
theorem one_le_wamendedRaw (p : Profile) {n B d W : ℕ} {x : ℝ≥0∞} (h0 : n ≠ 0)
    (hw : wcap p < W) : 1 ≤ wamendedRaw p n B d W x := by
  unfold wamendedRaw
  simp only [h0, ↓reduceIte]
  split
  · exact le_rfl
  · rename_i hr
    obtain ⟨_, hW⟩ := not_or.mp hr
    cases p
    · refine one_le_pow₀ (le_add_right ?_)
      unfold ampAt2
      refine le_add_right (le_add_left ?_)
      have hnat : 2 ^ 146 ≤ W * 1 * limit .standard := by
        simp only [wcap] at hw
        simp only [limit, mul_one]
        calc 2 ^ 146 = 2 ^ 126 * 2 ^ 20 := by norm_num
          _ ≤ W * 2 ^ 20 := Nat.mul_le_mul_right _ hw.le
      have hx : ((2 : ℝ≥0∞) ^ 14)⁻¹ ≤ ((W * 1 * limit .standard : ℕ) : ℝ≥0∞) * (2 ^ 160)⁻¹ :=
        calc ((2 : ℝ≥0∞) ^ 14)⁻¹ ≤ (2 ^ 146 : ℝ≥0∞) * (2 ^ 160)⁻¹ := by ennreal_num
          _ ≤ _ := by gcongr; exact_mod_cast hnat
      calc (1 : ℝ≥0∞) ≤ 161 * ((2 : ℝ≥0∞) ^ 7)⁻¹ := by ennreal_num
        _ ≤ _ := by
            gcongr
            rw [← Curves.root_inv_pow' 7 14 rfl]
            exact ENNReal.rpow_le_rpow hx (by norm_num)
    · exact absurd hw (by simp only [wcap]; omega)

/-- The same for rounds of any width: below the guards the square root is at most the wide
ledger. -/
theorem le_wrawAt (p : Profile) {n B d W : ℕ} {x : ℝ≥0∞} {win : ℝ≥0∞}
    (hd : x ≤ certPrice p n B) (h1 : win ≤ 1) (hzero : n = 0 → win = 0)
    (h : 0 < n → n ≤ 2 ^ 40 → W ≤ 2 ^ 151 → win ^ (2⁻¹ : ℝ) ≤ wledger p n B d W x) :
    win ≤ wamendedRaw p n B d W x := by
  unfold wamendedRaw
  split
  · exact (hzero ‹n = 0›).le
  · rename_i h0
    split
    · exact h1
    · rename_i hr
      obtain ⟨hn, hw⟩ := not_or.mp hr
      exact le_sq_of_root_le ((h (Nat.pos_of_ne_zero h0) (not_lt.mp hn) (not_lt.mp hw)).trans
        (ledger2_le_ampAt2 p (Nat.pos_of_ne_zero h0) (not_lt.mp hn) hd))

end
end leanSphincs.QuantumGame.Multi.Qrpm
