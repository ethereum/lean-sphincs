module

public import Proof.Quantum.Curves.Budget

@[expose] public section

/-!
# The grade ceiling of the joint book, per profile

Scalar constants only. The joint book keeps the grade of the common store below `ceil p` and
pays every capacity read of a signing window the crossing fraction of a union of at most
`crossCeil p = 2 ceil p` live rows and the `2^119` frozen ones:

| profile | `wcap p` (slots) | `ceil p` (grade) | `crossCeil p` | `crossFee p` | call amplitude |
|---|---|---|---|---|---|
| standard | `2^126` | `2^130` | `2^131` | `2^-232` | `2^-114` |
| automated | `2^151` | `2^155` | `2^156` | `2^-182` | `2^-89` |

Beyond `wcap p` slots the work term `161 √(W L u)` of the curve is at least `1` for both
profiles (`L = 2^20` standard), so the book is only ever needed below it. A lower ceiling makes
the crossings of the honest signer's reads, and with them the signing fee, smaller.

* `room_fits`: entry grade `≤ 2^92`, at most `6 wcap p` physical calls and attempts whose calls
  are at most `2^90` fit `ceil p`;
* `issue_fits`: from grade `≤ ceil p`, the `3 · 2^104` frozen and `3 L` window rows fit
  `crossCeil p`;
* `cross_fits`: `2^119 + crossCeil p + 1 ≤ 2^crossBits p` with `16 + 2 crossBits p + crossExp p ≤
  512`, the hypotheses of the crossing fraction.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped
open scoped ENNReal

/-- The slots below which the joint book is used: `2^126` (standard) or `2^151` (automated). -/
def wcap : Profile → ℕ
  | .standard => 2 ^ 126
  | .automated => 2 ^ 151

/-- The grade ceiling of the joint book: `2^130` (standard) or `2^155` (automated). -/
def ceil : Profile → ℕ
  | .standard => 2 ^ 130
  | .automated => 2 ^ 155

/-- The grade bound of a signing window: `2 ceil p`. -/
def crossCeil (p : Profile) : ℕ := 2 * ceil p

/-- The bits of the union of the frozen register and a window's live rows. -/
def crossBits : Profile → ℕ
  | .standard => 132
  | .automated => 157

/-- The exponent of the crossing fraction, `512 - 16 - 2 crossBits p`. -/
def crossExp : Profile → ℕ
  | .standard => 232
  | .automated => 182

/-- The exponent of a call's crossing amplitude, `crossExp p / 2 - 2`. -/
def callExp : Profile → ℕ
  | .standard => 114
  | .automated => 89

/-- **The crossing allowance** of a fresh capacity read of a signing window. -/
noncomputable def crossFee (p : Profile) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ crossExp p)⁻¹

theorem wcap_le (p : Profile) : wcap p ≤ 2 ^ 151 := by cases p <;> decide

theorem ceil_le (p : Profile) : ceil p ≤ 2 ^ 155 := by cases p <;> decide

theorem crossCeil_le (p : Profile) : crossCeil p ≤ 2 ^ 156 := by
  cases p <;> simp only [crossCeil, ceil] <;> norm_num

theorem room_fits (p : Profile) {m c k : ℕ} (hm : m ≤ 2 ^ 92) (hc : c ≤ 6 * wcap p)
    (hk : k ≤ 2 ^ 90) : m + c + k ≤ ceil p := by
  cases p <;> simp only [wcap, ceil] at hc ⊢ <;> omega

theorem issue_fits (p : Profile) {g : ℕ} (hg : g ≤ ceil p) :
    g + 3 * 2 ^ 104 + 3 * limit p ≤ crossCeil p := by
  cases p <;> simp only [ceil, crossCeil, limit] at hg ⊢ <;> omega

theorem cross_fits (p : Profile) {ND : ℕ} (hND : ND ≤ crossCeil p) :
    2 ^ 119 + ND + 1 ≤ 2 ^ crossBits p ∧ 16 + 2 * crossBits p + crossExp p ≤ 512 := by
  cases p <;> simp only [crossCeil, ceil, crossBits, crossExp] at hND ⊢ <;> omega

/-- `√crossFee = 2^-116` (standard) or `2^-91` (automated), a quarter of the call amplitude. -/
theorem crossFee_root (p : Profile) :
    crossFee p ^ (2⁻¹ : ℝ) = ((2 : ℝ≥0∞) ^ (callExp p + 2))⁻¹ := by
  cases p
  · exact Curves.root_inv_pow' 116 232 rfl
  · exact Curves.root_inv_pow' 91 182 rfl

end leanSphincs.QuantumGame.Multi.Qrpm
