module

public import Proof.V2.Front.State
public import Proof.V2.Core.Params

@[expose] public section

/-!
# The padded cover functionals `C`, `Ĉ` (PHASE1B-v2 §1.4, Lemma 1.2)

For each kept instance `I` touched by a disclosure or a flag and each tree `c`, with global availability (all
disclosures): `a_c = max(1, |avail I c|)`, `g_c = max(a_c, |avail I c ∪ opc I c|)`. Then
- `C = 2^-H Σ_I ∏_c (a_c / 2^a)`, the probability that a fresh digest lands on a Covered view (bounded);
- `Ĉ = 2^-H Σ_I F_I / 2^(a k)`, `F_I = Σ_c (∏_{c'≠c} a_{c'}) g_c − (k − 1) ∏_c a_c`, the same for Covered or near;
with `H = totalHeight`, `a = forsHeight`, `k = forsTrees` (on both keys `λ 2^-b = 2^-28`, REVIEW-DELTA nit).
`c = C/ν`, `ĉ = Ĉ/ν`.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

namespace HState

variable (σ : HState)

/-- The instances touched by some disclosure or flag. -/
def touched : Finset Inst :=
  (σ.views.map fun d => d.view.1).toFinset ∪ (σ.skH ∪ σ.pre ∪ σ.labH).image Prod.fst

/-- `a_c = max(1, |avail I c|)` at the global disclosures. -/
noncomputable def padA (I : Inst) (c : FTree) : ℕ := max 1 (σ.availIn σ.views I c).ncard

/-- `g_c = max(a_c, |avail I c ∪ opc I c|)`. -/
noncomputable def padG (I : Inst) (c : FTree) : ℕ :=
  max (σ.padA I c) (σ.availIn σ.views I c ∪ σ.opcIn σ.views I c).ncard

/-- `F_I = Σ_c (∏_{c'≠c} a_{c'}) g_c − (k − 1) ∏_c a_c` (in `ℝ`). -/
noncomputable def coverNearCount (I : Inst) : ℝ :=
  (∑ c, (∏ c' ∈ Finset.univ.erase c, (σ.padA I c' : ℝ)) * σ.padG I c) -
    ((forsTrees : ℝ) - 1) * ∏ c, (σ.padA I c : ℝ)

/-- `C(σ)`, the padded cover (PHASE1B-v2 §1.4). -/
noncomputable def coverC : ℝ :=
  ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ I ∈ σ.touched, ∏ c, (σ.padA I c : ℝ) / 2 ^ forsHeight

/-- `Ĉ(σ)`, the padded cover-or-near (PHASE1B-v2 §1.4). -/
noncomputable def coverHat : ℝ :=
  ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ I ∈ σ.touched, σ.coverNearCount I / ((2 : ℝ) ^ forsHeight) ^ forsTrees

/-- `c = C/ν`. -/
noncomputable def cR : ℝ := σ.coverC / nu

/-- `ĉ = Ĉ/ν`. -/
noncomputable def cHat : ℝ := σ.coverHat / nu

/-- A view is Covered at the global availability. -/
def CoveredView (v : View) : Prop := ∀ c, v.2 c ∈ σ.availIn σ.views v.1 c

/-- A view is near-armed at the global availability. -/
def NearView (v : View) : Prop :=
  ∃ c, v.2 c ∈ σ.opcIn σ.views v.1 c ∧ ∀ c', c' ≠ c → v.2 c' ∈ σ.availIn σ.views v.1 c'

end HState

/-! ## Lemma 1.2 (PHASE1B-v2 §1.4) -/

/-- The landing probability in `ℝ`. -/
noncomputable def landR : ℝ := ((2 : ℝ) ^ (totalHeight - subtreeHeight))⁻¹

/-- **Lemma 1.2(a)**: a fresh digest lands on a Covered view with probability at most `C`. -/
theorem landing_covered_le (σ : HState) :
    landR * ({v : View | σ.CoveredView v}.ncard / Fintype.card View : ℝ) ≤ σ.coverC := by
  sorry

/-- **Lemma 1.2(a)**: a fresh digest lands on a Covered or near view with probability at most `Ĉ`. -/
theorem landing_coveredNear_le (σ : HState) :
    landR * ({v : View | σ.CoveredView v ∨ σ.NearView v}.ncard / Fintype.card View : ℝ) ≤ σ.coverHat := by
  sorry

/-- **Lemma 1.2(b)**: `C` and `Ĉ` are nondecreasing in `⪯` (disclosures and flags). -/
theorem coverC_mono {τ τ' : HState} (h : τ.Le τ') : τ.coverC ≤ τ'.coverC := by
  sorry

/-- **Lemma 1.2(b)**. -/
theorem coverHat_mono {τ τ' : HState} (h : τ.Le τ') : τ.coverHat ≤ τ'.coverHat := by
  sorry

/-- **Lemma 1.2(c)**: `0 ≤ C ≤ Ĉ ≤ λ`. -/
theorem coverC_le_coverHat (σ : HState) : 0 ≤ σ.coverC ∧ σ.coverC ≤ σ.coverHat ∧ σ.coverHat ≤ landR := by
  sorry

/-- **Lemma 1.2(c)**, flag-free states: `ĉ ≤ 17c` (`ĉ = c + Σ_I Σ_c ∏_{c'≠c} d_{c'} t_c`, `t_c ≤ d_c`). -/
theorem coverHat_le_flagFree (σ : HState) (h : σ.FlagFree) :
    σ.coverHat ≤ ((forsTrees : ℝ) + 1) * σ.coverC := by
  sorry

/-- **L-Δc** (PHASE1B-v2 §4.6): one flag multiplies one instance's term by at most 3, so
`ΔC ≤ 2C + 3·2^-H·2^-(ak)` (the second term for an untouched instance). -/
theorem coverC_flag_le (σ : HState) (t : LeafAt) :
    (σ.addSkH t).coverC ≤ 3 * σ.coverC + 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ ∧
    (σ.addPre t).coverC ≤ 3 * σ.coverC + 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ ∧
    (σ.addLabH t).coverC ≤ 3 * σ.coverC + 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ := by
  sorry

end leanSphincs.V2
