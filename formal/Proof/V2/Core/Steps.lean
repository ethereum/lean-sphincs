module

public import Proof.V2.Core.Potential
public import Proof.V2.Front.Rows

@[expose] public section

/-!
# Generic step lemmas (PHASE1B-v2 §4)

Fix a non-bad completed state `τ` with `n + 1` steps left and a law `μ` of the next completed state, *as seen at
`τ`*: bad with probability `π_w`, the stay state `τ'` (`τ` with `p ↦ p'`), or a non-bad target `τ_j` with
probability `π_j`. The row to prove is

  `(Row)  Σ_j π_j Ψ₀(τ_j, n) + (1 − π_w − π_tr) Ψ₀(τ', n) ≥ Ψ₀(τ, n+1)`,

that is `Ψ₀(τ, n+1) ≤ E_μ[Ψ₀(·, n)]` (`Row`; bad outcomes have `Ψ₀ = 0`). Lemmas L-AC, L-I, L-II, L-K, L-T and
L-Δc give it from rate hypotheses.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open Security.HiddenDebt (spaceReal)
open Classical

/-- **(Row)** at `τ` for the law `μ` (PHASE1B-v2 §4). -/
def Row (μ : PMF HState) (τ : HState) (n : ℕ) : Prop :=
  psi0 τ (n + 1) ≤ expect μ fun s => psi0 s n

/-- `π_w`: the mass of bad outcomes. -/
noncomputable def badMass (μ : PMF HState) : ℝ≥0∞ := μ.toOuterMeasure {s | s.IsBad}

/-- `π_tr`: the mass of the targets, the non-bad outcomes `s` with `Ψ₀(s, n) < Ψ₀(τ', n)`. The other non-bad
outcomes count as stays: PHASE1B-v2 §4's stay state is `τ'` "possibly with one more excluded value", and any
outcome with `Ψ₀ ≥ Ψ₀(τ')` contributes at least a stay's value to (Row). -/
noncomputable def targetMass (μ : PMF HState) (τ' : HState) (n : ℕ) : ℝ≥0∞ :=
  μ.toOuterMeasure {s | ¬ s.IsBad ∧ psi0 s n < psi0 τ' n}

/-- A law whose outcomes are bad, stays (`Ψ₀ ≥ Ψ₀(τ')`), or satisfy `Target`. -/
def Outcomes (μ : PMF HState) (τ' : HState) (n : ℕ) (Target : HState → Prop) : Prop :=
  ∀ s ∈ μ.support, s.IsBad ∨ psi0 τ' n ≤ psi0 s n ∨ Target s

/-- `A_C(p, n) ζ^T` at `τ`: the reference value of the target ratios `t̃_j` and `t_j`. -/
noncomputable def baseValue (τ : HState) (p n : ℕ) : ℝ≥0∞ :=
  armedA (ENNReal.ofReal τ.coverC) p n * ENNReal.ofReal (zeta ^ τ.ticketCount)

/-- The class-U bonus is in force: class U with `m > 0`. -/
def BonusOn (τ : HState) : Prop := τ.InU ∧ 0 < mPar τ.cR τ.cHat

/-! ## L-AC (PHASE1B-v2 §4.1) -/

/-- **Lemma L-AC** (classes A and C, and U with `m = 0`). With a step ratio `r` such that `Ψ₀(τ, n+1) ≤ r Ψ₀(τ', n)`
(probe: `r = f_p` by A1; digest: `1 − C` by A2; other: `1 − γ⋆`, or `1 − 36ν` in class C, by A5), (Row) holds when
`π_w + Σ_j π_j (1 − t_j)⁺ ≤ 1 − r`, `t_j = Ψ₀(τ_j, n)/Ψ₀(τ', n)`. -/
theorem row_AC (μ : PMF HState) (τ τ' : HState) (n : ℕ) (r : ℝ≥0∞)
    (hratio : psi0 τ (n + 1) ≤ r * psi0 τ' n)
    (hAC : badMass μ + ∑' s, (if s.IsBad ∨ s = τ' then 0 else μ s * (1 - psi0 s n / psi0 τ' n)) ≤ 1 - r) :
    Row μ τ n := by
  sorry

/-- The L-AC step ratio of a probe (A1 and `θ ≤ 1`): `Ψ₀(τ, n+1) ≤ f_p Ψ₀(τ⁺, n)` when `M_τ = 1`. -/
theorem ratio_probe (τ : HState) (n : ℕ) (hM : ¬ BonusOn τ) (hτ : ¬ τ.IsBad)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ fPE τ.probes * psi0 τ.withProbe n := by
  sorry

/-- The L-AC step ratio of a fresh digest (A2): `Ψ₀(τ, n+1) ≤ (1 − C) Ψ₀(τ, n)` when `M_τ = 1`. -/
theorem ratio_digest (τ : HState) (n : ℕ) (hM : ¬ BonusOn τ) (hτ : ¬ τ.IsBad)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ (1 - ENNReal.ofReal τ.coverC) * psi0 τ n := by
  sorry

/-- The L-AC step ratio of any other step (A5; `(1 − γ⋆)θ = 1 − 36ν` in class C). -/
theorem ratio_other (τ : HState) (n : ℕ) (hM : ¬ BonusOn τ) (hτ : ¬ τ.IsBad)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ ENNReal.ofReal (if τ.InC then 1 - 36 * nu else 1 - gammaStar) * psi0 τ n := by
  sorry

/-! ## L-I and L-II (PHASE1B-v2 §4.2, §4.3) -/

/-- **Lemma L-I** (class U, non-probe step, `m > 0`). If `π_w ≤ wν`, `π_w + π_tr ≤ (w + α)ν`, every target has
`Ψ₀(τ_j, n) ≥ A_C(p, n) ζ^T`, and (I-1) `γ⋆ − wν ≥ (1 − γ⋆)κν`, (I-0) `(γ⋆ − wν)(1 + m) ≥ mαν`, then (Row). -/
theorem row_I (μ : PMF HState) (τ : HState) (n : ℕ) (w α : ℝ) (hU : BonusOn τ)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal)
    (hout : Outcomes μ τ n fun s => baseValue τ τ.probes n ≤ psi0 s n)
    (hw : badMass μ ≤ ENNReal.ofReal (w * nu))
    (hwα : badMass μ + targetMass μ τ n ≤ ENNReal.ofReal ((w + α) * nu))
    (hI1 : (1 - gammaStar) * kappa τ.cR * nu ≤ gammaStar - w * nu)
    (hI0 : mPar τ.cR τ.cHat * α * nu ≤ (gammaStar - w * nu) * (1 + mPar τ.cR τ.cHat)) :
    Row μ τ n := by
  sorry

/-- **Lemma L-II** (class U, probe, `p' = p + 1`). If (II-a) `π_w + π_tr ≤ γ_p`, (II-b) `π_w ≤ γ_p − (1 − γ_p)κν`,
(II-c) every target has `Ψ₀(τ_j, n) ≥ E_n A_C(p+1, n) ζ^T`, then (Row). -/
theorem row_II (μ : PMF HState) (τ : HState) (n : ℕ) (hU : BonusOn τ)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal)
    (hout : Outcomes μ τ.withProbe n fun s =>
      ENNReal.ofReal (Efac τ.cR τ.cHat n) * baseValue τ (τ.probes + 1) n ≤ psi0 s n)
    (hIIa : badMass μ + targetMass μ τ.withProbe n ≤ gammaPE τ.probes)
    (hIIb : badMass μ ≤ ENNReal.ofReal (gammaP τ.probes - (1 - gammaP τ.probes) * kappa τ.cR * nu)) :
    Row μ τ n := by
  sorry

/-- **Lemma L-II** with `m = 0` (class U, or the A-class probe bound): (II-a) alone suffices (with `π_tr` the mass
of outcomes below `Ψ₀(τ⁺, n)`, no condition on targets is needed). -/
theorem row_II_zero (μ : PMF HState) (τ : HState) (n : ℕ) (hτ : ¬ τ.IsBad) (hM : ¬ BonusOn τ)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal)
    (hIIa : badMass μ + targetMass μ τ.withProbe n ≤ gammaPE τ.probes) :
    Row μ τ n := by
  sorry

/-- The instances of (II-b) (PHASE1B-v2 §4.3, `κ ≤ ½`): a single contact `a_p`, a single hit `ν`, and a hit plus
pair² `ν + 2a_p²` are all `≤ γ_p − (1 − γ_p)κν`, for `p + 1 ≤ S/2`. -/
theorem IIb_instances (p : ℕ) (c : ℝ) (hp : (p : ℝ) + 1 ≤ spaceReal / 2) :
    aP p ≤ gammaP p - (1 - gammaP p) * kappa c * nu ∧
    nu ≤ gammaP p - (1 - gammaP p) * kappa c * nu ∧
    nu + 2 * aP p ^ 2 ≤ gammaP p - (1 - gammaP p) * kappa c * nu := by
  sorry

/-! ## L-K, L-T, L-Δc (PHASE1B-v2 §4.4–§4.6) -/

/-- **Lemma L-K** (U → C): a target that only sets `D_ℓ := e_i` has `Ψ₀(τ_j, n) ≥ E_n A_C(p+1, n) ζ^T`, since
`θ^n ≥ (1 − 35ν)^n ≥ E_n` (`ρ ≥ 35`) and the dropped tickets only raise `ζ^{−ΔT}` (REVIEW-DELTA nit: the factor
is `≥ 1`). -/
theorem LK (τ : HState) (ℓ : Key) (i : ChainIndex) (n : ℕ) (hU : BonusOn τ) (hD : τ.depth ℓ = none)
    (hbad : ¬ (τ.withProbe.setDepth ℓ i).IsBad) :
    ENNReal.ofReal (Efac τ.cR τ.cHat n) * baseValue τ (τ.probes + 1) n ≤ psi0 (τ.withProbe.setDepth ℓ i) n := by
  sorry

/-- **Lemma L-T, create** (every class): `(1 − a_p) Ψ₀(τ⁺ + ticket, n) ≥ Ψ₀(τ, n+1)`. -/
theorem LT_create (τ : HState) (ℓ : Key) (i : ChainIndex) (n : ℕ) (hτ : ¬ τ.IsBad) (hD : τ.depth ℓ = none)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ (1 - aPE τ.probes) * psi0 (τ.withProbe.addTicket ℓ i) n := by
  sorry

/-- **Lemma L-T, create without a ticket** (a deep probe at `j < x − 2`): `(1 − a_p) Ψ₀(τ⁺, n) ≥ Ψ₀(τ, n+1)`. -/
theorem LT_deep (τ : HState) (n : ℕ) (hτ : ¬ τ.IsBad) (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ (1 - aPE τ.probes) * psi0 τ.withProbe n := by
  sorry

/-- **Lemma L-T, use** (every class): `f_p Ψ₀(τ⁺ − ticket, n) ≥ Ψ₀(τ, n+1)`. -/
theorem LT_use (τ : HState) (ℓ : Key) (i : ChainIndex) (n : ℕ) (hτ : ¬ τ.IsBad) (ht : (ℓ, i) ∈ τ.tickets)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ fPE τ.probes * psi0 (τ.withProbe.useTicket ℓ i) n := by
  sorry

/-- **Lemma L-Δc, claim** (PHASE1B-v2 §4.6): in a U-class probe row with `m > 0`, a non-bad single-flag target
has `Ψ₀(τ_j, n) ≥ E_n A_C(p+1, n) ζ^T` (`ΔC ≤ 5ν` and `5ν/(1 − 2ν) ≤ 35ν ≤ ρν`). The bound `ΔC ≤ 5ν` uses the key's
shape (`H = 28`, `k = 16`, `a = 10`: the untouched-instance term `3·2^-H·2^-ak` of L-Δc is then negligible). -/
theorem LDc (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (τ : HState) (t : LeafAt) (n : ℕ)
    (hU : BonusOn τ)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    ∀ τj ∈ ({τ.withProbe.addSkH t, τ.withProbe.addPre t, τ.withProbe.addLabH t} : Set HState),
      ¬ τj.IsBad → ENNReal.ofReal (Efac τ.cR τ.cHat n) * baseValue τ (τ.probes + 1) n ≤ psi0 τj n := by
  sorry

end leanSphincs.V2
