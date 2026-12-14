module

public import Proof.Qrom.Multi.Funds

@[expose] public section

/-!
# Both forecasts for the same valuation, and their minimum

For a bounded tagged adversary the grouped induction runs twice on the **same** valuation, once
with the pooled book at the residual total `B` (applied at `min B (n s)`, see `Bounded.tighten`)
and once with the separate book at the residual vector `fun _ => s`. At an empty journal and zero
initial bank the root value is at most `eventAmp P q d · √wt` with

* `d = streamPrice B` for the pooled forecast (`pooled_eventAmp`),
* `d = coverMax Fors.Covers h b n s` for the separate forecast (`separate_eventAmp`),

and hence at the minimum of the two prices (`forecast_eventAmp`). For a profile with
`s = p.limit` and the total `min B (n s)` this minimum is `forecastPrice p n B`
(`forecastPrice_eq_min`). The minimum is taken after both full inequalities, not as a
state-dependent choice of books.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum StaticWave.Cut Security ForsPrice Quantum.Expectation Spec

/-- `d★` as the minimum of the two expectations under the profile parameters. -/
theorem forecastPrice_eq_min (p : Profile) (n B : ℕ) :
    forecastPrice p n B = min (@streamPrice p.params (min B (n * p.limit)))
      (@MultiUser.Cover.coverMax _ _ (@MultiUser.Fors.Covers (@forsTrees p.params) (@forsHeight p.params))
        (@totalHeight p.params) (@subtreeHeight p.params) n p.limit) := by
  cases p <;> rfl

variable [Params] {n P : ℕ} {I : Type} {R : I → QReg} {D : QReg} {C : Type}
  {val : ∀ {A : QReg}, SourceTree n (Parallel.reg P R) (QuantumComp₂.Leaf U (Forgery n)) A → C →
    SubState (A × D) → ℝ≥0∞} {layer : LayerMap (Parallel.reg P R) D} {iss : IssueMap n D C}

section pooled

variable {H : Type} {seen : H → Fin n → Multiset View}
  {ev : H → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
  {r : (Fin n → Multiset View) → ℝ≥0∞}
  {valid : ∀ {A : QReg}, H → C → (Unit → ℕ) → SubState (A × D) → Prop} {verify fixed : ℝ≥0∞}

/-- **The pooled forecast** at the residual total `B`. -/
theorem pooled_eventAmp (hv : Unfolds val layer iss)
    (rules : GroupedRules val layer iss
      (tapeBook (Tapes.pooled n View) pooledRes seen ev r valid verify fixed)
      ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) pooledCost)
    (hr : ∀ d, r d ≤ freshRate (2 ^ 160)⁻¹ d) (hver : verify ≤ 4096) (hfix : fixed ≤ (2 ^ 44)⁻¹)
    {a : Adversary n P R} {q B s : ℕ} (ha : Bounded a q B s) (pk : Fin n → PK) (h : H) (cl : C)
    (ρ : SubState (U × D)) (hi : valid h cl (fun _ ↦ B) ρ)
    (h0 : tapeBank (Tapes.pooled n View) pooledRes seen ev h (fun _ ↦ B) ρ = 0)
    (hseen : seen h = 0) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤ eventAmp P q (streamPrice B) * wt ρ ^ (2⁻¹ : ℝ) :=
  tagged_eventAmp hv rules pooledCost_direct (a pk) (ha pk).1 (fun _ ↦ (ha pk).2.1)
    h cl ρ hi h0 hver hfix (pooled_tapeRate_le seen pooledRes hr hseen _)

end pooled

section separate

variable {H : Type} {seen : H → Fin n → Multiset View}
  {ev : H → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
  {r : (Fin n → Multiset View) → ℝ≥0∞}
  {valid : ∀ {A : QReg}, H → C → (Fin n → ℕ) → SubState (A × D) → Prop} {verify fixed : ℝ≥0∞}

/-- **The separate forecast** at the residual vector `fun _ => s`. -/
theorem separate_eventAmp (hv : Unfolds val layer iss)
    (rules : GroupedRules val layer iss
      (tapeBook (Tapes.separate n View) separateRes seen ev r valid verify fixed)
      ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) separateCost)
    (hr : ∀ d, r d ≤ freshRate (2 ^ 160)⁻¹ d) (hver : verify ≤ 4096) (hfix : fixed ≤ (2 ^ 44)⁻¹)
    {a : Adversary n P R} {q B s : ℕ} (ha : Bounded a q B s) (pk : Fin n → PK) (h : H) (cl : C)
    (ρ : SubState (U × D)) (hi : valid h cl (fun _ ↦ s) ρ)
    (h0 : tapeBank (Tapes.separate n View) separateRes seen ev h (fun _ ↦ s) ρ = 0)
    (hseen : seen h = 0) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤
      eventAmp P q (MultiUser.Cover.coverMax (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight))
        totalHeight subtreeHeight n s) * wt ρ ^ (2⁻¹ : ℝ) :=
  tagged_eventAmp hv rules separateCost_direct (a pk) (ha pk).1 (fun u ↦ (ha pk).2.2 u)
    h cl ρ hi h0 hver hfix (separate_tapeRate_le seen separateRes hr hseen rfl)

end separate

section both

variable {H H' : Type} {seen : H → Fin n → Multiset View} {seen' : H' → Fin n → Multiset View}
  {ev : H → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
  {ev' : H' → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
  {r r' : (Fin n → Multiset View) → ℝ≥0∞}
  {valid : ∀ {A : QReg}, H → C → (Unit → ℕ) → SubState (A × D) → Prop}
  {valid' : ∀ {A : QReg}, H' → C → (Fin n → ℕ) → SubState (A × D) → Prop}
  {verify fixed verify' fixed' : ℝ≥0∞}

/-- **Both forecasts, one valuation**: the minimum of the two initial prices. -/
theorem forecast_eventAmp (hv : Unfolds val layer iss)
    (rules : GroupedRules val layer iss
      (tapeBook (Tapes.pooled n View) pooledRes seen ev r valid verify fixed)
      ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) pooledCost)
    (rules' : GroupedRules val layer iss
      (tapeBook (Tapes.separate n View) separateRes seen' ev' r' valid' verify' fixed')
      ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) separateCost)
    (hr : ∀ d, r d ≤ freshRate (2 ^ 160)⁻¹ d) (hr' : ∀ d, r' d ≤ freshRate (2 ^ 160)⁻¹ d)
    (hver : verify ≤ 4096) (hfix : fixed ≤ (2 ^ 44)⁻¹)
    (hver' : verify' ≤ 4096) (hfix' : fixed' ≤ (2 ^ 44)⁻¹)
    {a : Adversary n P R} {q B s : ℕ} (ha : Bounded a q B s) (pk : Fin n → PK) (h : H) (g : H')
    (cl : C) (ρ : SubState (U × D))
    (hi : valid h cl (fun _ ↦ B) ρ)
    (h0 : tapeBank (Tapes.pooled n View) pooledRes seen ev h (fun _ ↦ B) ρ = 0)
    (hseen : seen h = 0) (hi' : valid' g cl (fun _ ↦ s) ρ)
    (h0' : tapeBank (Tapes.separate n View) separateRes seen' ev' g (fun _ ↦ s) ρ = 0)
    (hseen' : seen' g = 0) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤
      eventAmp P q (min (streamPrice B)
        (MultiUser.Cover.coverMax (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight))
          totalHeight subtreeHeight n s)) * wt ρ ^ (2⁻¹ : ℝ) := by
  rcases min_choice (streamPrice B)
    (MultiUser.Cover.coverMax (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight))
      totalHeight subtreeHeight n s) with e | e <;> rw [e]
  · exact pooled_eventAmp hv rules hr hver hfix ha pk h cl ρ hi h0 hseen
  · exact separate_eventAmp hv rules' hr' hver' hfix' ha pk g cl ρ hi' h0' hseen'

end both

end leanSphincs.QuantumGame.Multi
