module

public import Proof.Quantum.Multi.Reserve
public import Proof.Qrom.Multi.Forecast
public import Proof.Qrom.Multi.Curve

@[expose] public section

/-!
# The initial reserve as the event amplitude

At zero initial bank the grouped induction leaves `(verify + q c) √(rate · wt) + fixed √wt`
(`tagged_initial`). With the terminal verifier coefficient `4096`, the fixed terminal amplitude
`2^-44`, the layer coefficient `c = √P` and an initial rate at most `6 (2^-160 + d)`, this is
`eventAmp P q d · √wt = ((q √P + 4096) √(6 (x + d)) + 2^-44) √wt` (`bound_le_eventAmp`,
`tagged_eventAmp`).

For the forecast-averaged books (`tapeBook`) at an empty journal, the initial rate is the
completion average of the rate: with a rate below `freshRate 2^-160`, the pooled tapes at the
residual total `b` give `d = streamPrice b` and the separate tapes at the residual vector
`fun _ => s` give `d = coverMax` (`pooled_tapeRate_le`, `separate_tapeRate_le`).
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum StaticWave.Cut Security ForsPrice Quantum.Expectation

/-- The square root distributes over the rate and the weight. -/
theorem rate_wt_root (r w : ℝ≥0∞) :
    (r * w) ^ (2⁻¹ : ℝ) = r ^ (2⁻¹ : ℝ) * w ^ (2⁻¹ : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

/-- **The initial reserve is the event amplitude.** -/
theorem bound_le_eventAmp {D : QReg} {C H Q : Type} (book : ReserveBook D C H Q) {P q : ℕ}
    {h : H} {cap : Q → ℕ} {A : QReg} {ρ : SubState (A × D)} {d : ℝ≥0∞}
    (hv : book.verify ≤ 4096) (hf : book.fixed ≤ (2 ^ 44)⁻¹)
    (hr : book.rate h cap ≤ 6 * ((2 ^ 160)⁻¹ + d)) (h0 : book.bank h cap ρ = 0) :
    book.bound ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) h q cap ρ ≤ eventAmp P q d * wt ρ ^ (2⁻¹ : ℝ) := by
  rw [book.bound_zero_bank _ q h0, rate_wt_root]
  calc (book.verify + q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (book.rate h cap ^ (2⁻¹ : ℝ) * wt ρ ^ (2⁻¹ : ℝ)) +
        book.fixed * wt ρ ^ (2⁻¹ : ℝ)
      ≤ (4096 + q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) *
          ((6 * ((2 ^ 160)⁻¹ + d)) ^ (2⁻¹ : ℝ) * wt ρ ^ (2⁻¹ : ℝ)) + (2 ^ 44)⁻¹ * wt ρ ^ (2⁻¹ : ℝ) := by
        gcongr
    _ = eventAmp P q d * wt ρ ^ (2⁻¹ : ℝ) := by
        rw [eventAmp, freshAmp]
        ring

variable {n : ℕ} {J : Type} {T : J → QReg} {X : QReg → Type} {D : QReg} {C H Q : Type}
  {val : ∀ {A : QReg}, SourceTree n T X A → C → SubState (A × D) → ℝ≥0∞}
  {layer : LayerMap T D} {iss : IssueMap n D C} {book : ReserveBook D C H Q}
  {cost : Q → TaggedPort n J → ℕ}

/-- **The event amplitude of a tagged source tree** at zero initial bank. -/
theorem tagged_eventAmp {P : ℕ} (hv : Unfolds val layer iss)
    (rules : GroupedRules val layer iss book ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) cost)
    (hcost : ∀ j b, cost j (.direct b) = 0) {A : QReg} (x : SourceTree n T X A) {q : ℕ}
    {cap : Q → ℕ} (hk : x.IsChargeBound (charge direct) q)
    (hs : ∀ j, x.IsChargeBound (charge (cost j)) (cap j))
    (h : H) (cl : C) (ρ : SubState (A × D)) (hi : book.valid h cl cap ρ)
    (h0 : book.bank h cap ρ = 0) {d : ℝ≥0∞} (hver : book.verify ≤ 4096)
    (hfix : book.fixed ≤ (2 ^ 44)⁻¹) (hr : book.rate h cap ≤ 6 * ((2 ^ 160)⁻¹ + d)) :
    val x cl ρ ^ (2⁻¹ : ℝ) ≤ eventAmp P q d * wt ρ ^ (2⁻¹ : ℝ) :=
  (tagged_backward hv rules hcost x hk hs h cl ρ hi).trans (bound_le_eventAmp book hver hfix hr h0)

/-! ## Initial rates of the forecast-averaged books -/

section rates

variable [Params] {H Q : Type} (seen : H → Fin n → Multiset View)
  {r : (Fin n → Multiset View) → ℝ≥0∞}

/-- The initial pooled rate at residual total `b`. -/
theorem pooled_tapeRate_le (res : (Q → ℕ) → ℕ) (hr : ∀ d, r d ≤ freshRate (2 ^ 160)⁻¹ d)
    {h : H} (h0 : seen h = 0) (cap : Q → ℕ) :
    tapeRate (Tapes.pooled n View) res seen r h cap ≤ 6 * ((2 ^ 160)⁻¹ + streamPrice (res cap)) := by
  unfold tapeRate
  rw [h0]
  refine (Tapes.expect_mono hr).trans ?_
  rw [expect_freshRate]
  gcongr
  exact pooled_start _

/-- The initial separate rate at residual vector `fun _ => s`. -/
theorem separate_tapeRate_le (res : (Q → ℕ) → Fin n → ℕ) (hr : ∀ d, r d ≤ freshRate (2 ^ 160)⁻¹ d)
    {h : H} (h0 : seen h = 0) {cap : Q → ℕ} {s : ℕ} (hs : res cap = fun _ => s) :
    tapeRate (Tapes.separate n View) res seen r h cap ≤
      6 * ((2 ^ 160)⁻¹ + MultiUser.Cover.coverMax
        (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight)) totalHeight subtreeHeight n s) := by
  unfold tapeRate
  rw [h0, hs]
  refine (Tapes.expect_mono hr).trans ?_
  rw [expect_freshRate, separate_start]

end rates

end leanSphincs.QuantumGame.Multi
