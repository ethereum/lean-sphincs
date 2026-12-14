module

public import Proof.Qrom.Multi.Policies
public import Proof.Qrom.Multi.SerialValue
public import Proof.Qrom.Multi.BookStart
public import Proof.Qrom.Multi.SectorEnd

@[expose] public section

/-!
# The event amplitude of a committed sector

On the committed sector start `startₙ p A v H` (the global entry state cut to the sector `H` of the
global trial set) the source valuation `valueAt` of a bounded multi-user adversary has root at
most `eventAmp P q (forecastPrice p n B)` times the root weight of the sector
(`sector_eventAmp`). This takes only the grouped rules of the pooled and the separate book of the
**same** valuation, at the layer coefficient `√P`; the start is valid with zero bank for both
books (`valid_startₙ`, `bank_startₙ`), and the journals are empty. The pooled book runs at the
residual total `min B (n s)`, the separate book at `fun _ => s`, and the two initial prices give
`forecastPrice p n B` (`forecastPrice_eq_min`).

`sector_pruned_eventAmp` states the same bound for the keyed pruned game of the regrouped serial
expansion at the sector start, the form consumed by `keyed_integrate`, and
`prunedAt_eventAmp` integrates it over the committed sectors: the pruned game is at most
`eventAmp P q (forecastPrice p n B)² + n · commitment`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave Spec Security QuantumBridge _root_.Quantum _root_.Quantum.Qrom Qrom.Assembly
  StaticWave.Cut

variable (p : Profile) {n P q B : ℕ} (A : Fin n → Word) (v : @Worldₙ p.params n) (H : Address → DigestResponse)

/-- **The event amplitude of a committed sector**, from the grouped rules of both books. -/
theorem sector_eventAmp (hA : Function.Injective A)
    (rules : GroupedRules (valueAt p A v P) (letI := p.params; hwLayer (N := P) (emptyₙ n))
      (issAt p A v) (poolBook p A (@restrict p.params n v) H) ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) pooledCost)
    (rules' : GroupedRules (valueAt p A v P) (letI := p.params; hwLayer (N := P) (emptyₙ n))
      (issAt p A v) (sepBook p A (@restrict p.params n v) H) ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) separateCost)
    (b : Adversary n P Qrom.OnlyH) (hb : Bounded b q (min B (n * p.limit)) p.limit) :
    valueAt p A v P (b (pkAt p A v)) ([], fun _ ↦ none) (startₙ p A v H) ^ (2⁻¹ : ℝ) ≤
      eventAmp P q (forecastPrice p n B) * wt (startₙ p A v H) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  rw [forecastPrice_eq_min]
  exact forecast_eventAmp (valueAt_unfolds p A v P) rules rules' (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) le_rfl le_rfl le_rfl le_rfl hb (pkAt p A v) (fun _ ↦ Journal.start)
    (fun _ ↦ Journal.start) ([], fun _ ↦ none) (startₙ p A v H) (valid_startₙ H hA _)
    (bank_startₙ H hA _ _ _) (funext fun _ ↦ rfl) (valid_startₙ H hA _) (bank_startₙ H hA _ _ _)
    (funext fun _ ↦ rfl)

/-- **The keyed pruned game of the regrouped serial expansion** on a committed sector: the
premise of `keyed_integrate` with `e = eventAmp P q (forecastPrice p n B)`. -/
theorem sector_pruned_eventAmp (hA : Function.Injective A)
    (rules : GroupedRules (valueAt p A v P) (letI := p.params; hwLayer (N := P) (emptyₙ n))
      (issAt p A v) (poolBook p A (@restrict p.params n v) H) ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) pooledCost)
    (rules' : GroupedRules (valueAt p A v P) (letI := p.params; hwLayer (N := P) (emptyₙ n))
      (issAt p A v) (sepBook p A (@restrict p.params n v) H) ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) separateCost)
    (b : Adversary n P Qrom.OnlyH) (hb : Bounded b q (min B (n * p.limit)) p.limit) :
    (letI := p.params
     letI : MeasurableSpace (Output n × Bool) := ⊤
     Keyed.pruned hPort (oracleₙ n) v (issueAt p A v) (suffixAt p A v) Won (clearTest p A v)
      (userAt p A v (serial P (regroup b))) (fun _ ↦ none) (startₙ p A v H)) ^ (2⁻¹ : ℝ) ≤
      eventAmp P q (forecastPrice p n B) * wt (startₙ p A v H) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  rw [show userAt p A v (serial P (regroup b)) = logged (serial P (regroup b) (pkAt p A v)) from rfl,
    pruned_serial_regroup v MeasurableSpace.measurableSet_top (oracleₙ n) (issueAt p A v)
      (suffixAt p A v) (clearTest p A v) b (pkAt p A v) (fun _ ↦ none) (startₙ p A v H)]
  exact sector_eventAmp p A v H hA rules rules' b hb

/-- **The pruned game** of the regrouped serial expansion, integrated over the committed sectors
(`prunedAt_le`): `eventAmp² + n · commitment`. -/
theorem prunedAt_eventAmp (hA : Function.Injective A)
    (rules : ∀ H, Committed p A (@restrict p.params n v) H →
      GroupedRules (valueAt p A v P) (letI := p.params; hwLayer (N := P) (emptyₙ n))
        (issAt p A v) (poolBook p A (@restrict p.params n v) H) ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) pooledCost)
    (rules' : ∀ H, Committed p A (@restrict p.params n v) H →
      GroupedRules (valueAt p A v P) (letI := p.params; hwLayer (N := P) (emptyₙ n))
        (issAt p A v) (sepBook p A (@restrict p.params n v) H) ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ))
        separateCost)
    (b : Adversary n P Qrom.OnlyH) (hb : Bounded b q (min B (n * p.limit)) p.limit) :
    prunedAt p A v (serial P (regroup b)) ≤
      eventAmp P q (forecastPrice p n B) ^ 2 + n * Parallel.commitment p :=
  prunedAt_le p A v _ _ fun H hH ↦
    sector_pruned_eventAmp p A v H hA (rules H hH) (rules' H hH) b hb

end leanSphincs.QuantumGame.Multi.Shared
