module

public import Proof.Qrom.Multi.Endpoints
public import Proof.Qrom.Multi.Grouped
public import Proof.Qrom.Multi.Guard
public import Proof.Qrom.Multi.Run
public import Proof.Qrom.Multi.ScanCutAt

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec QuantumGame.Qrom
  QuantumGame.Qrom.Assembly Coordinates _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable (p : Profile) {n P q B : ℕ} {A : Fin n → Word} (hA : Function.Injective A)
    {b : Adversary n P OnlyH}

variable (A) in
noncomputable def emptyAt (a : TaggedAdversary n OnlyH) : ℝ≥0∞ :=
  letI := p.params
  uncut p (emptyₙ n).2 (fun R ↦ programmedₙ p A R a)

/-- The marked graph is hidden once for the whole population and all directions of play. -/
theorem ranked_empty (hb : Bounded b q (min B (n * p.limit)) p.limit) :
    Ranked.rankedWin p hA scalar (serial P (regroup b)) ^ (2⁻¹ : ℝ) ≤
      emptyAt p A (serial P (regroup b)) ^ (2⁻¹ : ℝ) + hiddenAmp p n B P q := by
  let _ := p.params
  let a := serial P (regroup b)
  have ha := taggedBounded_serial_regroup b hb
  refine hidden_shift p hA (emptyₙ n).2 (fun R ↦ programmedₙ p A R a)
    (rankedWin_le_initial p hA a _ _ fun w R ↦ programmed_erasesₙ p A w a R hA) ?_
  intro R
  exact compare_layers p hA _ _ (programmedₙ_legal p A R a).disc
    (programmedₙ_safe p R a)
    (programmedₙ_sponge p A (fun pk ↦ (ha pk).1) (fun pk ↦ (ha pk).2.1) R)
    (programmedₙ_reads p A (fun pk ↦ (ha pk).1) (fun pk ↦ (ha pk).2.1) R)
    (grouped_programₙ p A R hb)

variable (A) in
noncomputable def prunedWin (a : TaggedAdversary n OnlyH) : ℝ≥0∞ :=
  letI := p.params
  avg fun w : Worldₙ n ↦ prunedAt p A w a

include hA in
theorem empty_pruned (hb : Bounded b q (min B (n * p.limit)) p.limit) :
    emptyAt p A (serial P (regroup b)) ^ (2⁻¹ : ℝ) ≤
      prunedWin p A (serial P (regroup b)) ^ (2⁻¹ : ℝ) + scanAmp p P q := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  let a := serial P (regroup b)
  have ha := taggedBounded_serial_regroup b hb
  refine Cut.root_shift _ _ _ fun w ↦ ?_
  have h := pruned_at_live p A w hA (b := a) (fun pk ↦ (ha pk).1)
  let F := fun r ↦ (Keyed.play hPort (oracleₙ n) w (issueAt p A w) (suffixAt p A w) r
    (userAt p A w a)).outcomeMeasure (entryAt p A w) Won
  have he := avg_congr (fun R ↦ law_factorₙ p A w a R)
  exact (Compare.root_mono (he.trans (avg_equiv (Equiv.curry (Fin n) Req Word).symm F)).le).trans h

/-- The two shifts are taken after averaging; the scan uses `P*q` scalar calls while
structural hiding uses exactly `q` layers. -/
theorem ranked_pruned (hb : Bounded b q (min B (n * p.limit)) p.limit) :
    Ranked.rankedWin p hA scalar (serial P (regroup b)) ^ (2⁻¹ : ℝ) ≤
      prunedWin p A (serial P (regroup b)) ^ (2⁻¹ : ℝ) + scanAmp p P q + hiddenAmp p n B P q :=
  (ranked_empty p hA hb).trans (add_le_add (empty_pruned p hA hb) le_rfl)

end leanSphincs.QuantumGame.Multi.Shared
