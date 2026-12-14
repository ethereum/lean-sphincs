module

public import Proof.Qrom.Multi.ScanCut
public import Proof.Qrom.Multi.LiveSigner
public import Proof.Qrom.Multi.Factor
public import Proof.Quantum.Multi.Inline

@[expose] public section

/-!
# The amortized scan cut of the shared tagged scalar expansion

For distinct public fields `A` and a tagged `OnlyH` adversary with at most `q` direct calls on
every path, whatever the public keys and the number of signing requests of any user, the
uncut game at the fixed global value `w` exceeds the pruned game by at most `√(q L / 2^160)` in
amplitude, `L = limit p`:

`√(E_R play_R) ≤ √prunedAt + √(q L / 2^160)`  (`pruned_at_live`).

This is `Scan.scan_cut_entry` on the global runtime `oracleₙ n`: the setup prefix is free
(`setup_live`), every lifted signing block of a requested key is free (`issue_live_lift`), and
the keyed clear windows are those of the physical digest fibers of all users.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave QuantumBridge Spec Security Security.GraphView Concrete
  Qrom.Assembly Qrom.Assembly.Coordinates Qrom.Assembly.PriorGrade _root_.Quantum
  _root_.Quantum.Qrom
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Keyed (Memo Key)
open scoped ENNReal

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n)

/-- **The amortized scan cut at a fixed global value.** -/
theorem pruned_at_live (hA : Function.Injective A) {b : TaggedAdversary n Qrom.OnlyH} {q : ℕ}
    (hb : ∀ pk, IFreeM.IsChargeBound (b pk) (Multi.charge Multi.direct) q) :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    avg (fun R ↦ (Keyed.play hPort (oracleₙ n) w (issueAt p A w) (suffixAt p A w) R
      (userAt p A w b)).outcomeMeasure (entryAt p A w) Won) ^ (2⁻¹ : ℝ) ≤
      prunedAt p A w b ^ (2⁻¹ : ℝ) + ((q : ℝ≥0∞) * limit p / 2 ^ 160) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  exact Scan.scan_cut_entry (Scan.pars p A (restrict w)) (Scan.datas p A (restrict w)) hPort
    (emptyₙ n) w
    (issueAt p A w) (suffixAt p A w) Won MeasurableSpace.measurableSet_top
    (Scan.par_injective p hA _) (limit p) (setup_live p A w)
    (fun _ u _ z hz B ↦ by
      unfold issueAt liftₙ
      exact issue_live_lift p A w hA u (fun _ _ ↦ trivial) z
        (by rw [hz]; exact Option.some_ne_none z) B)
    (userAt p A w b) (Multi.charge_logSigns _ [] (hb _))

end leanSphincs.QuantumGame.Multi.Shared
