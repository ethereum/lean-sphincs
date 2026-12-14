module

public import Proof.Qrom.Multi.SectorCharge
public import Proof.Qrom.Multi.SectorPlay
public import Proof.Qrom.Multi.Factor

@[expose] public section

/-!
# The pruned game of all users integrates over one global sector

For the pruned comparison game `prunedAt p A w b` of the shared `H`:

* the verifier suffix makes reads only (`suffixAt_free`), the lifted signing blocks and the
  global setup program graph cells only (`issueAt_free`, `setupPrefix_free`), so none programs a
  trial of any user;
* every key's clear window consists of `120`-byte digest addresses, never a trial
  (`clearTest_secInvariant`).

Hence the game splits over the global trial sector (`prunedAt_split`) and, given only the bound at
the entry of every sector committed for all users, `prunedAt ≤ e² + n · commitment`
(`prunedAt_le`). The static failure of all users is paid once.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly Qrom.Assembly.Coordinates Qrom.Assembly.Staged
open scoped ENNReal

attribute [local instance] labelsDec

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n)

/-- **The verifier suffix programs nothing.** -/
theorem suffixAt_free (o : Multi.Output n) :
    letI := p.params
    IFreeM.IsChargeBound (suffixAt p A w o)
      (portCharge (sectorCharge (Coordₙ n) (Fin n → Selector.Memory)
        (trials p A (restrict w)))) 0 := by
  let _ := p.params
  unfold suffixAt judgeₙ
  exact readProg_free _ _ _ _ (within_verify _ _ _ _ _ _)

/-- **Every key's clear window misses the global trials.** -/
theorem clearTest_secInvariant (B : QReg) (k : Keyed.Key n) (u : Word) :
    letI := p.params
    Sector.SecInvariant (trials p A (restrict w)) (clearTest p A w B k u) := by
  let _ := p.params
  exact clearAt_secInvariant (S := Coordₙ n) (M := Fin n → Selector.Memory)
    (fun b ↦ location_notMem_trials _ _ k.2 b) B (limit p) u

variable (b : TaggedAdversary n Qrom.OnlyH)

/-- **The pruned game of all users splits over the global trial sector.** -/
theorem prunedAt_split :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    prunedAt p A w b = ∑' i, Keyed.pruned hPort (oracleₙ n) w (issueAt p A w) (suffixAt p A w) Won
      (clearTest p A w) (userAt p A w b) (fun _ ↦ none)
      (Sector.cut (trials p A (restrict w)) (Sector.extendFn (trials p A (restrict w)) i)
        (entryAt p A w)) := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  exact keyed_split hPort w (issueAt p A w) (suffixAt p A w) Won (emptyₙ n) _ (setupPrefix p A w)
    (clearTest p A w) MeasurableSpace.measurableSet_top (setupPrefix_free p A w)
    (fun u m E e z ↦ issueAt_free p A w z u m E e) (suffixAt_free p A w)
    (clearTest_secInvariant p A w) (userAt p A w b) (fun _ ↦ none)

/-- **The pruned game of all users**: if at the entry of every sector committed for all users
the root win is at most `e` times the root weight, then `prunedAt ≤ e² + n · commitment`. -/
theorem prunedAt_le (e : ℝ≥0∞)
    (h : letI := p.params
      letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
      ∀ H, Committed p A (restrict w) H →
        let ρ := Sector.cut (trials p A (restrict w)) H (entryAt p A w)
        Keyed.pruned hPort (oracleₙ n) w (issueAt p A w) (suffixAt p A w) Won (clearTest p A w)
          (userAt p A w b) (fun _ ↦ none) ρ ^ (2⁻¹ : ℝ) ≤ e * Cut.wt ρ ^ (2⁻¹ : ℝ)) :
    prunedAt p A w b ≤ e ^ 2 + n * Parallel.commitment p := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  exact keyed_integrate hPort w (issueAt p A w) (suffixAt p A w) Won (emptyₙ n)
    (setupPrefix p A w) (clearTest p A w) MeasurableSpace.measurableSet_top
    (setupPrefix_free p A w) (fun u m E e z ↦ issueAt_free p A w z u m E e)
    (suffixAt_free p A w) (clearTest_secInvariant p A w) (userAt p A w b) (fun _ ↦ none) e h

end leanSphincs.QuantumGame.Multi.Shared

end
