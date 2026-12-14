module

public import Proof.Qrom.Multi.Factor
public import Proof.Qrom.Multi.Valuation
public import Proof.Quantum.Multi.Layer

@[expose] public section

/-!
# The source valuation of the multi-user QROM pruned game

The keyed pruned game `prunedAt` of the serial expansion of a multi-user parallel adversary on
`OnlyH`, at the global comparison runtime `oracleₙ n`, is the source valuation `valueAt` at the
empty log, the empty memo and the entry state, also for the regrouped adversary.

* `valueAt`, `issAt`: the valuation and the one-request operator at the concrete signer
  `issueAt`, judge `suffixAt` and openings `clearTest`.
* `valueAt_unfolds`: its one-step equations, each direct layer being `hwLayer (emptyₙ n)`.
* `prunedAt_serial`, `prunedAt_regroup`: the pruned game of `serial P b` and of
  `serial P (regroup b)` is `valueAt p A w P (b pk) ([], fun _ ↦ none) (entryAt p A w)`.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly Coordinates Security.GraphView
open scoped ENNReal

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n) (P : ℕ)

/-- **The source valuation** of the multi-user QROM pruned game. -/
noncomputable def valueAt {B : QReg}
    (x : SourceTree n (Parallel.reg P Qrom.OnlyH) (QuantumComp₂.Leaf U (Forgery n)) B)
    (c : Ctx n) (ρ : SubState (B × (@oracleₙ p.params n).D)) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output n × Bool) := ⊤
  value hPort (oracleₙ n) w (issueAt p A w) (suffixAt p A w) Won (clearTest p A w) P x c ρ

/-- **The one-request operator**: the memoized signer `issueAt` with openings `clearTest`. -/
noncomputable def issAt : IssueMap n (@oracleₙ p.params n).D (Ctx n) :=
  letI := p.params
  keyedIss (oracleₙ n) w (issueAt p A w) (clearTest p A w)

/-- **The one-step equations** of the source valuation; a direct layer is `hwLayer (emptyₙ n)`. -/
theorem valueAt_unfolds :
    letI := p.params
    Unfolds (valueAt p A w P) (hwLayer (N := P) (emptyₙ n)) (issAt p A w) := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  exact value_unfolds hPort (oracleₙ n) w (issueAt p A w) (suffixAt p A w) (clearTest p A w)
    MeasurableSpace.measurableSet_top P

/-- The public keys of all users, as in `userAt`. -/
noncomputable def pkAt : Fin n → PK :=
  letI := p.params
  fun u ↦ Staged.publicBytes p (A u) (restrict w u) ++
    (Surrogates.nodes p (tab (restrict w u))).flatten

theorem userAt_serial (b : Adversary n P Qrom.OnlyH) :
    userAt p A w (serial P b) = logged (expand (b (pkAt p A w))) :=
  rfl

/-- **The serial expansion**: its pruned game is the source valuation at the start. -/
theorem prunedAt_serial (b : Adversary n P Qrom.OnlyH) :
    prunedAt p A w (serial P b) =
      valueAt p A w P (b (pkAt p A w)) ([], fun _ ↦ none) (entryAt p A w) :=
  rfl

/-- **The regrouped serial expansion** has the same pruned game: the moves cancel. -/
theorem prunedAt_regroup (b : Adversary n P Qrom.OnlyH) :
    prunedAt p A w (serial P (regroup b)) =
      valueAt p A w P (b (pkAt p A w)) ([], fun _ ↦ none) (entryAt p A w) := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  exact pruned_serial_regroup w MeasurableSpace.measurableSet_top (oracleₙ n) (issueAt p A w)
    (suffixAt p A w) (clearTest p A w) b (pkAt p A w) (fun _ ↦ none) (entryAt p A w)

end leanSphincs.QuantumGame.Multi.Shared
