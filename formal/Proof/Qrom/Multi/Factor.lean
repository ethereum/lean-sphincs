module

public import Proof.Qrom.Multi.Resolve
public import Proof.Qrom.Multi.Signer
public import Proof.Qrom.Multi.LiveCells
public import Proof.Qrom.Multi.Judge
public import Proof.Quantum.Multi.Award

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly Coordinates Security.GraphView
open scoped ENNReal

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n)

noncomputable def issueAt (z : Word) (u : Fin n) : Answer (@Circuitₙ p.params n) :=
  letI := p.params
  fun m B ↦ liftₙ u (Staged.issue p (A u) (restrict w u) z m B)

noncomputable def suffixAt :=
  letI := p.params
  judgeₙ p A (restrict w)

noncomputable def clearTest (B : QReg) :=
  letI := p.params
  Scan.clear (fun u ↦ Staged.par p (A u) (tab (restrict w u)))
    (fun u ↦ Staged.data p (A u) (restrict w u)) (limit p) B (GMem n Coord Selector.Memory)

theorem issueAt_eq (R : Fin n → Bases) :
    issueₙ p A (dataₙ p A w) R = fun u m ↦ issueAt p A w (R u m) u m := by
  let _ := p.params
  funext u m B
  unfold issueₙ
  rw [publishSign_congr p (A u) (R u) (dataₙ_slot p (A := A) w u)]
  rfl

variable (b : TaggedAdversary n Qrom.OnlyH)

/-- The public bytes include all public surrogate strings. -/
noncomputable def userAt : QComp (taggedSpec n Qrom.OnlyH) U U (Multi.Output n) :=
  letI := p.params
  Multi.logged (b fun u ↦ Staged.publicBytes p (A u) (restrict w u) ++
    (Surrogates.nodes p (tab (restrict w u))).flatten)

/-- Memoization is by user and message, not message alone. -/
noncomputable def prunedAt : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
  Keyed.pruned hPort (oracleₙ n) w (issueAt p A w) (suffixAt p A w) Won
    (clearTest p A w) (userAt p A w b) (fun _ ↦ none) (entryAt p A w)

end leanSphincs.QuantumGame.Multi.Shared
