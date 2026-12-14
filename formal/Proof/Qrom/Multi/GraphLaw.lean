module

public import Proof.Qrom.Multi.GraphRuntime
public import Proof.Qrom.Multi.Erased
public import Proof.Qrom.Multi.Assignment

@[expose] public section

/-! # The ranked game of `n` keys through an erasable template program

The multi-user analogue of `Qrom.Assembly.Staged.rankedWin_le_programmed`. A template program `y`
over `Circuitₙ n` that erases, at the world `w`, to the graph program `graphQ` of the tables, keys
and labels of `w` has, in runtime 1 with record ports from **any** initial record `m₀`, the winning
mass of the graph program in runtime 1 (`cappedGraphWin_of_erases`). With the bound of the ranked
game by the graph program (`rankedWin_le_runtime1`) and the reindexing of the private tables and
the global assignment as one world (`avg_real`), a family `x R` of such programs bounds the ranked
game by its initial real comparison mass (`rankedWin_le_initial`). -/

namespace leanSphincs.QuantumGame.Multi.Shared

open _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid QuantumBridge Stopped Private Spec StaticWave GraphSigner QuantumGame.Qrom
open QuantumGame.Qrom.Assembly.Coordinates (tab)
open scoped ENNReal

variable (p : Profile) {n : ℕ} {A : Fin n → Word} (hA : Function.Injective A)

/-- **An erasable template program has the winning mass of the graph program**, from any initial
record of labels and memories. -/
theorem cappedGraphWin_of_erases (w : @Worldₙ p.params n) (R : Fin n → Bases)
    (b : TaggedAdversary n OnlyH) (y : QComp (@Circuitₙ p.params n) U U (Output n × Bool))
    (hy : letI := p.params
      Erases (rowsHwₙ p hA w) w y (graphQ p A (fun u ↦ tab (restrict w u)) R b
        (pkₙ p A (rowsₙ w)) (Ranked.labelsₙ p A (fun u ↦ tab (restrict w u)) (rowsₙ w))))
    (m₀ : @Labels p.params n) :
    letI := p.params
    letI : MeasurableSpace (Output n × Bool) := ⊤
    cappedGraphWin (rowsHwₙ p hA w) () p A (fun u ↦ tab (restrict w u)) R b (pkₙ p A (rowsₙ w))
        (Ranked.labelsₙ p A (fun u ↦ tab (restrict w u)) (rowsₙ w)) =
      (runtime1R DigestResponse Address (rowsHwₙ p hA w) m₀).evalDist₂ .instruments
        (realizeT w y) (SubState.basis ()) Won := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  exact congrArg (· Won) (hy.law m₀ (SubState.basis ())).symm

/-- **The ranked game of `n` keys is at most the initial real comparison mass** of any family of
template programs erasing to the graph program at every world. -/
theorem rankedWin_le_initial (b : TaggedAdversary n OnlyH) (m : Fin n → @QuantumGame.Qrom.Assembly.Selector.Memory p.params)
    (x : (Fin n → Bases) → QComp (@Circuitₙ p.params n) U U (Output n × Bool))
    (hx : letI := p.params
      ∀ (w : Worldₙ n) R, Erases (rowsHwₙ p hA w) w (x R) (graphQ p A (fun u ↦ tab (restrict w u))
        R b (pkₙ p A (rowsₙ w)) (Ranked.labelsₙ p A (fun u ↦ tab (restrict w u)) (rowsₙ w)))) :
    Ranked.rankedWin p hA (fun H ↦ unitaryOracle (hAct H)) b ≤
      avg fun R ↦ initialMass p hA m (x R) true :=
  (rankedWin_le_runtime1 p hA () b).trans (avg_real p hA m x _ fun w R ↦
    (cappedGraphWin_of_erases p hA w R b (x R) (hx w R) (∅, m)).le)

end leanSphincs.QuantumGame.Multi.Shared

end
