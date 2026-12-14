module

public import Proof.Qrom.Multi.Sequence
public import Proof.Qrom.Multi.Setup
public import Proof.Qrom.Multi.Scanned

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly Qrom.Assembly.Staged
  Coordinates Security.GraphView

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n)

/-- The public slot, not the entire private expansion table, is returned by the boundary read. -/
theorem initial_return (u : Fin n) :
    letI := p.params
    realizeT (restrict w u) (initialStage p (A u)) =
      (setup p (A u) (restrict w u)).bind fun _ ↦ QuantumComp₂.pure (dataₙ p A w u) := by
  let _ := p.params
  have ht := dataₙ_slot p (A := A) w u
  unfold dataₙ at ht
  dsimp only at ht
  unfold initialStage setup
  dsimp only
  erw [Cut.fetch_bind, QuantumComp₂.bind_assoc]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  rw [install_congr p (A u) _ U ht, schedule_congr p (A u) ht]
  erw [realizeT_bind₂, QuantumComp₂.bind_assoc]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  erw [Cut.fetch_bind]
  rfl

theorem setup_return :
    letI := p.params
    realizeT w (setupₙ p A) = (setupPrefix p A w).bind fun _ ↦ QuantumComp₂.pure (dataₙ p A w) := by
  let _ := p.params
  unfold setupₙ setupPrefix
  refine realize_seqUsers w _ _ _ fun u ↦ ?_
  exact (realizeT_liftₙ w u (initialStage p (A u))).trans
    ((congrArg (liftR u) (initial_return p A w u)).trans
      (liftR_bind₂ u (setup p (A u) (restrict w u)) (fun _ ↦ QuantumComp₂.pure (dataₙ p A w u))))

end leanSphincs.QuantumGame.Multi.Shared
