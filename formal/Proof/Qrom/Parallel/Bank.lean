module

public import Proof.Qrom.Parallel.Reserve
public import Proof.Quantum.Parallel.Forecast
public import Proof.Quantum.Parallel.Fresh

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Parallel

open Assembly Assembly.Staged Private Stopped StaticWave GraphSigner Coordinates QuantumBridge
  Spec Security Graph TargetAssignment _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid leanSphincs.Quantum.Fibers
open scoped ENNReal Classical

attribute [local instance] storeDec

variable (p : Profile) (N : ℕ)

/-- Every forecast freezes its targets during one direct layer. This holds on the
whole input space, including repeated addresses and entangled spectators. -/
theorem frozen_layer (P : Word) (w : @World p.params) (H : Digests) : LayerStep p P w H N := by
  let _ := p.params
  intro A i E e j s ρ
  refine Cut.forecast_layer (X := DigestResponse) (Z := Address) empty i E e ρ
    (event p P w H j) j.seen s (fun t ↦ 6 * rateH t) ?_
  intro d σ
  exact _root_.Quantum.Parallel.rpow_inv_two_potential_serialOp_cellTargetBad_le
    (P := N) (E := E)
    (fun _ _ ↦ tgtH (parameter p P w) (chains p P w) (forest p P w) (boundaryLabels p P w)
      (rows w) (rootHash p P w) (keptLeaves d) (visited p P w j) (selected p P w H)
      (installed p P w j) (staticAt p P w)) (rateH_ne_top d)
    (freshBound_badH _ _ _ _ _ _ _ _ _ _ d) (hwEmpty _ _) empty σ.posSemidef

theorem pruned_bound {q : ℕ} {b : Parallel.Adversary N OnlyH} (hb : Parallel.Bounded b q p.limit) :
    prunedWin p (Parallel.serial N b) ≤ Parallel.event p N q ^ 2 + Parallel.commitment p :=
  pruned_grouped p N (frozen_layer p N) hb

end leanSphincs.QuantumGame.Qrom.Parallel
