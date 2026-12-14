module

public import Proof.Qrom.Multi.BookLayer
public import Proof.Qrom.Multi.BookLeaf
public import Proof.Qrom.Multi.BookLocal
public import Proof.Qrom.Multi.IssueLaw
public import Proof.Qrom.Multi.Pruned
public import Proof.Qrom.Multi.SectorEnd
public import Proof.Qrom.Multi.SectorFunds

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave Spec Security _root_.Quantum _root_.Quantum.Qrom StaticWave.Cut
open scoped ENNReal

variable (p : Profile) {n P q B : ℕ} {A : Fin n → Word}

/-- A request theorem at an arbitrary tape forecast and remaining capacity. The physical
state, public transcript and message memo do not depend on the forecast used to bound them. -/
def RequestLaw (A : Fin n → Word) (v : @Worldₙ p.params n) (H : Qrom.Digests) : Prop :=
  ∀ c {Q : Type} (T : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → T.Res)
    (u : Fin n) (m : Req) cap cap' j cl {D : QReg} (ρ : SubState (D × BookD p n))
    (E : QReg) (e : D ≃ U × E) (k : ℕ), AtRequest p A v H c T res u m cap cap' j cl ρ E e k

section
variable {v : @Worldₙ p.params n} {H : Qrom.Digests}

theorem rules_of_request (hA : Function.Injective A) (hc : Committed p A (@restrict p.params n v) H)
    (hr : RequestLaw p A v H) {Q : Type} (T : Tapes n (@ForsPrice.View p.params))
    (res : (Q → ℕ) → T.Res) (cost : Q → TaggedPort n (Fin P → Unit) → ℕ)
    (step : ∀ cap u m, res (ReserveBook.after cost cap (.sign u m)) = T.step (res cap) u)
    (allows : ∀ {cap u m}, (∀ i, cost i (.sign u m) ≤ cap i) → T.Allows (res cap) u) :
    GroupedRules (valueAt p A v P) (layerₙ p n P) (issAt p A v)
      (bookOf p A (@restrict p.params n v) H T res) (widthₙ P) cost := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bookOf_leaf p A v hA hc T res (widthₙ P) (issueAt p A v) (clearTest p A v) P
  · exact fun o ↦ bookOf_prim T res o
  · exact fun b ↦ bookOf_layer T res b
  · intro k D u m E e j cl cap ρ hcost
    exact hr (widthₙ P) T res u m cap _ j cl ρ E e k (allows hcost) (step cap u m)

end

theorem pruned_of_request (hA : Function.Injective A)
    (hr : ∀ v H, Committed p A (@restrict p.params n v) H → RequestLaw p A v H)
    {b : Adversary n P Qrom.OnlyH} (hb : Bounded b q (min B (n * p.limit)) p.limit) :
    prunedWin p A (serial P (regroup b)) ≤
      eventAmp P q (forecastPrice p n B) ^ 2 + n * Parallel.commitment p := by
  let _ := p.params
  refine avg_le fun v ↦ prunedAt_le p A v _ _ fun H hc ↦ ?_
  have h {Q : Type} := rules_of_request p (P := P) (Q := Q) hA hc (hr v H hc)
  exact sector_pruned_eventAmp p A v H hA
    (h (Tapes.pooled n ForsPrice.View) pooledRes pooledCost pooledRes_after pooledRes_allows)
    (h (Tapes.separate n ForsPrice.View) separateRes separateCost separateRes_after separateRes_allows)
    b hb

end leanSphincs.QuantumGame.Multi.Shared
