module

public import Proof.Quantum.Results.WideBridge
public import Proof.Qrpm.Wide.Polynomial

/-! # Single-key estimates at the wide game's depth and slot count -/

@[expose] public section

namespace leanSphincs.QuantumEstimates

open QuantumGame Spec
open scoped ENNReal

/-- **The model's advantage below the wide curve**: `d` rounds and `W` slots, coherent, cost at
most the direct wide curve at `d` rounds and `2 W` slots. -/
theorem advantage_le_wideCurve (p : Profile) (d W : ℕ)
    (a : Model.Quantum.Adversary 1 PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) d p.limit p.limit {.direct} W a ≤
      Parallel.Qrpm.wideCurve p d (2 * W) :=
  (ModelBridge.advantage_le_wide p d W p.limit p.limit a).trans
    (Parallel.Qrpm.wide_sampledWin_le p (ModelBridge.bounded_wideOf d W p.limit a))

end leanSphincs.QuantumEstimates
