module

public import Proof.Qrom.Multi.BookFirst
public import Proof.Qrom.Multi.BookRepeat
public import Proof.Qrom.Multi.Rules

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Spec _root_.Quantum

/-- A request spends its residual on both paths, including when the signer returns no answer.
Only a first request samples a word and projects away the prior window. -/
theorem bookRequest {p : Profile} {n : ℕ} {A : Fin n → Word} {v : @Worldₙ p.params n}
    {H : Qrom.Digests} (hA : Function.Injective A) (hc : Committed p A (@restrict p.params n v) H) :
    RequestLaw p A v H := by
  intro c Q T res u m cap cap' j cl D ρ E e k
  cases hm : cl.2 (u,m) with
  | none => exact bookFirst hA hc hm
  | some z => exact bookRepeat hA hc hm

end leanSphincs.QuantumGame.Multi.Shared
