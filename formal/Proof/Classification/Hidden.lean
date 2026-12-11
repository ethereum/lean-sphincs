module

public import Proof.Scheme.DigestView
public import Proof.Classification.Fors
public import Proof.Classification.Wots

@[expose] public section

/-! Events of the hidden-row proof: a chain exception gives a hidden predecessor guess or a chain
output match (`ChainException.hidden_or_output`). -/

open OracleComp OracleSpec

namespace leanSphincs.Security.Wots

variable [Params]
open Concrete Chain

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
  (tree : TreeIndex) (leaf : LeafIndex) (reference : Encoding) (secret : ChainIndex → Digest)

def HiddenPredecessor (trace : List HashInput) : Prop :=
  ∃ (index : ChainIndex) (step : ChainStep), step.val < (reference index).val ∧
    tweakableHashInput parameter (.chain lay tree leaf index step)
      (bytesLE hashBytes (honestChain f parameter lay tree leaf index (secret index) step.val)) ∈ trace

def ChainOutputMatch (trace : List HashInput) : Prop :=
  ∃ (index : ChainIndex) (step : ChainStep) (payload : Digest),
    tweakableHashInput parameter (.chain lay tree leaf index step) (bytesLE hashBytes payload) ∈ trace ∧
    ChainHit f parameter lay tree leaf index (secret index) step.val step.isLt payload

theorem contact_hidden_or_output (trace : List HashInput) (index : ChainIndex)
    (h : Contact f parameter lay tree leaf index (reference index)
      (frontier f parameter lay tree leaf reference secret index) trace) :
    HiddenPredecessor f parameter lay tree leaf reference secret trace ∨
      ChainOutputMatch f parameter lay tree leaf secret trace := by
  obtain ⟨step, payload, hstep, htrace, hvalue⟩ := h
  by_cases heq : payload = honestChain f parameter lay tree leaf index (secret index) step.val
  · exact Or.inl ⟨index, step, by omega, heq ▸ htrace⟩
  · refine Or.inr ⟨index, step, payload, htrace, heq, ?_⟩
    simpa only [frontier, hstep] using hvalue

theorem ChainException.hidden_or_output {trace : List HashInput}
    (h : ChainException f parameter lay tree leaf reference secret trace) :
    HiddenPredecessor f parameter lay tree leaf reference secret trace ∨
      ChainOutputMatch f parameter lay tree leaf secret trace := by
  rcases h with ⟨index, step, payload, _, htrace, hhit⟩ |
    ⟨index, first, second, payload, middle, _, hsecond, _, htrace, _, hvalue⟩ |
    ⟨left, right, _, hcontact, _⟩ | ⟨index, _, hcontact⟩
  · exact Or.inr ⟨index, step, payload, htrace, hhit⟩
  · exact contact_hidden_or_output f parameter lay tree leaf reference secret trace index
      ⟨second, middle, hsecond, htrace, hvalue⟩
  · exact contact_hidden_or_output f parameter lay tree leaf reference secret trace left hcontact
  · exact contact_hidden_or_output f parameter lay tree leaf reference secret trace index hcontact

end leanSphincs.Security.Wots

namespace leanSphincs.Security.Fors

variable [Params] [ShakeTable]
open Concrete

end leanSphincs.Security.Fors
