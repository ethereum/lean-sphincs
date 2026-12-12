module

public import Proof.Classification.Reference
public import Proof.GraphView.Targets

@[expose] public section

/-! The canonical encoding search of a one-time key as an oracle computation (`search`): under a fixed
hash function it returns the first accepted counter and encoding (`eval_search`, `firstEncoding`). -/

open OracleComp OracleSpec

namespace leanSphincs.Security.ReferenceChoice

variable [Params] [ShakeTable]
open Concrete Completeness Prefix TargetAssignment

attribute [local instance] Classical.propDecidable
attribute [local irreducible] firstEncoding encodingAttemptLimit encode

def search (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) : Nat → Nat → OracleComp HashSpec (Option (Counter × Encoding))
  | 0, _ => pure none
  | attempts + 1, start => do
      let found ← encode parameter lay tree leaf message (BitVec.ofNat counterBits start)
      match found with
      | none => search parameter lay tree leaf message attempts (start + 1)
      | some encoding => pure (some (BitVec.ofNat counterBits start, encoding))

omit [ShakeTable] in
theorem eval_search (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) (attempts start : Nat) :
    evalWithAnswerFn f (search parameter lay tree leaf message attempts start) =
      firstEncoding f parameter lay tree leaf message attempts start := by
  induction attempts generalizing start with
  | zero => simp only [search, firstEncoding, evalWithAnswerFn_pure]
  | succ attempts ih =>
      cases he : evalWithAnswerFn f (encode parameter lay tree leaf message
          (BitVec.ofNat counterBits start) : OracleComp HashSpec (Option Encoding)) <;>
        simp only [search, evalWithAnswerFn_bind, firstEncoding, he, evalWithAnswerFn_pure, ih]

end leanSphincs.Security.ReferenceChoice
