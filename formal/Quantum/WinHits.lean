module

public import Quantum.AnswerLabels

@[expose] public section

/-!
# The first-order cases of the classification as target hits

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the route of
`quantum-security/OPEN-DECISIONS.md` §2). With the canonical graph labels read off an answer
function (`graphLabels`, `Quantum/AnswerLabels.lean`), the classical refinement applies at that
function: the cases of the classification that are single hits are a trace input whose hash value
is the target at its address (`targets`, at most one per input, never at the canonical input):

* `answerTargets f pk seed input`: the target of `input` in the structural table of the labels of
  `f` (`graphTable`).
* `treeHit_answerTarget`: a tree hit (`treeHit_hit`);
* `forsException_answerTarget`: a FORS exception, whose recovery the verifier runs
  (`forsException_hit`, `verification_fors_run`);
* `leafOutputMatch_answerTarget`, `forwardMatch_answerTarget`: a WOTS+C leaf output match and a
  forward chain match at a key of a landed index (`leafOutput_hit`, `chainOutput_hit`).

**Status.** Deterministic; the remaining cases (the canonical opening, the encoding match and the
chain cases that are hits only in pairs) and the reading at the coin view are later parts. No
security theorem is proved here.
-/

namespace leanSphincs.Quantum

open Security Security.SignatureWitness Security.HiddenBridge Concrete

variable [Params] [ShakeTable] (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)

/-- **The target of an input** in the structural table of the labels read off `f`. -/
noncomputable def answerTargets (input : HashInput) : Finset Digest :=
  TargetAssignment.targets pk.parameter
    (graphTable f pk.parameter seed (graphLabels f pk.parameter seed)) input

variable {f pk seed} {message : Message} {signature : Signature}

/-- **A tree hit is a target hit** in the verifier's trace. -/
theorem treeHit_answerTarget {j : ℕ} (h : TreeHit f pk seed message signature j) :
    ∃ input ∈ trace f pk message signature,
      truncateHash (f input) ∈ answerTargets f pk seed input :=
  treeHit_hit f pk.parameter seed _ (consistent_graphLabels f pk.parameter seed)
    (boundaryCorrect_graphLabels f pk.parameter seed) pk rfl message signature j h

/-- **A FORS exception is a target hit** in the verifier's trace. -/
theorem forsException_answerTarget (h : ForsException f pk seed message signature) :
    ∃ input ∈ trace f pk message signature,
      truncateHash (f input) ∈ answerTargets f pk seed input := by
  obtain ⟨input, hin, hout⟩ := forsException_hit f pk.parameter seed _
    (consistent_graphLabels f pk.parameter seed) _ _ _ h.1
  exact ⟨input, verification_fors_run f pk message signature input hin, hout⟩

/-- **A WOTS+C leaf output match at a key of a landed index is a target hit.** -/
theorem leafOutputMatch_answerTarget {index : Index} (hland : Landed index) {lay : Layer}
    (h : Wots.LeafOutputMatch f pk.parameter lay (keyTree index lay) (keyLeaf index lay)
      (Completeness.otsSecret f pk.parameter lay (keyTree index lay) (keyLeaf index lay) seed)
      (trace f pk message signature)) :
    ∃ input ∈ trace f pk message signature,
      truncateHash (f input) ∈ answerTargets f pk seed input :=
  leafOutput_hit f pk.parameter seed _ (consistent_graphLabels f pk.parameter seed) lay _ _
    ⟨index, hland, rfl, rfl⟩ _ h

/-- **A forward chain match at a key of a landed index is a target hit.** -/
theorem forwardMatch_answerTarget {index : Index} (hland : Landed index) {lay : Layer}
    {chain : ChainIndex} {reference : Digit}
    (h : Chain.ForwardMatch f pk.parameter lay (keyTree index lay) (keyLeaf index lay) chain
      (Completeness.otsSecret f pk.parameter lay (keyTree index lay) (keyLeaf index lay) seed
        chain) reference (trace f pk message signature)) :
    ∃ input ∈ trace f pk message signature,
      truncateHash (f input) ∈ answerTargets f pk seed input := by
  obtain ⟨step, payload, -, hmem, hhit⟩ := h
  exact chainOutput_hit f pk.parameter seed _ (consistent_graphLabels f pk.parameter seed) lay _ _
    ⟨index, hland, rfl, rfl⟩ _ ⟨chain, step, payload, hmem, hhit⟩

end leanSphincs.Quantum

end
