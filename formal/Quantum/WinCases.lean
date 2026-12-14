module

public import Quantum.WinHits
public import Quantum.WinOutcome

@[expose] public section

/-!
# The cases of a classified outcome

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the route of
`quantum-security/OPEN-DECISIONS.md` §2). At any answer function, an accepted forgery's
classification splits into the single target hits (`Quantum/WinHits.lean`), the canonical
opening, and the WOTS+C cases that are not single hits:

* `PairedWots f pk seed message signature lay`: an encoding match at the key of layer `lay`, or a
  chain exception other than a forward match (two linked edges, two contacts, or an encoding
  marker with a contact);
* `wotsException_cases`: a WOTS+C exception at a key of a landed index is a target hit or paired;
* `classified_cases`: the classification's disjunction (`accepted_full_classification`) is a
  target hit (`answerTargets`), the canonical opening, or a landed index with a paired WOTS+C
  case;
* `classifiedOutcome_cases`: the same at the coin view of an outcome (`ClassifiedOutcome`).

**Status.** Deterministic; the canonical opening and the paired cases are later parts, as is the
reading of the targets at the coin view. No security theorem is proved here.
-/

namespace leanSphincs.Quantum

open Security Security.SignatureWitness Concrete

variable [Params]

section generic

variable [ShakeTable] (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
  (message : Message) (signature : Signature)

/-- **The WOTS+C cases that are not single hits** at the key of layer `lay` of the forgery's
path: an encoding match, or a chain exception other than a forward match. -/
def PairedWots (lay : Layer) : Prop :=
  let leaf := index f pk message signature
  let inputs := trace f pk message signature
  let reference := chosenWord f pk.parameter seed leaf lay
  let secret :=
    Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed
  ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
      (canonicalMessage f pk.parameter seed leaf lay) inputs ∨
    (∃ chain, Chain.TwoEdge f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) chain
      (reference chain)
      (Wots.frontier f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) reference secret
        chain) inputs) ∨
    (∃ left right, left ≠ right ∧
      Chain.Contact f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) left (reference left)
        (Wots.frontier f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) reference secret
          left) inputs ∧
      Chain.Contact f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) right
        (reference right)
        (Wots.frontier f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) reference secret
          right) inputs) ∨
    (∃ chain, Wots.EncodingMarker f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
        reference chain inputs ∧
      Chain.Contact f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) chain
        (reference chain)
        (Wots.frontier f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) reference secret
          chain) inputs)

variable {f pk seed message signature}

/-- **A WOTS+C exception at a key of a landed index is a target hit or paired.** -/
theorem wotsException_cases (hland : Landed (index f pk message signature)) {lay : Layer}
    (h : WotsException f pk seed message signature lay) :
    (∃ input ∈ trace f pk message signature,
      truncateHash (f input) ∈ answerTargets f pk seed input) ∨
      PairedWots f pk seed message signature lay := by
  rcases h with henc | hleaf | (⟨chain, hforward⟩ | htwo | hcontact | hmarker)
  · exact Or.inr (Or.inl henc)
  · exact Or.inl (leafOutputMatch_answerTarget hland hleaf)
  · exact Or.inl (forwardMatch_answerTarget hland hforward)
  · exact Or.inr (Or.inr (Or.inl htwo))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hcontact)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hmarker)))

/-- **The cases of the classification**: a target hit in the verifier's trace, the canonical
opening, or a landed index with a paired WOTS+C case. -/
theorem classified_cases
    (h : (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay =
        some (counter lay)) ∧
      CanonicalOpening f pk seed message signature counter
        (chosenWord f pk.parameter seed (index f pk message signature))) ∨
    (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
    (Landed (index f pk message signature) ∧
      ((∃ lay, WotsException f pk seed message signature lay) ∨
        ForsException f pk seed message signature))) :
    (∃ input ∈ trace f pk message signature,
      truncateHash (f input) ∈ answerTargets f pk seed input) ∨
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay =
        some (counter lay)) ∧
      CanonicalOpening f pk seed message signature counter
        (chosenWord f pk.parameter seed (index f pk message signature))) ∨
    (Landed (index f pk message signature) ∧
      ∃ lay, PairedWots f pk seed message signature lay) := by
  rcases h with hcanon | ⟨j, -, htree⟩ | ⟨hland, ⟨lay, hwots⟩ | hfors⟩
  · exact Or.inr (Or.inl hcanon)
  · exact Or.inl (treeHit_answerTarget htree)
  · rcases wotsException_cases hland hwots with hhit | hpaired
    · exact Or.inl hhit
    · exact Or.inr (Or.inr ⟨hland, lay, hpaired⟩)
  · exact Or.inl (forsException_answerTarget hfors)

end generic

section coin

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed)

/-- **The cases of a classified outcome** at the coin view of its read log, with the SHAKE256
table of the coins: a target hit in the verifier's trace, the canonical opening, or a landed
index with a paired WOTS+C case. -/
theorem classifiedOutcome_cases {coins : Coins} {o : OutcomeValue}
    (h : ClassifiedOutcome π seed coins o) :
    letI : ShakeTable := coinShakeTable coins
    (∃ input ∈ trace (coinView π coins o.2.2.1) (coinData π seed coins).publicKey o.1.1.1
        o.1.1.2,
      truncateHash (coinView π coins o.2.2.1 input) ∈
        answerTargets (coinView π coins o.2.2.1) (coinData π seed coins).publicKey seed input) ∨
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter (coinView π coins o.2.2.1)
        (coinData π seed coins).publicKey.parameter seed
        (index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey o.1.1.1 o.1.1.2) lay =
          some (counter lay)) ∧
      CanonicalOpening (coinView π coins o.2.2.1) (coinData π seed coins).publicKey seed
        o.1.1.1 o.1.1.2 counter
        (chosenWord (coinView π coins o.2.2.1) (coinData π seed coins).publicKey.parameter seed
          (index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey o.1.1.1
            o.1.1.2))) ∨
    (Landed (index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey o.1.1.1
        o.1.1.2) ∧
      ∃ lay, PairedWots (coinView π coins o.2.2.1) (coinData π seed coins).publicKey seed
        o.1.1.1 o.1.1.2 lay) :=
  let _ : ShakeTable := coinShakeTable coins
  classified_cases h

end coin

end leanSphincs.Quantum

end
