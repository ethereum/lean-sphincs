module

public import Proof.CoverPotential.Price
public import Proof.LazyRun.Saturation
public import Proof.LazyRun.RichProgram
public import Proof.Classification.Win
public import Proof.Scheme.Counter
public import Proof.Scheme.Encoding

@[expose] public section

/-! The input of a WOTS+C encoding trial is not the input of a position of the hash graph
(`encoding_not_graph`): their tweaks have different types. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph

/-- The input of an encoding trial differs from the input of a position of the graph. -/
theorem encoding_not_graph (parameter parameter' : PublicParameter) (position : Position) (payload payload' : HashInput)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tweakableHashInput parameter' (.encoding lay tree leaf) payload' ≠
      tweakableHashInput parameter position.domain payload := by
  intro heq
  have htag := congrArg TweakFields.type (tweakableInput_injective heq).1
  cases position <;> simp [Position.domain, hashDomainFields, instanceFields, treeFields] at htag

end leanSphincs.Security.ForsPotential
