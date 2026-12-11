module

public import Proof.LazyRun.Resample

@[expose] public section

/-! The public data of one public and structural sample (`sampleData`): the graph view's data of the
labels that the sample's material and answers give. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open HiddenCost GraphView Concrete

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

open Completeness SeedModel Graph Assembly Reduce HiddenGraph Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-- The data of one public/structural sample. -/
noncomputable def sampleData (keyOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) : PublicData :=
  GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining fixed)
    (splitAnswers highs remaining fixed))

end leanSphincs.Security.HiddenBridge
