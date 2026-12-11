module

public import Proof.LazyRun.RichProgram

@[expose] public section

/-! The messages of the one-time keys in the public data of a graph view (`keyMessages`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params] [ShakeTable]

open Concrete

/-- The message of each one-time key: the root of the tree below it, or the FORS key at the bottom
layer (`GraphView.PublicData.keyMessage`). -/
def keyMessages (data : GraphView.PublicData) : OtsKey → HashInput := fun key =>
  data.keyMessage key.1 key.2.1 key.2.2

end leanSphincs.Security.HiddenBridge
