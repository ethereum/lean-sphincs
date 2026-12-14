module

public import Proof.Qrom.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Tables

open Spec

/-- Row automated/shared/2^10. -/
theorem rowValid_automated_shared_0 : RowValid .automated .shared 0 := by
  unfold RowValid
  decide +kernel

end leanSphincs.QuantumGame.Multi.Tables
