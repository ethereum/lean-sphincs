module

public import Proof.Qrom.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Tables

open Spec

/-- Row automated/perUser/2^10. -/
theorem rowValid_automated_perUser_0 : RowValid .automated .perUser 0 := by
  unfold RowValid
  decide +kernel

end leanSphincs.QuantumGame.Multi.Tables
