module

public import Proof.Qrom.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Tables

open Spec

/-- Row standard/perUser/2^40. -/
theorem rowValid_standard_perUser_3 : RowValid .standard .perUser 3 := by
  unfold RowValid
  decide +kernel

end leanSphincs.QuantumGame.Multi.Tables
