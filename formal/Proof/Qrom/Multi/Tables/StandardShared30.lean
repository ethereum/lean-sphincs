module

public import Proof.Qrom.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Tables

open Spec

/-- Row standard/shared/2^30. -/
theorem rowValid_standard_shared_2 : RowValid .standard .shared 2 := by
  unfold RowValid
  decide +kernel

end leanSphincs.QuantumGame.Multi.Tables
