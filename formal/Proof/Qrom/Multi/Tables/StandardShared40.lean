module

public import Proof.Qrom.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Tables

open Spec

/-- Row standard/shared/2^40. -/
theorem rowValid_standard_shared_3 : RowValid .standard .shared 3 := by
  unfold RowValid
  decide +kernel

end leanSphincs.QuantumGame.Multi.Tables
