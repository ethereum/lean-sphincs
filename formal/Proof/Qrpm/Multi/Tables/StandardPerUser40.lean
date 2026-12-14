module

public import Proof.Qrpm.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec

/-- Row standard/perUser/2^40, direct grid. -/
theorem rowGrid_standard_perUser_3_direct : RowGrid .standard .perUser 3 .direct := by
  unfold RowGrid
  decide +kernel

/-- Row standard/perUser/2^40, coherent grid. -/
theorem rowGrid_standard_perUser_3_coherent : RowGrid .standard .perUser 3 .coherent := by
  unfold RowGrid
  decide +kernel

/-- Row standard/perUser/2^40, exact boundaries of both modes. -/
theorem rowBoundary_standard_perUser_3 : RowBoundary .standard .perUser 3 := by
  unfold RowBoundary
  decide +kernel

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
