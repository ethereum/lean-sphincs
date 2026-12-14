module

public import Proof.Qrpm.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec

/-- Row standard/perUser/2^10, direct grid. -/
theorem rowGrid_standard_perUser_0_direct : RowGrid .standard .perUser 0 .direct := by
  unfold RowGrid
  decide +kernel

/-- Row standard/perUser/2^10, coherent grid. -/
theorem rowGrid_standard_perUser_0_coherent : RowGrid .standard .perUser 0 .coherent := by
  unfold RowGrid
  decide +kernel

/-- Row standard/perUser/2^10, exact boundaries of both modes. -/
theorem rowBoundary_standard_perUser_0 : RowBoundary .standard .perUser 0 := by
  unfold RowBoundary
  decide +kernel

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
