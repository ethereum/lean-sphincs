module

public import Proof.Qrpm.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec

/-- Row standard/shared/2^20, direct grid. -/
theorem rowGrid_standard_shared_1_direct : RowGrid .standard .shared 1 .direct := by
  unfold RowGrid
  decide +kernel

/-- Row standard/shared/2^20, coherent grid. -/
theorem rowGrid_standard_shared_1_coherent : RowGrid .standard .shared 1 .coherent := by
  unfold RowGrid
  decide +kernel

/-- Row standard/shared/2^20, exact boundaries of both modes. -/
theorem rowBoundary_standard_shared_1 : RowBoundary .standard .shared 1 := by
  unfold RowBoundary
  decide +kernel

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
