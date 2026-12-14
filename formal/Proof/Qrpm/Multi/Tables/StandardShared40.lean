module

public import Proof.Qrpm.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec

/-- Row standard/shared/2^40, direct grid. -/
theorem rowGrid_standard_shared_3_direct : RowGrid .standard .shared 3 .direct := by
  unfold RowGrid
  decide +kernel

/-- Row standard/shared/2^40, coherent grid. -/
theorem rowGrid_standard_shared_3_coherent : RowGrid .standard .shared 3 .coherent := by
  unfold RowGrid
  decide +kernel

/-- Row standard/shared/2^40, exact boundaries of both modes. -/
theorem rowBoundary_standard_shared_3 : RowBoundary .standard .shared 3 := by
  unfold RowBoundary
  decide +kernel

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
