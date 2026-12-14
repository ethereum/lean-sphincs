module

public import Proof.Qrpm.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec

/-- Row automated/shared/2^40, direct grid. -/
theorem rowGrid_automated_shared_3_direct : RowGrid .automated .shared 3 .direct := by
  unfold RowGrid
  decide +kernel

/-- Row automated/shared/2^40, coherent grid. -/
theorem rowGrid_automated_shared_3_coherent : RowGrid .automated .shared 3 .coherent := by
  unfold RowGrid
  decide +kernel

/-- Row automated/shared/2^40, exact boundaries of both modes. -/
theorem rowBoundary_automated_shared_3 : RowBoundary .automated .shared 3 := by
  unfold RowBoundary
  decide +kernel

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
