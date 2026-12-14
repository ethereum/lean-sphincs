module

public import Proof.Qrpm.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec

/-- Row automated/shared/2^10, direct grid. -/
theorem rowGrid_automated_shared_0_direct : RowGrid .automated .shared 0 .direct := by
  unfold RowGrid
  decide +kernel

/-- Row automated/shared/2^10, coherent grid. -/
theorem rowGrid_automated_shared_0_coherent : RowGrid .automated .shared 0 .coherent := by
  unfold RowGrid
  decide +kernel

/-- Row automated/shared/2^10, exact boundaries of both modes. -/
theorem rowBoundary_automated_shared_0 : RowBoundary .automated .shared 0 := by
  unfold RowBoundary
  decide +kernel

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
