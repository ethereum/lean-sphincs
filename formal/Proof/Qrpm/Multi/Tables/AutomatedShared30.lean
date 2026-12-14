module

public import Proof.Qrpm.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec

/-- Row automated/shared/2^30, direct grid. -/
theorem rowGrid_automated_shared_2_direct : RowGrid .automated .shared 2 .direct := by
  unfold RowGrid
  decide +kernel

/-- Row automated/shared/2^30, coherent grid. -/
theorem rowGrid_automated_shared_2_coherent : RowGrid .automated .shared 2 .coherent := by
  unfold RowGrid
  decide +kernel

/-- Row automated/shared/2^30, exact boundaries of both modes. -/
theorem rowBoundary_automated_shared_2 : RowBoundary .automated .shared 2 := by
  unfold RowBoundary
  decide +kernel

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
