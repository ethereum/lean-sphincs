module

public import Proof.Qrpm.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec

/-- Row automated/perUser/2^10, direct grid. -/
theorem rowGrid_automated_perUser_0_direct : RowGrid .automated .perUser 0 .direct := by
  unfold RowGrid
  decide +kernel

/-- Row automated/perUser/2^10, coherent grid. -/
theorem rowGrid_automated_perUser_0_coherent : RowGrid .automated .perUser 0 .coherent := by
  unfold RowGrid
  decide +kernel

/-- Row automated/perUser/2^10, exact boundaries of both modes. -/
theorem rowBoundary_automated_perUser_0 : RowBoundary .automated .perUser 0 := by
  unfold RowBoundary
  decide +kernel

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
