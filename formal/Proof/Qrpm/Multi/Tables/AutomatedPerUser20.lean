module

public import Proof.Qrpm.Multi.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec

/-- Row automated/perUser/2^20, direct grid. -/
theorem rowGrid_automated_perUser_1_direct : RowGrid .automated .perUser 1 .direct := by
  unfold RowGrid
  decide +kernel

/-- Row automated/perUser/2^20, coherent grid. -/
theorem rowGrid_automated_perUser_1_coherent : RowGrid .automated .perUser 1 .coherent := by
  unfold RowGrid
  decide +kernel

/-- Row automated/perUser/2^20, exact boundaries of both modes. -/
theorem rowBoundary_automated_perUser_1 : RowBoundary .automated .perUser 1 := by
  unfold RowBoundary
  decide +kernel

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
