module

public import Proof.Qrpm.Multi.Tables.StandardShared10
public import Proof.Qrpm.Multi.Tables.StandardShared20
public import Proof.Qrpm.Multi.Tables.StandardShared30
public import Proof.Qrpm.Multi.Tables.StandardShared40
public import Proof.Qrpm.Multi.Tables.StandardPerUser10
public import Proof.Qrpm.Multi.Tables.StandardPerUser20
public import Proof.Qrpm.Multi.Tables.StandardPerUser30
public import Proof.Qrpm.Multi.Tables.StandardPerUser40
public import Proof.Qrpm.Multi.Tables.AutomatedShared10
public import Proof.Qrpm.Multi.Tables.AutomatedShared20
public import Proof.Qrpm.Multi.Tables.AutomatedShared30
public import Proof.Qrpm.Multi.Tables.AutomatedShared40
public import Proof.Qrpm.Multi.Tables.AutomatedPerUser10
public import Proof.Qrpm.Multi.Tables.AutomatedPerUser20
public import Proof.Qrpm.Multi.Tables.AutomatedPerUser30
public import Proof.Qrpm.Multi.Tables.AutomatedPerUser40

@[expose] public section

/-!
# The sixteen row leaves

All 1,568 grid cells (`16` rows, `2` modes, `7` depths, `7` widths) and the 224 exact boundaries
(`16` rows, `2` modes, `7` depths), by case elimination over the leaves.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec

theorem rowGrid (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) : RowGrid p l k mode := by
  cases p <;> cases l <;> fin_cases k <;> cases mode
  exacts [rowGrid_standard_shared_0_direct, rowGrid_standard_shared_0_coherent,
    rowGrid_standard_shared_1_direct, rowGrid_standard_shared_1_coherent,
    rowGrid_standard_shared_2_direct, rowGrid_standard_shared_2_coherent,
    rowGrid_standard_shared_3_direct, rowGrid_standard_shared_3_coherent,
    rowGrid_standard_perUser_0_direct, rowGrid_standard_perUser_0_coherent,
    rowGrid_standard_perUser_1_direct, rowGrid_standard_perUser_1_coherent,
    rowGrid_standard_perUser_2_direct, rowGrid_standard_perUser_2_coherent,
    rowGrid_standard_perUser_3_direct, rowGrid_standard_perUser_3_coherent,
    rowGrid_automated_shared_0_direct, rowGrid_automated_shared_0_coherent,
    rowGrid_automated_shared_1_direct, rowGrid_automated_shared_1_coherent,
    rowGrid_automated_shared_2_direct, rowGrid_automated_shared_2_coherent,
    rowGrid_automated_shared_3_direct, rowGrid_automated_shared_3_coherent,
    rowGrid_automated_perUser_0_direct, rowGrid_automated_perUser_0_coherent,
    rowGrid_automated_perUser_1_direct, rowGrid_automated_perUser_1_coherent,
    rowGrid_automated_perUser_2_direct, rowGrid_automated_perUser_2_coherent,
    rowGrid_automated_perUser_3_direct, rowGrid_automated_perUser_3_coherent]

theorem rowBoundary (p : Profile) (l : Policy) (k : Fin 4) : RowBoundary p l k := by
  cases p <;> cases l <;> fin_cases k
  exacts [rowBoundary_standard_shared_0, rowBoundary_standard_shared_1,
    rowBoundary_standard_shared_2, rowBoundary_standard_shared_3,
    rowBoundary_standard_perUser_0, rowBoundary_standard_perUser_1,
    rowBoundary_standard_perUser_2, rowBoundary_standard_perUser_3,
    rowBoundary_automated_shared_0, rowBoundary_automated_shared_1,
    rowBoundary_automated_shared_2, rowBoundary_automated_shared_3,
    rowBoundary_automated_perUser_0, rowBoundary_automated_perUser_1,
    rowBoundary_automated_perUser_2, rowBoundary_automated_perUser_3]

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
