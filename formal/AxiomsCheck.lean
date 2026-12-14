import leanSphincs

/-!
A check: this file adds no axiom. It fails to build if a headline theorem, or any declaration of any
module of the library (`Model.…`, `Scheme.…`, `Statements.…`, `Proof.…` and `leanSphincs`), depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`: for instance the `sorryAx` of
`sorry` or the `Lean.ofReduceBool` of `native_decide`.
-/

/-- info: 'leanSphincs.unforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityStandardUsers

/-- info: 'leanSphincs.unforgeabilityAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityAutomatedUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityStandardUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityAutomatedUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityStandardSignMode

/-- info: 'leanSphincs.multiUserUnforgeabilityAutomatedSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityAutomatedSignMode

/-- info: 'leanSphincs.fixedCostsStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsStandardUsers

/-- info: 'leanSphincs.fixedCostsAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsAutomatedUsers

/-- info: 'leanSphincs.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.correctness

/-- info: 'leanSphincs.signingCostStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostStandardUsers

/-- info: 'leanSphincs.signingCostAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostAutomatedUsers

/-- info: 'leanSphincs.randomPermutationModelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv

/-- info: 'leanSphincs.randomPermutationModelEquiv_prEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv_prEvent

/-- info: 'leanSphincs.seedRecoveryStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryStandardUsers

/-- info: 'leanSphincs.seedRecoveryAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryAutomatedUsers

/-- info: 'leanSphincs.qromUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromUnforgeabilityStandard

/-- info: 'leanSphincs.qromUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromUnforgeabilityAutomated

/-- info: 'leanSphincs.romWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_le

/-- info: 'leanSphincs.romWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_half

/-- info: 'leanSphincs.romChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_le

/-- info: 'leanSphincs.romChoiceWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_half

/-- info: 'leanSphincs.qrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityStandard

/-- info: 'leanSphincs.qrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.permutationWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_le

/-- info: 'leanSphincs.permutationWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_half

/-- info: 'leanSphincs.rpmChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_le

/-- info: 'leanSphincs.rpmChoiceWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_half

/-- info: 'leanSphincs.rpmMeasuredUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmMeasuredUnforgeabilityStandard

/-- info: 'leanSphincs.rpmMeasuredUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmMeasuredUnforgeabilityAutomated

/-- info: 'leanSphincs.romWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_standard_le

/-- info: 'leanSphincs.romChoiceWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_standard_le

/-- info: 'leanSphincs.romWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_automated_le

/-- info: 'leanSphincs.romChoiceWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_automated_le

/-- info: 'leanSphincs.permutationWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_standard_le

/-- info: 'leanSphincs.rpmChoiceWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_standard_le

/-- info: 'leanSphincs.permutationWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_automated_le

/-- info: 'leanSphincs.rpmChoiceWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_automated_le

/-- info: 'leanSphincs.parallelSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelSecure_one

/-- info: 'leanSphincs.parallelRomAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomAt_one

/-- info: 'leanSphincs.parallelRomChoiceAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoiceAt_one

/-- info: 'leanSphincs.qromParallelChoiceUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelChoiceUnforgeability

/-- info: 'leanSphincs.qromParallelUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelUnforgeability

/-- info: 'leanSphincs.qromParallelUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelUnforgeabilityStandard

/-- info: 'leanSphincs.qromParallelUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelUnforgeabilityAutomated

/-- info: 'leanSphincs.qromParallelChoiceUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelChoiceUnforgeabilityStandard

/-- info: 'leanSphincs.qromParallelChoiceUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelChoiceUnforgeabilityAutomated

/-- info: 'leanSphincs.parallelRomAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomAt_le

/-- info: 'leanSphincs.parallelRomChoiceAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoiceAt_le

/-- info: 'leanSphincs.parallelRomWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomWin_le

/-- info: 'leanSphincs.parallelRomChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoiceWin_le

/-- info: 'leanSphincs.parallelRom_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRom_standard_closed

/-- info: 'leanSphincs.parallelRom_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRom_automated_closed

/-- info: 'leanSphincs.parallelRomChoice_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoice_standard_closed

/-- info: 'leanSphincs.parallelRomChoice_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoice_automated_closed

/-- info: 'leanSphincs.parallelRom_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRom_grid

/-- info: 'leanSphincs.parallelRomChoice_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoice_grid

/-- info: 'leanSphincs.parallelRom_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRom_work_half

/-- info: 'leanSphincs.parallelRomChoice_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoice_work_half

/-- info: 'leanSphincs.parallelRom_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRom_depth40_half

/-- info: 'leanSphincs.parallelRomChoice_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoice_depth40_half

/-- info: 'leanSphincs.parallelWidth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelWidth_boundary

/-- info: 'leanSphincs.QuantumGame.Parallel.Choice.secure_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.Parallel.Choice.secure_choice

/-- info: 'leanSphincs.QuantumGame.Parallel.secure_widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.Parallel.secure_widen

/-- info: 'leanSphincs.parallelPermutationWin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_one

/-- info: 'leanSphincs.parallelRpmChoiceWin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_one

/-- info: 'leanSphincs.parallelQrpmSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmSecure_one

/-- info: 'leanSphincs.parallelQrpmChoiceSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmChoiceSecure_one

/-- info: 'leanSphincs.parallelQrpmUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmUnforgeability

/-- info: 'leanSphincs.parallelQrpmChoiceUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmChoiceUnforgeability

/-- info: 'leanSphincs.parallelQrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmUnforgeabilityStandard

/-- info: 'leanSphincs.parallelQrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.parallelQrpmChoiceUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmChoiceUnforgeabilityStandard

/-- info: 'leanSphincs.parallelQrpmChoiceUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmChoiceUnforgeabilityAutomated

/-- info: 'leanSphincs.parallelRpmWin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmWin_eq

/-- info: 'leanSphincs.parallelPermutationWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_le

/-- info: 'leanSphincs.parallelRpmChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_le

/-- info: 'leanSphincs.parallelPermutationWin_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_standard_closed

/-- info: 'leanSphincs.parallelPermutationWin_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_automated_closed

/-- info: 'leanSphincs.parallelRpmChoiceWin_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_standard_closed

/-- info: 'leanSphincs.parallelRpmChoiceWin_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_automated_closed

/-- info: 'leanSphincs.parallelPermutationWin_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_grid

/-- info: 'leanSphincs.parallelRpmChoiceWin_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_grid

/-- info: 'leanSphincs.parallelRpmWidth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmWidth_boundary

/-- info: 'leanSphincs.parallelPermutationWin_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_work_half

/-- info: 'leanSphincs.parallelRpmChoiceWin_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_work_half

/-- info: 'leanSphincs.parallelPermutationWin_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_depth40_half

/-- info: 'leanSphincs.parallelRpmChoiceWin_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_depth40_half

/-- info: 'leanSphincs.multiSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiSecure_one

/-- info: 'leanSphincs.multiSecure_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiSecure_one_one

/-- info: 'leanSphincs.multiRomAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomAt_one

/-- info: 'leanSphincs.multiRomChoiceAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomChoiceAt_one

/-- info: 'leanSphincs.qromMultiUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromMultiUnforgeability

/-- info: 'leanSphincs.qromMultiUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromMultiUnforgeabilityStandard

/-- info: 'leanSphincs.qromMultiUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromMultiUnforgeabilityAutomated

/-- info: 'leanSphincs.qromMultiChoiceUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromMultiChoiceUnforgeability

/-- info: 'leanSphincs.qromMultiChoiceUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromMultiChoiceUnforgeabilityStandard

/-- info: 'leanSphincs.qromMultiChoiceUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromMultiChoiceUnforgeabilityAutomated

/-- info: 'leanSphincs.multiRomAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomAt_le

/-- info: 'leanSphincs.multiRomAt_forecast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomAt_forecast

/-- info: 'leanSphincs.multiRomWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomWin_le

/-- info: 'leanSphincs.multiRom_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRom_closed

/-- info: 'leanSphincs.multiRom_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRom_grid

/-- info: 'leanSphincs.multiRom_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRom_work_half

/-- info: 'leanSphincs.multiRom_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRom_depth40_half

/-- info: 'leanSphincs.multiRomChoiceAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomChoiceAt_le

/-- info: 'leanSphincs.multiRomChoiceAt_forecast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomChoiceAt_forecast

/-- info: 'leanSphincs.multiRomChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomChoiceWin_le

/-- info: 'leanSphincs.multiRomChoice_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomChoice_closed

/-- info: 'leanSphincs.multiRomChoice_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomChoice_grid

/-- info: 'leanSphincs.multiRomChoice_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomChoice_work_half

/-- info: 'leanSphincs.multiRomChoice_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRomChoice_depth40_half

/-- info: 'leanSphincs.multiWidth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiWidth_boundary

/-- info: 'leanSphincs.QuantumGame.Multi.secure_widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.Multi.secure_widen

/-- info: 'leanSphincs.multiPermutationWin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiPermutationWin_one

/-- info: 'leanSphincs.multiRpmChoiceWin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmChoiceWin_one

/-- info: 'leanSphincs.multiQrpmSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiQrpmSecure_one

/-- info: 'leanSphincs.multiQrpmChoiceSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiQrpmChoiceSecure_one

/-- info: 'leanSphincs.multiPermutationWin_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiPermutationWin_one_one

/-- info: 'leanSphincs.multiRpmChoiceWin_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmChoiceWin_one_one

/-- info: 'leanSphincs.multiQrpmSecure_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiQrpmSecure_one_one

/-- info: 'leanSphincs.multiQrpmChoiceSecure_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiQrpmChoiceSecure_one_one

/-- info: 'leanSphincs.qrpmMultiUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiUnforgeability

/-- info: 'leanSphincs.qrpmMultiUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiUnforgeabilityStandard

/-- info: 'leanSphincs.qrpmMultiUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiUnforgeabilityAutomated

/-- info: 'leanSphincs.qrpmMultiChoiceUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiChoiceUnforgeability

/-- info: 'leanSphincs.qrpmMultiChoiceUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiChoiceUnforgeabilityStandard

/-- info: 'leanSphincs.qrpmMultiChoiceUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiChoiceUnforgeabilityAutomated

/-- info: 'leanSphincs.multiRpmWin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmWin_eq

/-- info: 'leanSphincs.multiRpmWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmWin_le

/-- info: 'leanSphincs.multiPermutationWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiPermutationWin_le

/-- info: 'leanSphincs.multiRpmChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmChoiceWin_le

/-- info: 'leanSphincs.multiPermutationWin_forecast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiPermutationWin_forecast

/-- info: 'leanSphincs.multiRpmChoiceWin_forecast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmChoiceWin_forecast

/-- info: 'leanSphincs.multiPermutationWin_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiPermutationWin_closed

/-- info: 'leanSphincs.multiPermutationWin_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiPermutationWin_grid

/-- info: 'leanSphincs.multiPermutationWin_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiPermutationWin_work_half

/-- info: 'leanSphincs.multiPermutationWin_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiPermutationWin_depth40_half

/-- info: 'leanSphincs.multiRpmChoiceWin_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmChoiceWin_closed

/-- info: 'leanSphincs.multiRpmChoiceWin_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmChoiceWin_grid

/-- info: 'leanSphincs.multiRpmChoiceWin_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmChoiceWin_work_half

/-- info: 'leanSphincs.multiRpmChoiceWin_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmChoiceWin_depth40_half

/-- info: 'leanSphincs.multiRpmWidth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiRpmWidth_boundary

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m == `leanSphincs || [`Model, `Scheme, `Statements, `Proof].contains m.getRoot do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
