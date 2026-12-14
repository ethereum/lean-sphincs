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

/-! ## Quantum security headlines -/

/-- info: 'leanSphincs.qromUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromUnforgeabilityStandard

/-- info: 'leanSphincs.qromUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromUnforgeabilityAutomated

/-- info: 'leanSphincs.qrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityStandard

/-- info: 'leanSphincs.qrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.rpmMeasuredUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmMeasuredUnforgeabilityStandard

/-- info: 'leanSphincs.rpmMeasuredUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmMeasuredUnforgeabilityAutomated

/-- info: 'leanSphincs.parallelSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelSecure_one

/-! ## Quantum proof regressions -/

/-- info: 'leanSphincs.QuantumEstimates.qromUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromUnforgeabilityStandard

/-- info: 'leanSphincs.QuantumEstimates.qromUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumEstimates.romWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.romWin_le

/-- info: 'leanSphincs.QuantumEstimates.romWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.romWin_half

/-- info: 'leanSphincs.QuantumEstimates.romChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.romChoiceWin_le

/-- info: 'leanSphincs.QuantumEstimates.romChoiceWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.romChoiceWin_half

/-- info: 'leanSphincs.QuantumEstimates.qrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qrpmUnforgeabilityStandard

/-- info: 'leanSphincs.QuantumEstimates.qrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumEstimates.permutationWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.permutationWin_le

/-- info: 'leanSphincs.QuantumEstimates.permutationWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.permutationWin_half

/-- info: 'leanSphincs.QuantumEstimates.rpmChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.rpmChoiceWin_le

/-- info: 'leanSphincs.QuantumEstimates.rpmChoiceWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.rpmChoiceWin_half

/-- info: 'leanSphincs.QuantumEstimates.romWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.romWin_standard_le

/-- info: 'leanSphincs.QuantumEstimates.romChoiceWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.romChoiceWin_standard_le

/-- info: 'leanSphincs.QuantumEstimates.romWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.romWin_automated_le

/-- info: 'leanSphincs.QuantumEstimates.romChoiceWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.romChoiceWin_automated_le

/-- info: 'leanSphincs.QuantumEstimates.permutationWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.permutationWin_standard_le

/-- info: 'leanSphincs.QuantumEstimates.rpmChoiceWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.rpmChoiceWin_standard_le

/-- info: 'leanSphincs.QuantumEstimates.permutationWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.permutationWin_automated_le

/-- info: 'leanSphincs.QuantumEstimates.rpmChoiceWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.rpmChoiceWin_automated_le

/-- info: 'leanSphincs.QuantumEstimates.parallelRomAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomAt_one

/-- info: 'leanSphincs.QuantumEstimates.parallelRomChoiceAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomChoiceAt_one

/-- info: 'leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeability

/-- info: 'leanSphincs.QuantumEstimates.qromParallelUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromParallelUnforgeability

/-- info: 'leanSphincs.QuantumEstimates.qromParallelUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromParallelUnforgeabilityStandard

/-- info: 'leanSphincs.QuantumEstimates.qromParallelUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromParallelUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeabilityStandard

/-- info: 'leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumEstimates.parallelRomAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomAt_le

/-- info: 'leanSphincs.QuantumEstimates.parallelRomChoiceAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomChoiceAt_le

/-- info: 'leanSphincs.QuantumEstimates.parallelRomWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomWin_le

/-- info: 'leanSphincs.QuantumEstimates.parallelRomChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomChoiceWin_le

/-- info: 'leanSphincs.QuantumEstimates.parallelRom_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRom_standard_closed

/-- info: 'leanSphincs.QuantumEstimates.parallelRom_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRom_automated_closed

/-- info: 'leanSphincs.QuantumEstimates.parallelRomChoice_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomChoice_standard_closed

/-- info: 'leanSphincs.QuantumEstimates.parallelRomChoice_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomChoice_automated_closed

/-- info: 'leanSphincs.QuantumEstimates.parallelRom_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRom_grid

/-- info: 'leanSphincs.QuantumEstimates.parallelRomChoice_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomChoice_grid

/-- info: 'leanSphincs.QuantumEstimates.parallelRom_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRom_work_half

/-- info: 'leanSphincs.QuantumEstimates.parallelRomChoice_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomChoice_work_half

/-- info: 'leanSphincs.QuantumEstimates.parallelRom_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRom_depth40_half

/-- info: 'leanSphincs.QuantumEstimates.parallelRomChoice_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRomChoice_depth40_half

/-- info: 'leanSphincs.QuantumEstimates.parallelWidth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelWidth_boundary

/-- info: 'leanSphincs.QuantumEstimates.parallelPermutationWin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelPermutationWin_one

/-- info: 'leanSphincs.QuantumEstimates.parallelRpmChoiceWin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRpmChoiceWin_one

/-- info: 'leanSphincs.QuantumEstimates.parallelQrpmSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelQrpmSecure_one

/-- info: 'leanSphincs.QuantumEstimates.parallelQrpmChoiceSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelQrpmChoiceSecure_one

/-- info: 'leanSphincs.QuantumEstimates.parallelQrpmUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelQrpmUnforgeability

/-- info: 'leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeability

/-- info: 'leanSphincs.QuantumEstimates.parallelQrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelQrpmUnforgeabilityStandard

/-- info: 'leanSphincs.QuantumEstimates.parallelQrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelQrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeabilityStandard

/-- info: 'leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumEstimates.parallelRpmWin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRpmWin_eq

/-- info: 'leanSphincs.QuantumEstimates.parallelPermutationWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelPermutationWin_le

/-- info: 'leanSphincs.QuantumEstimates.parallelRpmChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRpmChoiceWin_le

/-- info: 'leanSphincs.QuantumEstimates.parallelPermutationWin_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelPermutationWin_standard_closed

/-- info: 'leanSphincs.QuantumEstimates.parallelPermutationWin_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelPermutationWin_automated_closed

/-- info: 'leanSphincs.QuantumEstimates.parallelRpmChoiceWin_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRpmChoiceWin_standard_closed

/-- info: 'leanSphincs.QuantumEstimates.parallelRpmChoiceWin_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRpmChoiceWin_automated_closed

/-- info: 'leanSphincs.QuantumEstimates.parallelPermutationWin_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelPermutationWin_grid

/-- info: 'leanSphincs.QuantumEstimates.parallelRpmChoiceWin_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRpmChoiceWin_grid

/-- info: 'leanSphincs.QuantumEstimates.parallelRpmWidth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRpmWidth_boundary

/-- info: 'leanSphincs.QuantumEstimates.parallelPermutationWin_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelPermutationWin_work_half

/-- info: 'leanSphincs.QuantumEstimates.parallelRpmChoiceWin_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRpmChoiceWin_work_half

/-- info: 'leanSphincs.QuantumEstimates.parallelPermutationWin_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelPermutationWin_depth40_half

/-- info: 'leanSphincs.QuantumEstimates.parallelRpmChoiceWin_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.parallelRpmChoiceWin_depth40_half

/-- info: 'leanSphincs.QuantumGame.Parallel.Choice.secure_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.Parallel.Choice.secure_choice

/-- info: 'leanSphincs.QuantumGame.Parallel.secure_widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.Parallel.secure_widen

/-! ## Multi-user QROM headlines, estimates and width transport -/

/-- info: 'leanSphincs.qromMultiSharedStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromMultiSharedStandard

/-- info: 'leanSphincs.qromMultiPerUserStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromMultiPerUserStandard

/-- info: 'leanSphincs.qromMultiSharedAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromMultiSharedAutomated

/-- info: 'leanSphincs.qromMultiPerUserAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromMultiPerUserAutomated

/-- info: 'leanSphincs.multiSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiSecure_one

/-- info: 'leanSphincs.multiSecure_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiSecure_one_one

/-- info: 'leanSphincs.QuantumEstimates.multiRomAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomAt_one

/-- info: 'leanSphincs.QuantumEstimates.multiRomChoiceAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomChoiceAt_one

/-- info: 'leanSphincs.QuantumEstimates.qromMultiUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromMultiUnforgeability

/-- info: 'leanSphincs.QuantumEstimates.qromMultiUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromMultiUnforgeabilityStandard

/-- info: 'leanSphincs.QuantumEstimates.qromMultiUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromMultiUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeability

/-- info: 'leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeabilityStandard

/-- info: 'leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumEstimates.multiRomAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomAt_le

/-- info: 'leanSphincs.QuantumEstimates.multiRomAt_forecast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomAt_forecast

/-- info: 'leanSphincs.QuantumEstimates.multiRomWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomWin_le

/-- info: 'leanSphincs.QuantumEstimates.multiRom_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRom_closed

/-- info: 'leanSphincs.QuantumEstimates.multiRom_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRom_grid

/-- info: 'leanSphincs.QuantumEstimates.multiRom_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRom_work_half

/-- info: 'leanSphincs.QuantumEstimates.multiRom_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRom_depth40_half

/-- info: 'leanSphincs.QuantumEstimates.multiRomChoiceAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomChoiceAt_le

/-- info: 'leanSphincs.QuantumEstimates.multiRomChoiceAt_forecast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomChoiceAt_forecast

/-- info: 'leanSphincs.QuantumEstimates.multiRomChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomChoiceWin_le

/-- info: 'leanSphincs.QuantumEstimates.multiRomChoice_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomChoice_closed

/-- info: 'leanSphincs.QuantumEstimates.multiRomChoice_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomChoice_grid

/-- info: 'leanSphincs.QuantumEstimates.multiRomChoice_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomChoice_work_half

/-- info: 'leanSphincs.QuantumEstimates.multiRomChoice_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRomChoice_depth40_half

/-- info: 'leanSphincs.QuantumEstimates.multiWidth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiWidth_boundary

/-- info: 'leanSphincs.QuantumGame.Multi.secure_widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.Multi.secure_widen

/-! Multi-user parallel QRPM: public bounds and proof regressions. -/

/-- info: 'leanSphincs.qrpmMultiDirectSharedStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiDirectSharedStandard

/-- info: 'leanSphincs.qrpmMultiCoherentSharedStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiCoherentSharedStandard

/-- info: 'leanSphincs.qrpmMultiDirectPerUserStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiDirectPerUserStandard

/-- info: 'leanSphincs.qrpmMultiCoherentPerUserStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiCoherentPerUserStandard

/-- info: 'leanSphincs.qrpmMultiDirectSharedAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiDirectSharedAutomated

/-- info: 'leanSphincs.qrpmMultiCoherentSharedAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiCoherentSharedAutomated

/-- info: 'leanSphincs.qrpmMultiDirectPerUserAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiDirectPerUserAutomated

/-- info: 'leanSphincs.qrpmMultiCoherentPerUserAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmMultiCoherentPerUserAutomated

/-- info: 'leanSphincs.QuantumEstimates.multiPermutationWin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiPermutationWin_one

/-- info: 'leanSphincs.QuantumEstimates.multiRpmChoiceWin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmChoiceWin_one

/-- info: 'leanSphincs.QuantumEstimates.multiQrpmSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiQrpmSecure_one

/-- info: 'leanSphincs.QuantumEstimates.multiQrpmChoiceSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiQrpmChoiceSecure_one

/-- info: 'leanSphincs.QuantumEstimates.multiPermutationWin_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiPermutationWin_one_one

/-- info: 'leanSphincs.QuantumEstimates.multiRpmChoiceWin_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmChoiceWin_one_one

/-- info: 'leanSphincs.QuantumEstimates.multiQrpmSecure_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiQrpmSecure_one_one

/-- info: 'leanSphincs.QuantumEstimates.multiQrpmChoiceSecure_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiQrpmChoiceSecure_one_one

/-- info: 'leanSphincs.QuantumEstimates.qrpmMultiUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qrpmMultiUnforgeability

/-- info: 'leanSphincs.QuantumEstimates.qrpmMultiUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qrpmMultiUnforgeabilityStandard

/-- info: 'leanSphincs.QuantumEstimates.qrpmMultiUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qrpmMultiUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeability

/-- info: 'leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeabilityStandard

/-- info: 'leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumEstimates.multiRpmWin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmWin_eq

/-- info: 'leanSphincs.QuantumEstimates.multiRpmWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmWin_le

/-- info: 'leanSphincs.QuantumEstimates.multiPermutationWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiPermutationWin_le

/-- info: 'leanSphincs.QuantumEstimates.multiRpmChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmChoiceWin_le

/-- info: 'leanSphincs.QuantumEstimates.multiPermutationWin_forecast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiPermutationWin_forecast

/-- info: 'leanSphincs.QuantumEstimates.multiRpmChoiceWin_forecast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmChoiceWin_forecast

/-- info: 'leanSphincs.QuantumEstimates.multiPermutationWin_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiPermutationWin_closed

/-- info: 'leanSphincs.QuantumEstimates.multiPermutationWin_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiPermutationWin_grid

/-- info: 'leanSphincs.QuantumEstimates.multiPermutationWin_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiPermutationWin_work_half

/-- info: 'leanSphincs.QuantumEstimates.multiPermutationWin_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiPermutationWin_depth40_half

/-- info: 'leanSphincs.QuantumEstimates.multiRpmChoiceWin_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmChoiceWin_closed

/-- info: 'leanSphincs.QuantumEstimates.multiRpmChoiceWin_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmChoiceWin_grid

/-- info: 'leanSphincs.QuantumEstimates.multiRpmChoiceWin_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmChoiceWin_work_half

/-- info: 'leanSphincs.QuantumEstimates.multiRpmChoiceWin_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmChoiceWin_depth40_half

/-- info: 'leanSphincs.QuantumEstimates.multiRpmWidth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiRpmWidth_boundary

/-- info: 'leanSphincs.QuantumEstimates.multiQrpmDirectBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiQrpmDirectBounds

/-- info: 'leanSphincs.QuantumEstimates.multiQrpmCoherentBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumEstimates.multiQrpmCoherentBounds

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

/-!
## Statement closure

The two quantum statement modules export only the theorems listed below. The games,
oracle actions, ideal hash scheme and security predicates belong to `Model.Quantum`; concrete
address encodings and width-one transports belong to `Proof.Quantum`.

Starting at the headline types, follow types and definition data, never theorem proofs. Every library reference must
belong to `Model` or `Scheme`, even when it names another theorem. Neither module family may
import other library code. The statement modules may import proof modules privately for proofs,
but may export only model and scheme modules from the library.
-/

namespace ClosureAudit

open Lean

/-- Roots of the modules of the library. Every other module is external. -/
def libraryRoots : List Name :=
  [`Model, `Scheme, `Statements, `Proof, `Tests, `leanSphincs, `StatementsCheck, `AxiomsCheck]

/-- Statement modules with the theorems each must contain, and the boundary of their closure. -/
structure Config where
  statements : Array (Name × Array Name)
  /-- The module prefixes that may own a definition reachable from a statement. -/
  owners : Array Name := #[`Model, `Scheme]
  /-- For each definition module prefix, the prefixes of the library modules it may import,
  directly or not. -/
  imports : Array (Name × Array Name) := #[
    (`Model, #[`Model, `Scheme]),
    (`Scheme, #[`Model, `Scheme])]
  /-- The charge predicates, on which no statement may depend. -/
  forbidden : Array Name :=
    #[``leanSphincs.QuantumGame.Bounded, ``leanSphincs.QuantumGame.Parallel.Bounded,
      ``leanSphincs.QuantumGame.Multi.Bounded, ``IPFunctor.IFreeM.IsChargeBound]

def isLibrary (m : Name) : Bool := libraryRoots.contains m.getRoot

def Config.isOwner (cfg : Config) (m : Name) : Bool := cfg.owners.any (·.isPrefixOf m)

/-- The imported module defining `n`. -/
def ownerOf? (env : Environment) (n : Name) : Option Name := do
  env.header.moduleNames[(← env.getModuleIdxFor? n)]?

def arrow (names : List String) : String := " → ".intercalate names

/-- For each imported module, a chain of imports from it to a module satisfying `bad`. -/
def importChains (env : Environment) (bad : Name → Bool) : CoreM (Array (Option (List Name))) := do
  let names := env.header.moduleNames
  let mut chains : Array (Option (List Name)) := #[]
  for i in [0:names.size] do
    let mut chain := none
    for imp in env.header.moduleData[i]!.imports do
      let some j := env.getModuleIdx? imp.module | throwError "{imp.module} is not loaded"
      unless j.toNat < i do throwError "{names[i]!} precedes its import {imp.module}"
      if chain.isNone then
        if bad imp.module then chain := some [names[i]!, imp.module]
        else if let some c := chains[j.toNat]! then chain := some (names[i]! :: c)
    chains := chains.push chain
  return chains

/-- Collects the constants, and the structures of projections, occurring in an expression. -/
partial def collect (e : Expr) : StateM (Std.HashSet Expr × NameSet) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, ns) => (seen.insert e, ns)
  match e with
  | .const n _ => modify fun (seen, ns) => (seen, ns.insert n)
  | .proj s _ b => modify (fun (seen, ns) => (seen, ns.insert s)); collect b
  | .app f a => collect f; collect a
  | .lam _ t b _ | .forallE _ t b _ => collect t; collect b
  | .letE _ t v b _ => collect t; collect v; collect b
  | .mdata _ b => collect b
  | _ => pure ()

/-- What a constant depends on: its type and the data of a definition, never a proof. -/
def references (c : ConstantInfo) : Array Name :=
  let (exprs, names) : Array Expr × List Name := match c with
    | .defnInfo v => (#[v.type, v.value], v.all)
    | .opaqueInfo v => (#[v.type, v.value], v.all)
    | .inductInfo v => (#[v.type], v.all ++ v.ctors)
    | .ctorInfo v => (#[v.type], [v.induct])
    | .recInfo v => (#[v.type] ++ v.rules.toArray.map (·.rhs), v.all)
    | c => (#[c.type], [])
  (exprs.forM collect |>.run ({}, names.foldl NameSet.insert {})).2.2.toArray

/-- References in types and definition data have no exemption for statement modules. -/
def refViolation (cfg : Config) (env : Environment) (external : Array (Option (List Name)))
    (n : Name) : Option String := Id.run do
  if cfg.forbidden.contains n then return some "charge predicate"
  let some c := env.find? n | return some "unknown constant"
  let some i := env.getModuleIdxFor? n | return some "not owned by an imported module"
  let o := env.header.moduleNames[i]!
  if !isLibrary o then
    return external[i.toNat]!.map fun chain =>
      s!"external module importing the library: {arrow (chain.map toString)}"
  if o.getRoot == `Proof then return some "owned by a Proof module"
  unless cfg.isOwner o do return some s!"declaration outside {cfg.owners.toList}"
  if let .axiomInfo _ := c then return some "declaration without a body"
  return none

/-- The chain of `parent` links ending at `n`. -/
partial def ancestry (parent : NameMap Name) (n : Name) (acc : List Name := []) : List Name :=
  match parent.find? n with
  | some p => ancestry parent p (n :: acc)
  | none => n :: acc

/-- The chain of constants from an audited theorem to `n`, with their modules. -/
def pathTo (env : Environment) (parent : NameMap Name) (n : Name) : String :=
  arrow <| (ancestry parent n).map fun n => s!"{n} [{(ownerOf? env n).getD `none}]"

/-- Fails unless the statements are closed; returns the numbers of audited theorems and of
reachable constants. -/
def audit (cfg : Config) : CoreM (Nat × Nat) := do
  let env ← getEnv
  unless !env.header.isModule && env.header.modules.all (·.importAll) do
    throwError "the closure audit needs every imported declaration: run it outside the module system"
  let names := env.header.moduleNames
  let mut errors : Array String := #[]
  let external ← importChains env isLibrary
  for (scope, allowed) in cfg.imports do
    let outside ← importChains env fun m => isLibrary m && !allowed.any (·.isPrefixOf m)
    for i in [0:names.size] do
      if scope.isPrefixOf names[i]! then
        if let some c := outside[i]! then
          errors := errors.push s!"{arrow (c.map toString)}: imported outside {allowed.toList}"
  let mut roots : Array Name := #[]
  for (m, inventory) in cfg.statements do
    let some i := env.getModuleIdx? m
      | errors := errors.push s!"{m}: statement module not imported"; continue
    for imp in env.header.moduleData[i]!.imports do
      if imp.isExported && isLibrary imp.module && !cfg.isOwner imp.module then
        errors := errors.push s!"{m}: public import of {imp.module} outside {cfg.owners.toList}"
    let mut listed : NameSet := {}
    for n in inventory do
      if listed.contains n then errors := errors.push s!"{n}: listed twice for {m}"
      listed := listed.insert n
      match env.find? n, ownerOf? env n with
      | some (.thmInfo _), some o =>
        unless o == m do errors := errors.push s!"{n} [{o}]: required in {m}"
      | some _, _ => errors := errors.push s!"{n}: required theorem of {m} is not a theorem"
      | none, _ => errors := errors.push s!"{n}: required theorem missing from {m}"
    let start := roots.size
    for n in env.header.moduleData[i]!.constNames do
      unless Lean.isPrivateName n || listed.contains n do
        errors := errors.push s!"{m}: unlisted public declaration {n}"
      if let some (.thmInfo _) := env.find? n then roots := roots.push n
    if roots.size == start then errors := errors.push s!"{m}: no theorems"
  -- The inventory checks root kinds and owners. A root used by another type is a reference too.
  let mut parent : NameMap Name := {}
  let mut seen : NameSet := {}
  let mut queue : Array Name := #[]
  for n in roots do
    seen := seen.insert n
    queue := queue.push n
  let mut head := 0
  while h : head < queue.size do
    let n := queue[head]
    head := head + 1
    let some c := env.find? n | continue
    unless (env.getModuleIdxFor? n).any (isLibrary names[·]!) do continue
    for r in references c do
      if let some why := refViolation cfg env external r then
        let owner := (ownerOf? env r).getD `none
        errors := errors.push s!"{pathTo env parent n} → {r} [{owner}]: {why}"
        continue
      if seen.contains r then continue
      seen := seen.insert r
      parent := parent.insert r n
      queue := queue.push r
  unless errors.isEmpty do
    throwError "statement closure: {errors.size} violations\n{"\n".intercalate errors.toList}"
  return (roots.size, queue.size)

/-- The complete public surface of the quantum statement modules. -/
def statements : Config where
  statements := #[
    (`Statements.QuantumSecurity, #[`qromUnforgeabilityStandard, `qromUnforgeabilityAutomated,
      `qrpmUnforgeabilityStandard, `qrpmUnforgeabilityAutomated,
      `rpmMeasuredUnforgeabilityStandard, `rpmMeasuredUnforgeabilityAutomated,
      `parallelSecure_one]),
    (`Statements.QuantumMultiUserSecurity, #[`qromMultiSharedStandard, `qromMultiPerUserStandard,
      `qromMultiSharedAutomated, `qromMultiPerUserAutomated, `multiSecure_one, `multiSecure_one_one]),
    (`Statements.QuantumMultiUserRpmSecurity, #[
      `qrpmMultiDirectSharedStandard, `qrpmMultiCoherentSharedStandard,
      `qrpmMultiDirectPerUserStandard, `qrpmMultiCoherentPerUserStandard,
      `qrpmMultiDirectSharedAutomated, `qrpmMultiCoherentSharedAutomated,
      `qrpmMultiDirectPerUserAutomated, `qrpmMultiCoherentPerUserAutomated])
  ].map fun (m, ns) => (m, ns.map (`leanSphincs ++ ·))
end ClosureAudit

run_cmd discard <| Lean.Elab.Command.liftCoreM (ClosureAudit.audit ClosureAudit.statements)
