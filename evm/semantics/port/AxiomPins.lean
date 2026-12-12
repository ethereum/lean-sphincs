import EvmSemantics
import EvmSemantics.EVM.StepDeterminism

/-! Axiom footprint of upstream's pinned theorems (its `Checks.lean`) as built by
this Lean 4.36 port: only Lean's three standard axioms, never `sorryAx`.
Checked by `./verify.sh`. -/

/-- info: 'EvmSemantics.EVM.step_iff_stepF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.EVM.step_iff_stepF

/-- info: 'EvmSemantics.EVM.stepF_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.EVM.stepF_sound

/-- info: 'EvmSemantics.EVM.stepFE_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.EVM.stepFE_sound

/-- info: 'EvmSemantics.EVM.step_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.EVM.step_complete

/-- info: 'EvmSemantics.EVM.step_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.EVM.step_deterministic

/-- info: 'EvmSemantics.UInt256.expFast_eq_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.UInt256.expFast_eq_exp

/-- info: 'EvmSemantics.MachineState.writeBytes_getElem?_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.MachineState.writeBytes_getElem?_getD

/-- info: 'EvmSemantics.EVM.Gas.baseCost_le_totalCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.EVM.Gas.baseCost_le_totalCost

/-- info: 'EvmSemantics.EVM.Gas.sstoreFloor_le_totalCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.EVM.Gas.sstoreFloor_le_totalCost

/-- info: 'EvmSemantics.EVM.Step.not_from_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.EVM.Step.not_from_done

/-- info: 'EvmSemantics.EVM.Eval.iff_steps_halted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.EVM.Eval.iff_steps_halted

/-- info: 'EvmSemantics.EVM.Precompile.isPrecompile_of_isPrecompileWithConfig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvmSemantics.EVM.Precompile.isPrecompile_of_isPrecompileWithConfig
