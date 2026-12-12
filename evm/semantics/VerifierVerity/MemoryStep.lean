import VerifierVerity.MemoryGas

/-!
# One memory instruction of EvmYul

KECCAK256, CALLDATALOAD, CALLDATACOPY, MSTORE and RETURN take the last branch of
`EvmYul.EVM.step`, which is `EvmYul.step` on `stepPre`. Each pops its operands and updates the
memory, the active words, the returned bytes or the stack as stated below.
-/

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256 MachineState)
open EvmYul.EVM.Proof (StepOk stepPre)

variable {fuel fee : Nat} {f : Frame} {a b n : UInt256} {rest : List UInt256}

theorem run_keccak (h : f.stack = a :: b :: rest) :
    StepOk (fuel+1) fee (.KECCAK256, none) f
      ({ stepPre fee f with
          activeWords := .ofNat (MachineState.M f.activeWords.toNat a.toNat b.toNat) }.replaceStackAndIncrPC
        (digest (f.memory.readWithPadding a.toNat b.toNat) :: rest)) := by
  show EvmYul.step (τ := .EVM) .KECCAK256 none (stepPre fee f) = _
  show EvmYul.EVM.binaryMachineStateOp' MachineState.keccak256 (stepPre fee f) = _
  unfold EvmYul.EVM.binaryMachineStateOp'
  rw [show (stepPre fee f).stack = f.stack from rfl, h]
  rfl

theorem run_calldataload (h : f.stack = a :: rest) :
    StepOk (fuel+1) fee (.CALLDATALOAD, none) f
      ((stepPre fee f).replaceStackAndIncrPC
        (EvmYul.uInt256OfByteArray (f.executionEnv.calldata.readBytes a.toNat 32) :: rest)) := by
  show EvmYul.step (τ := .EVM) .CALLDATALOAD none (stepPre fee f) = _
  show EvmYul.EVM.unaryStateOp (fun s v => (s, EvmYul.State.calldataload s v)) (stepPre fee f) = _
  unfold EvmYul.EVM.unaryStateOp
  rw [show (stepPre fee f).stack = f.stack from rfl, h]
  rfl

theorem run_calldatacopy (h : f.stack = a :: b :: n :: rest) :
    StepOk (fuel+1) fee (.CALLDATACOPY, none) f
      ({ stepPre fee f with
          memory := f.executionEnv.calldata.write b.toNat f.memory a.toNat n.toNat
          activeWords := .ofNat (MachineState.M f.activeWords.toNat a.toNat n.toNat) }.replaceStackAndIncrPC
        rest) := by
  show EvmYul.step (τ := .EVM) .CALLDATACOPY none (stepPre fee f) = _
  show EvmYul.EVM.ternaryCopyOp EvmYul.SharedState.calldatacopy (stepPre fee f) = _
  unfold EvmYul.EVM.ternaryCopyOp
  rw [show (stepPre fee f).stack = f.stack from rfl, h]
  rfl

theorem run_mstore (h : f.stack = a :: b :: rest) :
    StepOk (fuel+1) fee (.MSTORE, none) f
      ({ stepPre fee f with
          memory := b.toByteArray.write 0 f.memory a.toNat 32
          activeWords := .ofNat (MachineState.M f.activeWords.toNat a.toNat 32) }.replaceStackAndIncrPC
        rest) := by
  show EvmYul.step (τ := .EVM) .MSTORE none (stepPre fee f) = _
  show EvmYul.EVM.binaryMachineStateOp MachineState.mstore (stepPre fee f) = _
  unfold EvmYul.EVM.binaryMachineStateOp
  rw [show (stepPre fee f).stack = f.stack from rfl, h]
  rfl

theorem run_return (h : f.stack = a :: b :: rest) :
    StepOk (fuel+1) fee (.RETURN, none) f
      ({ stepPre fee f with
          H_return := f.memory.readWithPadding a.toNat b.toNat
          activeWords := .ofNat (MachineState.M f.activeWords.toNat a.toNat b.toNat) }.replaceStackAndIncrPC
        rest) := by
  show EvmYul.step (τ := .EVM) .RETURN none (stepPre fee f) = _
  show EvmYul.EVM.binaryMachineStateOp MachineState.evmReturn (stepPre fee f) = _
  unfold EvmYul.EVM.binaryMachineStateOp
  rw [show (stepPre fee f).stack = f.stack from rfl, h]
  rfl

end Comparison.Ve
