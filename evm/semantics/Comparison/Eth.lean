module

public import Witness
public import EthLib.Execution.Evm.Interpreter
public import EthLib.Execution.Evm.Machine.JumpDest

/-!
# The witness in EthLib

`Comparison.eth` observes the return data of a successful message call in the interpreter of
EthLib, at Cancun (`Fork.dencun` in EthLib), with the meter of one gas counter (`Nat`).

The call sends 0 wei and empty call data to a contract whose address is no precompile.

The frame is the one that `processMessage` starts for such a message:

- from Paris, `startState` leaves the state as it is;
- a value of 0 moves no ether and logs no transfer;
- the code address is no precompile, so the frame of the code runs with `runFrame`.

That frame is `startFrame message state substate (GasMeter.start gas 0)`, written out here.
The module `Evm.Call.MessageCall` holds `startFrame`; it imports the precompiles, so it is not
imported here.

The loop `runFrame` takes the runner of the messages that CALL and CREATE send.
The observation holds for every runner, so it does not depend on how those messages run.
-/

@[expose] public section

namespace Comparison

open EthLib.Base (Address Fork)
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)

namespace Eth

/-- Cancun, which EthLib names Dencun. -/
abbrev fork : Fork := .dencun

/-- The sender of the call. -/
def caller : Address := Vector.replicate 20 0xca

/-- The called account: `0x4242…42`, no precompile. -/
def target : Address := Vector.replicate 20 0x42

/-- A block at Cancun. -/
def blockEnv : BlockEnvironment fork where
  chainId := 1
  coinbase := Vector.replicate 20 0
  number := 1
  gasLimit := 30000000
  timestamp := 0
  difficulty := 0
  blockHashes := []
  baseFeePerGas := fun _ => 0
  prevRandao := fun _ => Vector.replicate 32 0
  excessBlobGas := fun _ => 0
  parentBeaconBlockRoot := fun _ => Vector.replicate 32 0
  slotNumber := fun _ => 0

/-- A transaction from `caller`, with no blobs. -/
def txEnv : TransactionEnvironment fork where
  origin := caller
  gasPrice := 0
  blobVersionedHashes := fun _ => []

/-- The message of the call: `gas` gas, 0 wei, empty call data, the code of `target`. -/
def message (code : List UInt8) (gas : Nat) : Message fork where
  blockEnv := blockEnv
  txEnv := txEnv
  caller := caller
  target := some target
  currentTarget := target
  gas := gas
  value := 0
  data := .empty
  codeAddress := some target
  code := ⟨code.toArray⟩
  depth := 0
  shouldTransferValue := true
  isStatic := false
  disablePrecompiles := false

/-- The state before the call: no account. -/
def state : TransactionState :=
  TransactionState.ofBlock ⟨⟨∅, ∅, ∅⟩, ∅, ∅, ∅, ∅⟩

/-- The frame that `processMessage` starts for `message code gas`: `startFrame`, written out. -/
def frame (code : List UInt8) (gas : Nat) : Evm fork Nat where
  pc := 0
  stack := .empty
  memory := .empty
  code := ⟨code.toArray⟩
  validJumpDestinations := validJumpDestinations ⟨code.toArray⟩
  gas := GasMeter.start gas 0
  running := true
  message := message code gas
  output := .empty
  returnData := .empty
  state := state
  substate := Substate.empty
  error := none

/-- The run of the frame of the call until it halts, with `runChild` for its messages. -/
def run (code : List UInt8) (gas : Nat) (runChild : MessageRunner fork Nat gas) :
    Except EvmError (Evm fork Nat) :=
  runFrame (step fork) (step_decreases fork) gas runChild (frame code gas) (Nat.le_refl gas)

/-! ## The loop, one step at a time -/

section Loop

variable {bound : Nat} {runChild : MessageRunner fork Nat bound}

/-- A step that gives the next frame lets the loop go on from it. -/
theorem runFrame_next {evm after : Evm fork Nat} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (running : evm.running = true) (next : step fork evm = .ok (.next after)) :
    runFrame (step fork) (step_decreases fork) bound runChild evm within =
      runFrame (step fork) (step_decreases fork) bound runChild after
        (Nat.le_trans (gasHeld_le_of_measure_lt
          (show measure after < measure evm from step_decreases fork running next)) within) := by
  conv => lhs; unfold runFrame; rw [runFrameWith]
  simp only [running, dite_true]
  split <;> rename_i h <;> rw [next] at h <;> cases h
  rfl

/-- The loop leaves a stopped frame as it is. -/
theorem runFrame_stopped {evm : Evm fork Nat} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (stopped : evm.running = false) :
    runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok evm := by
  unfold runFrame
  rw [runFrameWith]
  simp only [stopped, Bool.false_eq_true, dite_false]
  rfl

end Loop

/-- The frame after the step of `evm`, or `evm` when the step gives no next frame. -/
def next (evm : Evm fork Nat) : Evm fork Nat :=
  match step fork evm with
  | .ok (.next after) => after
  | _ => evm

/-- The frames of the witness: PUSH1 4; JUMP; JUMPDEST; PUSH0; PUSH0; RETURN. -/
def frames : Nat → Evm fork Nat
  | 0 => frame code gas
  | k + 1 => next (frames k)

end Eth

open Eth in
/-- The return data of a successful call of `code` with `gas` gas, 0 wei and empty call data,
in the interpreter of EthLib at Cancun, whatever runs the messages of the frame. -/
def eth : Observation := fun code gas output =>
  ∀ runChild : MessageRunner fork Nat gas, ∃ after : Evm fork Nat,
    run code gas runChild = .ok after ∧ after.error = none ∧ after.output.data.toList = output

namespace Eth

theorem step_0 : step fork (frames 0) = .ok (.next (frames 1)) := by rfl
theorem step_1 : step fork (frames 1) = .ok (.next (frames 2)) := by rfl
theorem step_2 : step fork (frames 2) = .ok (.next (frames 3)) := by rfl
theorem step_3 : step fork (frames 3) = .ok (.next (frames 4)) := by rfl
theorem step_4 : step fork (frames 4) = .ok (.next (frames 5)) := by rfl
theorem step_5 : step fork (frames 5) = .ok (.next (frames 6)) := by rfl

/-- The frames of the witness, at the program counter of each step, and the last one halted. -/
theorem trace :
    (List.range 7).map (fun k => ((frames k).pc, (frames k).running, (frames k).gas)) =
      [(0, true, 1000), (2, true, 997), (4, true, 989), (5, true, 988), (6, true, 986),
        (7, true, 984), (7, false, 984)] := by
  decide +kernel

/-- The run of the witness ends with the last frame, whatever runs the messages. -/
theorem run_witness (runChild : MessageRunner fork Nat gas) :
    run code gas runChild = .ok (frames 6) := by
  exact (runFrame_next (evm := frames 0) (by decide +kernel) step_0).trans <|
    (runFrame_next (by decide +kernel) step_1).trans <|
    (runFrame_next (by decide +kernel) step_2).trans <|
    (runFrame_next (by decide +kernel) step_3).trans <|
    (runFrame_next (by decide +kernel) step_4).trans <|
    (runFrame_next (by decide +kernel) step_5).trans <|
    runFrame_stopped (by decide +kernel)

/-- The witness halts with no error, empty return data and 984 gas left. -/
theorem final :
    (frames 6).error = none ∧ (frames 6).output.data.toList = [] ∧ (frames 6).gas = 984 := by
  decide +kernel

/-- The run of the witness returns nothing, with no error and 984 gas left. -/
theorem eth_result (runChild : MessageRunner fork Nat gas) :
    ∃ after : Evm fork Nat, run code gas runChild = .ok after ∧ after.error = none ∧
      after.output.data.toList = [] ∧ after.gas = 984 :=
  ⟨frames 6, run_witness runChild, final⟩

end Eth

/-- EthLib accepts the witness. -/
theorem eth_accepts : accepts eth := fun runChild =>
  let ⟨after, hrun, herror, houtput, _⟩ := Eth.eth_result runChild
  ⟨after, hrun, herror, houtput⟩

end Comparison
