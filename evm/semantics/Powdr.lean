module

public import EvmSemantics.EVM.BigStep
public import Witness

/-!
The witness program run by powdr-labs' `evm-semantics` (`EvmSemantics.EVM`).

`powdr code gas out` is a top-level message call (depth 0, empty call stack)
into a Cancun frame whose current account `0x1000` holds `code` and is not a
precompile, with empty calldata, zero call value and `gas` gas available. It
holds when the upstream big-step relation `EVM.Eval` relates that state to a
`RETURN` with output `out`.

The proof chains the upstream small-step rules (`StepRunning.pushN`, `jump`,
`jumpdest`, `push0`, `return_`) of the actual execution and closes it with
`Eval.iff_steps_halted`. Every side condition (decoding, jumpdest analysis,
gas) is discharged by kernel evaluation.
-/

@[expose] public section
namespace Comparison

open EvmSemantics EvmSemantics.EVM

/-- The current account; not a precompile at Cancun. -/
def powdrAddress : AccountAddress := AccountAddress.ofNat 0x1000

/-- The transaction sender and immediate caller. -/
def powdrCaller : AccountAddress := AccountAddress.ofNat 0x2000

/-- An all-zero block header. -/
def powdrHeader : BlockHeader :=
  { coinbase := AccountAddress.ofNat 0, timestamp := ⟨0⟩, number := ⟨0⟩,
    prevRandao := ⟨0⟩, gasLimit := ⟨0⟩, baseFeePerGas := ⟨0⟩, chainId := ⟨0⟩,
    blockHash := fun _ => ⟨0⟩, blobBaseFee := ⟨0⟩ }

/-- Cancun message-call environment: empty calldata, zero value, depth 0. -/
def powdrEnv (code : List UInt8) : ExecutionEnv :=
  { address := powdrAddress, origin := powdrCaller, caller := powdrCaller,
    weiValue := ⟨0⟩, calldata := .empty, code := ⟨code.toArray⟩,
    codeAddr := powdrAddress, gasPrice := ⟨0⟩, header := powdrHeader, depth := 0,
    permitStateMutation := true, blobVersionedHashes := #[], fork := .Cancun }

/-- Initial top-level frame running `code` with `gas` gas. -/
def powdrInit (code : List UInt8) (gas : Nat) : EVM.State :=
  let accounts := AccountMap.empty.set powdrAddress { Account.empty with code := ⟨code.toArray⟩ }
  { toMachineState :=
      { gasAvailable := gas, activeWords := ⟨0⟩, memory := .empty,
        returnData := .empty, hReturn := .empty }
    accountMap := accounts
    substate := { Substate.empty with originalAccountMap := accounts }
    executionEnv := powdrEnv code
    pc := ⟨0⟩
    stack := []
    execLength := 0
    halt := .Running }

/-- powdr observation: upstream `Eval` returns `out`. -/
def powdr : Observation := fun code gas out =>
  Eval (powdrInit code gas) (.returned ⟨out.toArray⟩)

/-- The actual small-step execution of the witness reaches a done `RETURN`
state with empty output and 984 gas left. -/
theorem powdr_run :
    ∃ s, Steps (powdrInit code gas) s ∧ s.halt = .Returned ∧ s.callStack = [] ∧
      s.hReturn = ⟨#[]⟩ ∧ s.gasAvailable = 984 := by
  refine ⟨_,
    .trans (.running rfl (by decide +kernel)
      (.pushN _ 1 (UInt256.ofNat 4) 1 (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel))) <|
    .trans (.running rfl (by decide +kernel)
      (.jump _ (UInt256.ofNat 4) [] (by decide +kernel) (by decide +kernel) rfl
        (by decide +kernel) (by decide +kernel))) <|
    .trans (.running rfl (by decide +kernel)
      (.jumpdest _ (by decide +kernel) (by decide +kernel) (by decide +kernel))) <|
    .trans (.running rfl (by decide +kernel)
      (.push0 _ (by decide +kernel) (by decide +kernel) (by decide +kernel))) <|
    .trans (.running rfl (by decide +kernel)
      (.push0 _ (by decide +kernel) (by decide +kernel) (by decide +kernel))) <|
    .trans (.running rfl (by decide +kernel)
      (.return_ _ ⟨0⟩ ⟨0⟩ [] (by decide +kernel) rfl (by decide +kernel)
        (by decide +kernel))) <|
    .refl _, rfl, rfl, by decide +kernel, by decide +kernel⟩

theorem powdr_accepts : accepts powdr := by
  obtain ⟨s, steps, h_halt, h_cs, h_out, -⟩ := powdr_run
  refine Eval.iff_steps_halted.mpr ⟨s, steps, by simp [h_halt], h_cs, ?_⟩
  rw [State.toResult_returned s h_halt, h_out]

end Comparison

/-- info: 'Comparison.powdr_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.powdr_accepts
