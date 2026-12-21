module

public import LeanSphincsFv.Main
public import LeanSphincsFv.Supported
public import EthLib.Execution.Proofs.Evm.Logic.CallMeter

/-!
# The verifier as its callers see it

- A whole message call of the code ends with the answer of the frame.
- The runner of the interpreter meets the assumption that the call rules of EthLib take.
- The code passes the check of the state gas meter, so the result carries over to that meter.
- `decode_eq_some` (`Decode.lean`): calldata decodes exactly when it is the ABI encoding of a key,
  a message and a signature.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)
open leanSphincs

/-! ## Message calls -/

/-- **A message call of the code ends with its answer.**

A message to the code, with no value, no precompile and enough gas, ends with a stopped frame.

That frame answers what the scheme accepts, keeps the start state and the substate, and uses at most
the bound of gas.

The message call ends with that frame, rolled back on a revert. -/
theorem processMessage_answers {fork : Fork} (hfork : .shapella ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} (hcode : message.code = CODE)
    (hdata : message.calldata.size < 2 ^ 64) (hgas : GAS_BOUND ≤ message.gas)
    (noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    (noPrecompile : precompileAddress fork message = none) :
    ∃ stopped, (Answer (startState fork message state) (answer message) stopped ∧
        stopped.state = startState fork message state ∧ stopped.substate = substate ∧
        message.gas - GAS_BOUND ≤ stopped.gas) ∧
      (processMessage fork message state substate).map Subtype.val =
        .ok (rollbackOnError state stopped) :=
  processMessage_of_spec (answers hfork hdata hgas) noValue noPrecompile (at_startFrame hcode _ _)

/-- What a stopped frame of the code holds, for a message from a state and a substate. -/
abbrev Stops {fork : Fork} (message : Message fork) (state : TransactionState)
    (substate : Substate) (evm : Evm fork Nat) : Prop :=
  Answer (startState fork message state) (answer message) evm ∧
    evm.state = startState fork message state ∧ evm.substate = substate ∧
    message.gas - GAS_BOUND ≤ evm.gas

/-- The messages that the result covers: calldata below `2 ^ 64` bytes and enough gas. -/
abbrev Covers {fork : Fork} (message : Message fork) (_ : TransactionState) (_ : Substate) :
    Prop :=
  message.calldata.size < 2 ^ 64 ∧ GAS_BOUND ≤ message.gas

/-- **The callee assumption of the code.**

The runner of the interpreter meets the assumption that a call of the code ends with a stopped
frame of the answer, for each bound on the gas of messages.

The call rules of EthLib, such as STATICCALL to a callee that returns a word, take it. -/
theorem meets_answers {fork : Fork} (hfork : .shapella ≤ fork) (bound : Nat) :
    Meets (RunsAs CODE Covers Stops) (processRunner fork bound) :=
  meets_of_spec (G := Covers) (fun _ _ _ _ hg => answers hfork hg.1 hg.2) bound

/-! ## The state gas meter -/

/-- **The callee assumption under the state gas meter.**

The runner of the state gas meter meets the same assumption, seen under one counter.

So the result holds from Glamsterdam too, where calls run under that meter. -/
theorem meets_answers_meter {fork : Fork} (hfork : .shapella ≤ fork) (bound : Nat) :
    Meets (RunsAsMeter CODE Covers Stops) (processRunner (Meter := StateGasMeter) fork bound) :=
  meets_runsAsMeter (A := fun _ _ _ => True) (AH := fun _ _ _ => True) supportedCode_CODE
    (fun _ _ _ _ hg => SpecUnder.of_spec (answers hfork hg.1 hg.2))
    (fun _ _ _ stopped hq => by
      obtain ⟨⟨-, hres⟩, -⟩ := hq
      unfold Carried
      split at hres
      · exact Or.inl hres.1
      · exact Or.inr hres.1)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (meets_process fork) bound

end LeanSphincsFv
