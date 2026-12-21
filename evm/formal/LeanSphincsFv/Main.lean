module

public import LeanSphincsFv.Bridge.Verify
public import LeanSphincsFv.Bridge.Wots

/-!
# The deployed code answers exactly what leanSPHINCS accepts

- A call that decodes and carries no value returns the word 1 or 0, as the scheme accepts or not.
- Any other call reverts with no output.
- Either way, it keeps the state and the substate, and uses at most a proved bound of gas.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

/-- Gas that suffices for every call of the code to reach its answer: 80,968.

It counts only the gas that the code of the verifier uses, as two parts:

- the dispatcher, from the first byte of the code to the body: 184;
- the body: the digest, the 17 FORS trees, the three one-time keys and their paths: 80,784.

It bounds the gas of every path through the code, as `answers` proves; the proof does not claim that
any input uses all of it. A one-time key whose digits do not sum to 375
returns 0 before its chains; the chains of digits that sum to 375 hash `600 - 375 = 225` times. The
other data-dependent costs are the order of the two children of each of the 200 Merkle levels
(3 gas) and the PUSH0 of a digit 0 (1 gas less), both counted at their most. -/
def GAS_BOUND : Nat := DISPATCH_GAS + BODY_GAS

/-- The bound for every call, written out. -/
example : GAS_BOUND = 80968 := by decide

/-- The bound, split: 184 for the dispatcher and 80,784 for the body. -/
example : DISPATCH_GAS = 184 ∧ BODY_GAS = 80784 := by decide

/-- What a call returns: whether the scheme accepts, for calldata that decodes and no value.

Nothing is a revert with no output. -/
def answer {fork : Fork} (message : Message fork) : Option U256 :=
  match decode message.calldata with
  | none => none
  | some call => if message.value = 0 then some (if accepts call then 1 else 0) else none

/-- The bridge of the one-time key, as the verdict of the body takes it. -/
theorem wotsBridge : WotsBridge := fun hf hkp hso => run_wotsPkFromSig hf hkp hso

/-- **The body returns the verdict of the scheme**, on every call. -/
theorem verdictW_eq {fork : Fork} (message : Message fork) :
    verdictW message = if accepts (args message) then 1 else 0 :=
  verdictW_eq_of wotsBridge message

variable {fork : Fork} {message : Message fork}

/-- The arguments that `decode` gives are those that the code reads. -/
theorem eq_args_of_decode {c : Call} (h : decode message.calldata = some c) : c = args message := by
  unfold decode at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- **The deployed code answers what the scheme accepts.**

From Shanghai on, with calldata below `2 ^ 64` bytes and enough gas, the call returns that answer.

It keeps the state and the substate, and uses at most the bound of gas.

The gas is EthLib's one counter, not the state gas meter of EIP-8037 (see `meets_answers_meter`).
-/
theorem answers {fork : Fork}
    -- Every fork from Shanghai: the newest opcode of the code is PUSH0.
    (hfork : .shapella ≤ fork)
    -- The caller, the value, the calldata and the static flag are all left free here.
    {message : Message fork} {gas : Nat}
    {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    -- No chain can pay for `2 ^ 64` bytes of calldata.
    --
    -- The code compares the size of the calldata as a word, so the bound rules out wrapping.
    (hdata : message.calldata.size < 2 ^ 64)
    -- Enough gas for the longest path through the code.
    (hgas : GAS_BOUND ≤ gas) :
    -- From the first byte of the code, the frame runs to a stop, and:
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- it returns the answer, or reverts with no output;
      Answer state (answer message) evm ∧
      -- it leaves the state as it found it;
      evm.state = state ∧
      -- it keeps the substate, so it writes no log, takes no access and claims no refund;
      evm.substate = substate ∧
      -- and it uses at most the bound of gas.
      gas - GAS_BOUND ≤ evm.gas := by
  have hG : GAS_BOUND = DISPATCH_GAS + BODY_GAS := rfl
  have hD : DISPATCH_GAS = 184 := by decide
  have hB : BODY_GAS = 80784 := rfl
  have hR : REVERT_GAS = 4 := rfl
  -- The empty memory of the first frame is known memory of size 0.
  refine Spec.seq (Triple.of_imp fun _ h => known_of_at_empty h) ?_
  -- Phase: the dispatcher checks the value and the calldata, then goes on to the body.
  refine dispatch hfork hdata (ans := answer message) (low := gas - GAS_BOUND) (fun h => ?_)
    (by omega) fun hv hdec => ?_
  · -- A call that does not decode, or that carries value, answers nothing.
    unfold answer
    cases hd : decode message.calldata with
    | none => rfl
    | some c =>
      have hc := eq_args_of_decode hd
      subst hc
      exact ite_eq_right fun hv => h ⟨hv, hd⟩
  · -- A call that decodes and carries no value answers whether the scheme accepts.
    have hans : answer message = some (verdictW message) := by
      unfold answer
      rw [hdec]
      dsimp only
      rw [ite_eq_left hv, verdictW_eq message]
    rw [hans]
    -- Phase: the body returns the verdict of the scheme.
    exact body hfork (by omega)

/-- A warm `STATICCALL` of the code, with no growth of memory, consumes at most 81,068 gas: 100 for
the warm call and the bound for the callee. -/
example : GAS_BOUND + 100 = 81068 := by decide

/-- To forward the bound to the callee, a warm `STATICCALL` with no growth of memory needs at least
82,353 gas just before the opcode, and a gas operand of at least 80,968.

After the 100 of the warm call, EIP-150 forwards at most all but one 64th of the gas left: 82,253
forwards 80,968, and 82,252 only 80,967. -/
example : 82253 - 82253 / 64 = GAS_BOUND ∧ 82252 - 82252 / 64 < GAS_BOUND ∧
    100 + 82253 = 82353 := by
  decide

/-- A caller that holds 81,068 gas has 80,968 left after the warm call, and forwards only 79,703. -/
example : GAS_BOUND - GAS_BOUND / 64 = 79703 := by decide

end LeanSphincsFv
