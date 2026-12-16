module

public import EthLib.Execution.Evm.Call.MessageCall

/-!
# One STATICCALL step of a caller frame in EthLib

The caller's STATICCALL at Cancun (`Fork.dencun`), with one gas counter (`Nat`).

The step pops the six operands, pays the target access, the growth of memory and the gas it passes
on, and asks for a message. The message runs through `processMessage`, and `resumeCall` gives
the caller its flag, the return data and the copy of the output, whatever the callee returned.
-/

@[expose] public section
namespace Comparison.Eth.Nested
open EthLib.Base (Address Fork U256 toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

abbrev F := Evm .dencun Nat

/-- The growth of memory for the input and the output ranges of the call. -/
def growth (e : F) (io is oo os : U256) : ExtendMemory :=
  extendMemory e.memory.size [(io, is), (oo, os)]

/-- The gas that the callee gets: the requested gas, capped by all but one 64th of the gas
left after the warm access and the growth of memory (EIP-150). -/
def grant (e : F) (gw io is oo os : U256) : Nat :=
  min gw.toNat (maxMessageCallGas (e.gas - (growth e io is oo os).cost - 100))

/-- The caller as it waits for its callee: operands popped, call paid, memory grown, return
data cleared, target warm and both accounts read. -/
def caller (e : F) (a : Address) (gw io is oo os : U256) : F :=
  { e with
    stack := ⟨e.stack.val.drop 6, by have := e.stack.property; simp only [List.length_drop]; omega⟩
    memory := memoryExtend e.memory (growth e io is oo os).expandBy
    gas := e.gas - (grant e gw io is oo os + 100 + (growth e io is oo os).cost)
    returnData := .empty
    state := (e.state.recordAccountRead a).recordAccountRead e.message.currentTarget
    substate := { e.substate with accessedAddresses := e.substate.accessedAddresses.insert a } }

/-- The message that the STATICCALL sends to `a`, whose code is `code`. -/
def message (e : F) (a : Address) (code : ByteArray) (gw io is oo os : U256) : Message .dencun :=
  callMessage .staticcall ⟨gw, a, 0, io, is, oo, os⟩ ⟨a, code, false, 0⟩ (grant e gw io is oo os) 0
    (caller e a gw io is oo os)

/-! ## The step -/

private theorem step_staticcall {e : F} (hop : e.code[e.pc]? = some 0xfa) :
    step .dencun e = callStep .staticcall e := by
  obtain ⟨h, hb⟩ := getElem?_eq_some_iff.mp hop
  unfold step stepWith
  simp only [h, dite_true, hb]
  rfl

private theorem pops {e : F} {gw aw io is oo os : U256} {rest : List U256}
    (h : e.stack.val = gw :: aw :: io :: is :: oo :: os :: rest) :
    popCallOperands .staticcall e = .ok (⟨gw, toAddressMasked aw, 0, io, is, oo, os⟩,
      { e with stack := ⟨rest, by have := e.stack.property; rw [h] at this; simp at this; omega⟩ }) := by
  rcases e with ⟨_, ⟨stk, hs⟩⟩
  dsimp only at h
  subst h
  rfl

private theorem delegation {x : F} {a : Address} {code : ByteArray}
    (hc : accountCode x a = .ok code) (known : Nat) :
    accessDelegation x a known = .ok (⟨a, code, false, 0⟩, x) := by
  unfold accessDelegation bindDelegation
  rw [hc]
  rfl

private theorem gasLeft_nat (n : Nat) : GasMeter.gasLeft n = n := rfl
private theorem reservoir_nat (n : Nat) : GasMeter.reservoir n = 0 := rfl
private theorem not_neg (x : U256) : ¬ x < 0 := by simp [BitVec.lt_def]

private theorem charge {x : F} {n : Nat} (h : n ≤ x.gas) :
    chargeGas x n = .ok { x with gas := x.gas - n } := by
  simp only [chargeGas, GasMeter.charge, bind, Except.bind, pure, Except.pure,
    show ¬ x.gas < n by omega, ite_false]

/-- The call pays at most the gas of the frame. -/
theorem grant_le {e : F} {gw io is oo os : U256} (hgas : 100 + (growth e io is oo os).cost ≤ e.gas) :
    grant e gw io is oo os + 100 + (growth e io is oo os).cost ≤ e.gas := by
  unfold grant maxMessageCallGas
  omega

/-- Deduct just the cold surcharge, before applying the warm EIP-150 formula. -/
def priced (e : F) (s : Nat) : F := { e with gas := e.gas - s }

private theorem msg_gas {e : F} {gw io is oo os : U256} {s : Nat}
    (hgas : 100 + s + (growth e io is oo os).cost ≤ e.gas) :
    messageCallGas .dencun 0 gw.toNat e.gas (growth e io is oo os).cost (100 + s) =
      ⟨grant (priced e s) gw io is oo os + (100 + s), grant (priced e s) gw io is oo os⟩ := by
  simp only [messageCallGas, messageCallGasUsing, ite_true, Nat.add_zero,
    show Fork.dencun ≥ Fork.tangerineWhistle ∧ 100 + s + (growth e io is oo os).cost ≤ e.gas from
      ⟨by decide, hgas⟩]
  rw [show e.gas - (growth e io is oo os).cost - (100 + s) =
    e.gas - s - (growth e io is oo os).cost - 100 by omega]
  rfl

/-- Factor out the EIP-2929 surcharge at the actual opcode. `genericCall` still
performs the depth check, including a refund when no child can be started. -/
theorem step_paid {e : F} {code : ByteArray} {gw aw io is oo os : U256} {rest : List U256}
    {s : Nat} {result : StepResult .dencun Nat}
    (hop : e.code[e.pc]? = some 0xfa)
    (h : e.stack.val = gw :: aw :: io :: is :: oo :: os :: rest)
    (price : callBaseCost .dencun (decide (toAddressMasked aw ∉ e.substate.accessedAddresses)) = 100 + s)
    (hc : accountCode e (toAddressMasked aw) = .ok code)
    (hgas : 100 + s + (growth e io is oo os).cost ≤ e.gas)
    (finish : genericCall (caller (priced e s) (toAddressMasked aw) gw io is oo os)
      (message (priced e s) (toAddressMasked aw) code gw io is oo os) 0 oo os = .ok result) :
    step .dencun e = .ok result := by
  have cap : 100 + (growth (priced e s) io is oo os).cost ≤ (priced e s).gas := by
    change 100 + (growth e io is oo os).cost ≤ e.gas - s
    omega
  have cap' := grant_le (gw := gw) cap
  change grant (priced e s) gw io is oo os + 100 + (growth e io is oo os).cost ≤ e.gas - s at cap'
  rw [step_staticcall hop, callStep_eq, pops h]
  simp only [bind, Except.bind, accessAddress, show Fork.berlin ≤ Fork.dencun by decide,
    ite_true, checkGas, show ¬ (Fork.dencun ≥ Fork.glamsterdam) by decide,
    false_and, ite_false, pure, Except.pure]
  rw [delegation (code := code) ?hc]
  case hc => exact hc
  simp only [payCall_eq, callExtraGas, callNewAccountStateGas, callNewAccountExecutionGas,
    show ¬ (Fork.dencun ≥ Fork.glamsterdam) by decide, false_and, ite_false, reduceCtorEq, price,
    callValueCost, ite_true, Nat.add_zero, recordAccountRead, gasLeft_nat]
  rw [← growth, msg_gas hgas, charge ?hle]
  case hle =>
    change grant (priced e s) gw io is oo os + (100 + s) + (growth e io is oo os).cost ≤ e.gas
    omega
  simp only [bind, Except.bind, pure, Except.pure, finishCall, finishCallUsing, reservoir_nat,
    reduceCtorEq, false_and, ite_false, callerFrame, recordAccountRead, not_neg]
  rw [show e.gas - (grant (priced e s) gw io is oo os + (100 + s) + (growth e io is oo os).cost) =
    e.gas - s - (grant (priced e s) gw io is oo os + 100 + (growth e io is oo os).cost) by omega]
  rcases e with ⟨_, ⟨stk, _⟩⟩
  dsimp only at h
  subst h
  exact congrArg (keepReads _ .next) (congrArg (keepReads _ .next) finish) |>.trans rfl

theorem step_child {e : F} {code : ByteArray} {gw aw io is oo os : U256} {rest : List U256}
    (hop : e.code[e.pc]? = some 0xfa)
    (h : e.stack.val = gw :: aw :: io :: is :: oo :: os :: rest)
    (warm : toAddressMasked aw ∈ e.substate.accessedAddresses)
    (hc : accountCode e (toAddressMasked aw) = .ok code) (depth : e.message.depth < 1024)
    (hgas : 100 + (growth e io is oo os).cost ≤ e.gas) :
    step .dencun e = .ok (.child (caller e (toAddressMasked aw) gw io is oo os)
      (message e (toAddressMasked aw) code gw io is oo os)
      (resumeCall .dencun (caller e (toAddressMasked aw) gw io is oo os) 0 oo os)) := by
  refine step_paid (s := 0) hop h ?_ hc hgas ?_
  · simp only [warm, not_true, decide_false]; rfl
  · unfold genericCall
    split
    · rename_i deep
      change e.message.depth + 1 > 1024 at deep
      omega
    · rfl

/-! ## The message -/

section Message
variable (e : F) (a : Address) (code : ByteArray) (gw io is oo os : U256)

theorem message_isStatic : (message e a code gw io is oo os).isStatic = true := rfl
theorem message_depth : (message e a code gw io is oo os).depth = e.message.depth + 1 := rfl
theorem message_gas : (message e a code gw io is oo os).gas = grant e gw io is oo os := rfl
theorem message_reservoir : (message e a code gw io is oo os).reservoir = 0 := rfl
theorem message_value : (message e a code gw io is oo os).value = 0 := rfl
theorem message_code : (message e a code gw io is oo os).code = code := rfl
theorem message_target : (message e a code gw io is oo os).target = some a := rfl
theorem message_currentTarget : (message e a code gw io is oo os).currentTarget = a := rfl
theorem message_codeAddress : (message e a code gw io is oo os).codeAddress = some a := rfl
theorem message_caller : (message e a code gw io is oo os).caller = e.message.currentTarget := rfl
theorem message_txEnv : (message e a code gw io is oo os).txEnv = e.message.txEnv := rfl
theorem message_disablePrecompiles :
    (message e a code gw io is oo os).disablePrecompiles = false := rfl
theorem message_data : (message e a code gw io is oo os).data =
    memoryReadBytes (memoryExtend e.memory (growth e io is oo os).expandBy) io.toNat is.toNat := rfl

end Message

/-- Bytes already in memory are read the same from the grown memory. -/
theorem read_extend {m : ByteArray} {n start size : Nat} (h : start + size ≤ m.size) :
    memoryReadBytes (memoryExtend m n) start size = memoryReadBytes m start size := by
  unfold memoryReadBytes memoryExtend
  split
  · rfl
  split
  · rfl
  rw [ByteArray.extract_append]
  have : ByteArray.extract (ByteArray.mk (Array.replicate n 0)) (start - m.size)
      (start + size - m.size) = .empty := by
    ext1
    simp only [ByteArray.data_extract, ByteArray.data_empty]
    simp only [Array.extract_eq_empty_iff]
    omega
  rw [this]
  exact ByteArray.append_empty

/-! ## The callee, through `processMessage` -/

private theorem sub_ok {P : F → Prop} {x : Except EvmError {a // P a}} {f : F}
    (h : Subtype.val <$> x = .ok f) : ∃ hf, x = .ok ⟨f, hf⟩ := by
  cases x with
  | error => cases h
  | ok v => cases h; exact ⟨v.property, rfl⟩

/-- A message with no value to an account that is no precompile runs the frame of its code,
from the state it starts from, and ends with that frame rolled back on error.

The run of the frame may be known for each runner of messages, as for code that sends none. -/
theorem process {m : Message .dencun} {st : TransactionState} {sub : Substate} {P : F → Prop}
    (hpre : precompileAddress .dencun m = none) (hv : m.value = 0)
    (run : ∀ (R : MessageRunner .dencun Nat m.gas) b, ∃ f, runFrame (step .dencun)
      (step_decreases .dencun) m.gas R (startFrame m st sub (GasMeter.start m.gas m.reservoir)) b =
        .ok f ∧ P f) :
    ∃ f, P f ∧ ∃ h, processMessage .dencun m st sub = .ok ⟨rollbackOnError st f, h⟩ := by
  unfold processMessage
  rw [processMessageWith]
  simp only [hv, ne_eq, not_true_eq_false, and_false, ite_false, startState, hpre,
    show ¬ Fork.dencun < Fork.paris by decide, pure_bind]
  obtain ⟨f, r, pf⟩ := run (fun caller child _ => match child.target with
    | some _ => processMessageWith .dencun (fun _ => pure ()) child caller.state caller.substate.child
    | none => processCreateMessageWith .dencun (fun _ => pure ()) child caller.state
        caller.substate.child) (Nat.le_refl _)
  obtain ⟨hf, hx⟩ := sub_ok r
  refine ⟨f, pf, ?_⟩
  erw [hx]
  refine ⟨?_, rfl⟩
  simp only [rollbackOnError]
  split <;> (try split) <;> exact hf

/-- The code address of the message is no precompile. -/
theorem no_precompile {e : F} {a : Address} {code : ByteArray} {gw io is oo os : U256}
    (plain : ∀ p, e.message.txEnv.precompiles a = some p →
      Precompiles.isPrecompile .dencun p.toU256.toNat = false) :
    precompileAddress .dencun (message e a code gw io is oo os) = none := by
  unfold precompileAddress
  rw [message_codeAddress, message_txEnv, Option.bind_some]
  split
  · rename_i p hp
    dsimp only
    rw [plain p hp]
    rfl
  · rfl

/-- An empty output leaves memory as it is. -/
theorem write_empty {m out : ByteArray} {start n : Nat} (h : out.size = 0) :
    memoryWrite m start (out.extract 0 n) = m := by
  simp [memoryWrite, h]

/-- The output copied into memory reads back. -/
theorem read_write {m v : ByteArray} {start : Nat} (h : start + v.size ≤ m.size) :
    memoryReadBytes (memoryWrite m start v) start v.size = v := by
  unfold memoryWrite memoryReadBytes
  split
  · rename_i hv
    ext1
    simp_all
  · rename_i hv
    rw [ByteArray.copySlice_eq_append]
    ext1
    have e1 : min start m.size = start := by omega
    simp [e1]
    rw [Array.extract_eq_empty_of_le (Nat.min_le_left _ _)]
    exact Array.empty_append.trans Array.extract_size

/-- A callee that ends with no error keeps its frame. -/
theorem rollback_ok {st : TransactionState} {f : F} (h : f.error = none) :
    rollbackOnError st f = f := by
  simp [rollbackOnError, h]

/-- A callee that reverts gets back the state from before it, and keeps its gas and output. -/
theorem rollback_revert {st : TransactionState} {f : F} (h : f.error = some .revert) :
    rollbackOnError st f = { f with state := f.state.restoreTxState st } := by
  simp [rollbackOnError, h]
  rfl

/-! ## The caller, through `resumeCall` -/

/-- What the caller is once its callee ends with `child`: the flag on its stack, the output of
the callee as return data and copied into memory, and the gas left of the callee given back. -/
structure Resumed (e : F) (a : Address) (gw io is oo os : U256) (rest : List U256) (child after : F) :
    Prop where
  stack : after.stack.val = (if child.error.isNone then 1 else 0) :: rest
  returnData : after.returnData = child.output
  memory : after.memory = memoryWrite (memoryExtend e.memory (growth e io is oo os).expandBy)
    oo.toNat (child.output.extract 0 (min os.toNat child.output.size))
  pc : after.pc = e.pc + 1
  gas : after.gas = e.gas - (grant e gw io is oo os + 100 + (growth e io is oo os).cost) + child.gas
  running : after.running = e.running
  error : after.error = e.error
  message : after.message = e.message
  code : after.code = e.code
  flags : after.validJumpDestinations = e.validJumpDestinations
  state : after.state = child.state
  incorporated : after.substate =
    (incorporateChild .dencun (caller e a gw io is oo os) child).substate

/-- A child that leaves its initial substate alone contributes no new logs,
refunds, deletions, touches or accesses, whether successful or reverted. -/
theorem incorporate_unchanged {x child : F} (h : child.substate = x.substate.child) :
    (incorporateChild .dencun x child).substate = x.substate := by
  have same (s : Std.ExtTreeSet Address) : s.insertMany s.toList = s := by
    ext a
    simp only [Std.ExtTreeSet.mem_insertMany_list, List.contains_iff_mem,
      Std.ExtTreeSet.mem_toList, or_self]
  rw [incorporateChild_eq]
  simp only [touchedOnError, touchedOnSuccess, show ¬ Fork.dencun < Fork.paris by decide,
    and_false, false_and, ite_false, h, Substate.child, Substate.empty, same, Array.append_empty,
    Int.add_zero, ite_self]

theorem resume {e : F} {a : Address} {gw aw io is oo os : U256} {rest : List U256}
    (h : e.stack.val = gw :: aw :: io :: is :: oo :: os :: rest) (child : F) :
    ∃ after, resumeCall .dencun (caller e a gw io is oo os) 0 oo os child = .ok after ∧
      Resumed e a gw io is oo os rest child after := by
  have len : rest.length + 6 ≤ 1024 := by
    have := e.stack.property; rw [h] at this; simp at this; exact this
  have drop : e.stack.val.drop 6 = rest := by rw [h]; rfl
  have nf : ¬ rest.length = 1024 := by omega
  unfold resumeCall
  cases hn : child.error.isNone <;>
    simp only [hn, incorporateChild_eq, refillStateGas, pushWord, Stack.push, bind, Except.bind,
      pure, Except.pure, caller, drop, STACK_LIMIT, nf, dite_false, Bool.false_eq_true, ite_false,
      ite_true] <;>
    refine ⟨_, rfl, ⟨by simp [advance, hn], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩ <;>
    simp only [incorporateChild_eq, hn, Bool.false_eq_true, ite_false, ite_true] <;> rfl

/-! ## The loop of the caller -/

/-- The runner of the messages of a step in `processMessage`: a message with a target runs as
`processMessage`, from the state and substate of the caller; a creation as
`processCreateMessage`. -/
def nested (bound : Nat) : MessageRunner .dencun Nat bound := fun caller child _ =>
  match child.target with
  | some _ => processMessage .dencun child caller.state caller.substate.child
  | none => processCreateMessage .dencun child caller.state caller.substate.child

/-- `processMessage` of a message with no value to code that is no precompile runs its frame
with the runner `nested`. So every caller frame that the run of a message reaches steps with it. -/
theorem process_nested {m : Message .dencun} {st : TransactionState} {sub : Substate}
    (hpre : precompileAddress .dencun m = none) (hv : m.value = 0) :
    processMessage .dencun m st sub =
      (fun ended => ⟨rollbackOnError st ended.val, by
        unfold rollbackOnError; split <;> (try (dsimp only; split)) <;> exact ended.property⟩) <$>
        runFrameWith (fun _ => pure ()) (step .dencun) (step_decreases .dencun) m.gas (nested m.gas)
          (startFrame m st sub (GasMeter.start m.gas m.reservoir)) (Nat.le_refl _) := by
  unfold processMessage
  rw [processMessageWith]
  simp only [hv, ne_eq, not_true_eq_false, and_false, ite_false, startState, hpre,
    show ¬ Fork.dencun < Fork.paris by decide, pure_bind]
  rfl

/-- A step that asks for a message, which the runner runs to `child`, from which the caller
resumes to `after`, lets the loop go on from `after`. -/
theorem runFrame_child {bound : Nat} {R : MessageRunner .dencun Nat bound} {e x after child : F}
    {msg : Message .dencun} {resume : F → Except EvmError F} {b : GasMeter.gasHeld e.gas ≤ bound}
    (running : e.running = true) (hs : step .dencun e = .ok (.child x msg resume))
    (hr : ∀ lt, ∃ hc, R x msg lt = .ok ⟨child, hc⟩) (hres : resume child = .ok after) :
    ∃ b', runFrame (step .dencun) (step_decreases .dencun) bound R e b =
      runFrame (step .dencun) (step_decreases .dencun) bound R after b' := by
  have lower := step_decreases .dencun running hs
  obtain ⟨hc, hR⟩ := hr (Nat.lt_of_lt_of_le lower.1 b)
  refine ⟨Nat.le_trans (gasHeld_le_of_measure_lt (lower.2 child after hc hres)) b, ?_⟩
  unfold runFrame
  conv => lhs; rw [runFrameWith]
  simp only [running, dite_true]
  split
  · rename_i h; rw [hs] at h; cases h
  · rename_i h; rw [hs] at h; cases h
  · rename_i h
    rw [hs] at h
    cases h
    simp only [bind, Except.bind, hR, pure, Except.pure]
    split
    · rename_i h; rw [hres] at h; cases h
    · rename_i h; rw [hres] at h; cases h; rfl

end Comparison.Eth.Nested
