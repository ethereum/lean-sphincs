module

public import Comparison.GeasNested

@[expose] public section
namespace Comparison.Eth.Nested
open leanSphincs leanSphincs.Evm Bridge
open EthLib.Base (U256 toAddressMasked)
open EthLib.Execution.Evm

def surcharge (e : Frame) (aw : U256) : Nat :=
  if toAddressMasked aw ∈ e.substate.accessedAddresses then 0 else 2500

def overhead (e : Frame) (aw io is oo os : U256) : Nat :=
  100 + surcharge e aw + (growth e io is oo os).cost

theorem cold_cost {e : Frame} {aw : U256} (cold : toAddressMasked aw ∉ e.substate.accessedAddresses)
    (io is oo os : U256) : overhead e aw io is oo os = 2600 + (growth e io is oo os).cost := by
  simp [overhead, surcharge, cold]

private theorem price (e : Frame) (aw : U256) :
    callBaseCost .dencun (decide (toAddressMasked aw ∉ e.substate.accessedAddresses)) =
      100 + surcharge e aw := by
  by_cases h : toAddressMasked aw ∈ e.substate.accessedAddresses <;> simp [surcharge, h] <;> rfl

structure Site (gw aw io is oo os : U256) (rest : List U256) (e : Frame) : Prop where
  running : e.running = true
  op : e.code[e.pc]? = some 0xfa
  stack : e.stack.val = gw :: aw :: io :: is :: oo :: os :: rest

structure Ready (pr : Bridge.Program) (c : Input) (gw aw io is oo os : U256)
    (rest : List U256) (e : Frame) : Prop extends Site gw aw io is oo os rest e where
  code : accountCode e (toAddressMasked aw) = .ok (rawFor pr)
  depth : e.message.depth < 1024
  plain : ∀ p, e.message.txEnv.precompiles (toAddressMasked aw) = some p →
    Precompiles.isPrecompile .dencun p.toU256.toNat = false
  input : memoryReadBytes (memoryExtend e.memory (growth e io is oo os).expandBy)
    io.toNat is.toNat = ⟨c.data.toArray⟩
  value : c.value = 0

variable {pr : Bridge.Program} {c : Input} {gw aw io is oo os : U256} {rest : List U256} {e : Frame}

def forwarded (e : Frame) (gw aw io is oo os : U256) : Nat :=
  grant (priced e (surcharge e aw)) gw io is oo os

private theorem available : forwarded e gw aw io is oo os ≤ e.gas - overhead e aw io is oo os := by
  unfold forwarded grant priced growth maxMessageCallGas overhead
  dsimp only [growth]
  omega

/-- The original caller executes STATICCALL, even when the target is cold or
both ranges grow memory. The charge uses the refund of that exact child. -/
theorem execute (p : Ready pr c gw aw io is oo os rest e)
    (enough : budget pr ≤ forwarded e gw aw io is oo os) :
    ∃ child after, Invocation pr c gw aw io is oo os rest (priced e (surcharge e aw)) child after e ∧
      Harness.Probe.Trace e [0xfa] after ∧
      e.gas = after.gas + overhead e aw io is oo os + (forwarded e gw aw io is oo os - child.gas) ∧
      forwarded e gw aw io is oo os - child.gas ≤ budget pr := by
  have cap : forwarded e gw aw io is oo os ≤ e.gas - overhead e aw io is oo os := available
  have positive : 0 < budget pr := by cases pr <;> decide
  have paid : overhead e aw io is oo os ≤ e.gas := by omega
  obtain ⟨child, after, inv⟩ := invoke_from (pr := pr) (c := c) (e := priced e (surcharge e aw))
    (gw := gw) (aw := aw) (io := io) (is := is) (oo := oo) (os := os) (rest := rest)
    (step_paid p.op p.stack (price e aw) p.code paid (by
      unfold genericCall
      split
      · rename_i deep
        change e.message.depth + 1 > 1024 at deep
        exact False.elim (by have := p.depth; omega)
      · rfl)) p.stack p.plain p.input p.value enough
  obtain ⟨upper, run⟩ := inv.run
  change child.gas ≤ forwarded e gw aw io is oo os at upper
  have gas : after.gas = e.gas - surcharge e aw -
      (forwarded e gw aw io is oo os + 100 + (growth e io is oo os).cost) + child.gas := inv.resumed.gas
  have left : forwarded e gw aw io is oo os - budget pr ≤ child.gas := inv.refund
  unfold overhead at paid cap ⊢
  exact ⟨child, after, inv, .call p.running p.op inv.step rfl run inv.resume .done, by omega, by omega⟩

/-- The grant is returned in full at depth 1024. The access, account reads
and memory expansion still occur, with no child or output copy. -/
theorem depth_failure {code : ByteArray} (p : Site gw aw io is oo os rest e)
    (hc : accountCode e (toAddressMasked aw) = .ok code) (depth : 1024 ≤ e.message.depth)
    (paid : overhead e aw io is oo os ≤ e.gas) :
    ∃ after : Frame, EthLib.Execution.Evm.step fork e = .ok (.next after) ∧
      after.running = true ∧ after.pc = e.pc + 1 ∧ after.stack.val = 0 :: rest ∧
      after.returnData = .empty ∧ after.memory = memoryExtend e.memory (growth e io is oo os).expandBy ∧
      after.state = (e.state.recordAccountRead (toAddressMasked aw)).recordAccountRead e.message.currentTarget ∧
      after.substate = { e.substate with accessedAddresses :=
        e.substate.accessedAddresses.insert (toAddressMasked aw) } ∧
      after.message = e.message ∧ after.code = e.code ∧
      after.gas = e.gas - overhead e aw io is oo os - forwarded e gw aw io is oo os +
        forwarded e gw aw io is oo os ∧ e.gas = after.gas + overhead e aw io is oo os := by
  have cap : forwarded e gw aw io is oo os ≤ e.gas - overhead e aw io is oo os := available
  have drop : e.stack.val.drop 6 = rest := by rw [p.stack]; rfl
  have len : rest.length + 6 ≤ 1024 := by
    have h := e.stack.property; rw [p.stack] at h; simp at h; exact h
  have nf : ¬ rest.length = 1024 := by omega
  let x := caller (priced e (surcharge e aw)) (toAddressMasked aw) gw io is oo os
  let after := advance { x with
    stack := ⟨0 :: rest, by simp only [List.length_cons, STACK_LIMIT]; omega⟩
    gas := x.gas + forwarded e gw aw io is oo os }
  refine ⟨after, step_paid p.op p.stack (price e aw) hc paid ?_, ?_⟩
  · unfold genericCall
    rw [ite_eq_left (show (caller (priced e (surcharge e aw)) (toAddressMasked aw) gw io is oo os).message.depth + 1 >
      STACK_DEPTH_LIMIT from (show e.message.depth + 1 > 1024 by omega))]
    simp only [skipCall, refillStateGas, message_gas, message_reservoir, pushWord, Stack.push, caller,
      priced, drop, STACK_LIMIT, nf, dite_false, bind, Except.bind, pure, Except.pure]
    rfl
  · refine ⟨p.running, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · change e.gas - surcharge e aw - (forwarded e gw aw io is oo os + 100 +
        (growth e io is oo os).cost) + forwarded e gw aw io is oo os = _
      unfold overhead; omega
    · change e.gas = e.gas - surcharge e aw - (forwarded e gw aw io is oo os + 100 +
        (growth e io is oo os).cost) + forwarded e gw aw io is oo os + _
      unfold overhead at paid cap ⊢; omega

/-- Exceptional halts, including out-of-gas, are distinct from a small but
sufficient grant. The mask is zero even if the old output word was one. -/
theorem exception_return {child : Frame} {err : EvmError} (p : Site gw aw io is oo os rest e) :
    let x := caller (priced e (surcharge e aw)) (toAddressMasked aw) gw io is oo os
    ∃ after : Frame, resumeCall fork x 0 oo os (exceptionalHalt child err) = .ok after ∧
      after.stack.val = 0 :: rest ∧ after.returnData = .empty ∧ after.memory = x.memory ∧
      after.gas = x.gas ∧ ∀ loaded : U256, after.stack.val.headD 0 &&& loaded = 0 := by
  obtain ⟨after, ret, res⟩ := resume (e := priced e (surcharge e aw))
    (a := toAddressMasked aw) (gw := gw) (aw := aw) (io := io) (is := is) (oo := oo) (os := os)
    (rest := rest) p.stack (exceptionalHalt child err)
  have stack : after.stack.val = 0 :: rest := res.stack
  refine ⟨after, ret, stack, res.returnData, ?_, res.gas, fun loaded => by simp [stack]⟩
  rw [res.memory, write_empty (by rfl)]
  rfl

end Comparison.Eth.Nested
