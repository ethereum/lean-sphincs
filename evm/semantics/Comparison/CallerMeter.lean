module

public import Comparison.GeasNested
public import Comparison.ProbeTrace

@[expose] public section
namespace Comparison.Eth.Harness
open leanSphincs leanSphincs.Evm Nested
open EthLib.Base (U256 Address)
open EthLib.Execution.Evm (ceil32 extendMemory maxMessageCallGas memoryReadBytes memoryExtend
  runFrame step_decreases GasMeter)

/-- The input range and the 32-byte return buffer at offset zero are
already inside caller memory. -/
theorem no_growth {e : Frame} {io is : U256} (input : io.toNat + is.toNat ≤ e.memory.size)
    (output : 32 ≤ e.memory.size) : growth e io is 0 32 = ⟨0,0⟩ := by
  have mono {i j : Nat} (le : i ≤ j) : ceil32 i ≤ ceil32 j := by
    rw [Memory.ceil32_eq, Memory.ceil32_eq]
    unfold words
    omega
  have out : ceil32 ((0 : U256).toNat + (32 : U256).toNat) ≤ ceil32 e.memory.size := mono output
  simp only [growth, extendMemory, mono input, out, ite_true]
  split <;> rfl

/-- Sufficient remaining gas at STATICCALL, before charging warm access and
applying the EIP-150 cap. The preceding GAS requests all of it. -/
def callGas : Bridge.Program → Nat
  | .solidity => 92741
  | .geas => 77867

theorem margin (pr : Bridge.Program) : budget pr + 119 ≤ callGas pr := by cases pr <;> decide

theorem enough_grant {pr : Bridge.Program} {e : Frame} {gw io is : U256}
    (input : io.toNat + is.toNat ≤ e.memory.size)
    (output : 32 ≤ e.memory.size) (requested : gw.toNat = e.gas) (gas : callGas pr ≤ e.gas) :
    budget pr ≤ grant e gw io is 0 32 := by
  rw [grant, no_growth input output, requested, maxMessageCallGas]
  cases pr <;> simp only [callGas, budget] at gas ⊢ <;> omega

/-- The threshold is exact for forwarding the proved frame budget (not a
claim that every verification consumes the full budget). -/
theorem geas_grant_iff {e : Frame} {gw io is : U256}
    (input : io.toNat + is.toNat ≤ e.memory.size) (output : 32 ≤ e.memory.size)
    (requested : gw.toNat = e.gas) :
    76552 ≤ grant e gw io is 0 32 ↔ 77867 ≤ e.gas := by
  rw [grant, no_growth input output, requested, maxMessageCallGas]
  dsimp only
  omega

/-- With already allocated buffers, the charge is exactly 23 + 100 + 13
plus gas spent by the child. The last two opcodes need six additional gas. -/
theorem resumed_cost {pr : Bridge.Program} {e child after : Frame} {a : Address} {gw io is : U256}
    {rest : List U256} (input : io.toNat + is.toNat ≤ e.memory.size)
    (output : 32 ≤ e.memory.size) (gas : callGas pr ≤ e.gas)
    (unused : grant e gw io is 0 32 - budget pr ≤ child.gas)
    (upper : child.gas ≤ grant e gw io is 0 32)
    (resume : Resumed e a gw io is 0 32 rest child after) :
    19 ≤ after.gas ∧ e.gas + 23 - (after.gas - 13) = 136 + (grant e gw io is 0 32 - child.gas) ∧
      e.gas + 23 - (after.gas - 13) ≤ budget pr + 136 := by
  have free := no_growth input output
  have buffer := (margin pr).trans gas
  have afford := grant_le (gw := gw) (e := e) (io := io) (is := is) (oo := 0) (os := 32)
    (by rw [free]; exact (show 100 + 0 ≤ e.gas by omega))
  have paid := resume.gas
  rw [free] at afford paid
  dsimp only at afford paid
  omega

/-- Caller-visible effect of the actual resumed STATICCALL. Empty REVERT
does not zero an existing word in memory: the stack flag is essential. -/
def Returned (result : Option Bool) (rest : List U256) (e after : Frame) : Prop :=
  match result with
  | none => after.stack.val = 0 :: rest ∧ after.returnData.data.toList = [] ∧
      after.memory = e.memory
  | some v => after.stack.val = 1 :: rest ∧ after.returnData.data.toList = answer v ∧
      memoryReadBytes after.memory 0 32 = after.returnData

private theorem copied {e child after : Frame} {a : Address} {gw io is : U256}
    {rest : List U256} (input : io.toNat + is.toNat ≤ e.memory.size)
    (output : 32 ≤ e.memory.size) (size : child.output.size = 32)
    (r : Resumed e a gw io is 0 32 rest child after) :
    memoryReadBytes after.memory 0 32 = after.returnData := by
  have fit : 0 + child.output.size ≤ e.memory.size := by omega
  have get := read_write fit
  rw [size] at get
  have cut : child.output.extract 0 (min (32 : U256).toNat child.output.size) = child.output := by
    rw [show min (32 : U256).toNat child.output.size = child.output.size from
      min_eq_right (by rw [size]; decide)]
    exact ByteArray.extract_zero_size
  rw [r.returnData, r.memory, no_growth input output, cut]
  exact get

/-- The actual child, message run and resumption, with the caller still running
the same code one byte later. -/
theorem warm_trace {pr : Bridge.Program} {c : Input} {gw aw io is : U256} {rest : List U256} {e : Frame}
    (p : PoisedFor pr c gw aw io is 0 32 rest e) (output : 32 ≤ e.memory.size)
    (requested : gw.toNat = e.gas) (gas : callGas pr ≤ e.gas) :
    ∃ child after : Frame, Invocation pr c gw aw io is 0 32 rest e child after ∧
      Probe.Trace e [0xfa] after ∧ after.running = true ∧ after.code = e.code ∧
      after.pc = e.pc + 1 ∧ Returned (decision pr c) rest e after ∧
      19 ≤ after.gas ∧ e.gas + 23 - (after.gas - 13) = 136 + (grant e gw io is 0 32 - child.gas) ∧
      e.gas + 23 - (after.gas - 13) ≤ budget pr + 136 := by
  obtain ⟨child, after, inv⟩ := invoke p (enough_grant p.input output requested gas)
  obtain ⟨upper, run⟩ := inv.run
  have r := inv.resumed
  refine ⟨child, after, inv, .call p.running p.op inv.step rfl run inv.resume .done,
    r.running.trans p.running, r.code, r.pc, ?_, resumed_cost p.input output gas inv.refund upper r⟩
  have result := inv.verdict
  generalize decision pr c = d at result ⊢
  cases d with
  | none =>
    obtain ⟨err, out⟩ := result
    have empty : child.output.size = 0 := by simpa using congrArg List.length out
    refine ⟨?_, ?_, ?_⟩
    · rw [r.stack, err]; rfl
    · rw [r.returnData, out]
    · rw [r.memory, no_growth p.input output, write_empty empty]
      rfl
  | some v =>
    obtain ⟨err, out⟩ := result
    have size : child.output.size = 32 := by
      simpa [answer, length_bytes] using congrArg List.length out
    refine ⟨?_, ?_, copied p.input output size r⟩
    · rw [r.stack, err]; rfl
    · rw [r.returnData, out]

/-- The caller loop continues from the actual resumed frame. -/
theorem warm_runtime {c : Input} {gw aw io is : U256} {rest : List U256} {e : Frame}
    (p : Poised c gw aw io is 0 32 rest e) (output : 32 ≤ e.memory.size)
    (requested : gw.toNat = e.gas) (gas : 92741 ≤ e.gas)
    {bound : Nat} (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ after : Frame, after.pc = e.pc + 1 ∧ Returned (evmResult c) rest e after ∧
      (13 ≤ after.gas ∧ e.gas + 23 - (after.gas - 13) ≤ 91330) ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) after b' := by
  obtain ⟨_, after, _, trace, _, _, pc, ret, enough, _, cost⟩ := warm_trace p output requested gas
  exact ⟨after, pc, ret, ⟨by omega, cost⟩, trace.loop b⟩

/-- `and(success, mload(0))` in `LeanSphincsTest.run` masks the stale output
buffer on failure. The two false cases have different success flags. -/
theorem caller_bit {result : Option Bool} {rest : List U256} {e after : Frame}
    (ret : Returned result rest e after) :
    after.stack.val.headD 0 &&& word (memoryReadBytes after.memory 0 32).data.toList =
      (if result = some true then 1 else 0) := by
  cases result with
  | none =>
    obtain ⟨stack, _, _⟩ := ret
    simp [stack]
  | some v =>
    obtain ⟨stack, data, copy⟩ := ret
    rw [stack, copy, data, answer, word_bytes]
    cases v <;> simp

/-- A canonical Geas call always succeeds at the EVM level. Signature
validity determines the returned word, not the STATICCALL success flag. -/
theorem geas_staticcall_verify {pk msg sig extra : Spec.Bytes} (hp : pk.length = 40)
    (hm : msg.length = 40) (hs : sig.length = 6772) (size : 7096 + extra.length < 2^256)
    {gw aw io is : U256} {rest : List U256} {e : Frame}
    (p : PoisedFor .geas (Geas.callData pk msg sig extra) gw aw io is 0 32 rest e)
    (output : 32 ≤ e.memory.size) (requested : gw.toNat = e.gas) (gas : 77867 ≤ e.gas) :
    let expected := answer (Id.run (simulateQ keccakOracle (Spec.verify pk msg sig)))
    ∃ child after, Invocation .geas (Geas.callData pk msg sig extra) gw aw io is 0 32 rest e child after ∧
      after.stack.val = 1 :: rest ∧ after.returnData.data.toList = expected ∧
      memoryReadBytes after.memory 0 32 = after.returnData ∧ e.gas - after.gas ≤ 76652 := by
  obtain ⟨child, after, inv, _, _, _, _, ret, paid, _, cost⟩ := warm_trace p output requested gas
  rw [decision, decision_verify _ _ _ _ hp hm hs size] at ret
  obtain ⟨st,data,copy⟩ := ret
  change e.gas + 23 - (after.gas - 13) ≤ 76688 at cost
  exact ⟨child, after, inv, st, data, copy, by omega⟩

end Comparison.Eth.Harness
