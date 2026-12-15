module

public import Comparison.Measured
public import Comparison.Nested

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

/-- The GAS immediately before STATICCALL requests the remaining gas. -/
theorem enough_grant {e : Frame} {gw io is : U256} (input : io.toNat + is.toNat ≤ e.memory.size)
    (output : 32 ≤ e.memory.size) (requested : gw.toNat = e.gas) (gas : 92481 ≤ e.gas) :
    90938 ≤ grant e gw io is 0 32 := by
  rw [grant, no_growth input output, requested, maxMessageCallGas]
  dsimp only
  omega

/-- Bound the difference between GAS readings using the gas field of the
*resumed caller*, including the gas returned by the verifier. -/
theorem resumed_cost {e child after : Frame} {a : Address} {gw io is : U256} {rest : List U256}
    (input : io.toNat + is.toNat ≤ e.memory.size) (output : 32 ≤ e.memory.size) (gas : 92481 ≤ e.gas)
    (unused : grant e gw io is 0 32 - 90938 ≤ child.gas)
    (resume : Resumed e a gw io is 0 32 rest child after) :
    13 ≤ after.gas ∧ e.gas + 23 - (after.gas - 13) ≤ 91074 := by
  have free := no_growth input output
  have afford := grant_le (gw := gw) (e := e) (io := io) (is := is) (oo := 0) (os := 32)
    (by rw [free]; exact Nat.le_trans (by decide : 100 + 0 ≤ 92481) gas)
  have paid := resume.gas
  rw [free] at afford paid
  exact measured gas afford unused paid 23 13 window.2.1 window.2.2.1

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

/-- End-to-end result at the harness's STATICCALL, for every input in caller
memory. The caller loop continues from `after`; both meter readings include
the exact constant charges of the compiled wrapper outside STATICCALL. -/
theorem warm_runtime {c : Input} {gw aw io is : U256} {rest : List U256} {e : Frame}
    (p : Poised c gw aw io is 0 32 rest e) (output : 32 ≤ e.memory.size)
    (requested : gw.toNat = e.gas) (gas : 92481 ≤ e.gas)
    {bound : Nat} (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ after : Frame, after.pc = e.pc + 1 ∧ Returned (evmResult c) rest e after ∧
      (13 ≤ after.gas ∧ e.gas + 23 - (after.gas - 13) ≤ 91074) ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) after b' := by
  have hg := enough_grant p.input output requested gas
  obtain ⟨_, bad, ok⟩ := evm_calldata c 90938 le_rfl
  cases h : evmResult c with
  | none =>
    have rev := bad.mpr h
    rw [← hashes_eq] at rev
    have price : 276 + memCost 950 ≤ 90938 := by decide
    obtain ⟨child, after, err, out, left, r, loop⟩ := loop_rejects p rev (price.trans hg) b
    have empty : child.output.size = 0 := by simpa using congrArg List.length out
    have paid := resumed_cost p.input output gas ((Nat.sub_le_sub_left price _).trans left) r
    refine ⟨after, r.pc, ⟨?_, ?_, ?_⟩, paid, loop⟩
    · rw [r.stack, err]; rfl
    · rw [r.returnData, out]
    · rw [r.memory, no_growth p.input output, write_empty empty]
      rfl
  | some v =>
    have run := (ok (answer v)).mpr (by rw [h]; rfl)
    rw [← hashes_eq] at run
    obtain ⟨child, after, err, out, left, r, loop⟩ := loop_returns p run hg b
    have size : child.output.size = 32 := by
      simpa [answer, length_bytes] using congrArg List.length out
    refine ⟨after, r.pc, ⟨?_, ?_, copied p.input output size r⟩,
      resumed_cost p.input output gas left r, loop⟩
    · rw [r.stack, err]; rfl
    · rw [r.returnData, out]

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

end Comparison.Eth.Harness
