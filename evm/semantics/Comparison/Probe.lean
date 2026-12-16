module

public import Comparison.CallerMeter

/-! The compiled metering window of `LeanSphincsTest.run`, starting at the
first GAS rather than at STATICCALL. The two MLOADs and the call itself use
already allocated memory. The stack retains the caller's continuation. -/

@[expose] public section
namespace Comparison.Eth.Harness
open leanSphincs leanSphincs.Evm Nested Probe
open EthLib.Base (U256 toAddressMasked)
open EthLib.Execution.Evm (accountCode loadWord memoryReadBytes runFrame step_decreases GasMeter)

/-- Entry at the first probe. `cd` points to the length word of the Solidity
`bytes` object. Its allocated extent also covers the output word at zero. -/
structure EntryFor (pr : Bridge.Program) (start : Nat) (c : Input) (cd aw cont : U256)
    (rest : List U256) (e : Frame) : Prop where
  running : e.running = true
  pc : e.pc = start
  region : Region e.code start gasWindow
  stack : e.stack.val = cd :: 0 :: 32 :: cont :: aw :: rest
  space : rest.length + 8 ≤ 1024
  gas : callGas pr + 25 ≤ e.gas
  fits : e.gas < 2^256
  warm : toAddressMasked aw ∈ e.substate.accessedAddresses
  code : accountCode e (toAddressMasked aw) = .ok (rawFor pr)
  depth : e.message.depth < 1024
  plain : ∀ p, e.message.txEnv.precompiles (toAddressMasked aw) = some p →
    EthLib.Execution.Evm.Precompiles.isPrecompile .dencun p.toU256.toNat = false
  allocated : cd.toNat + 32 + c.data.length ≤ e.memory.size
  noWrap : cd.toNat + 32 + c.data.length < 2^256
  length : (word (memoryReadBytes e.memory cd.toNat 32).data.toList).toNat = c.data.length
  data : memoryReadBytes e.memory (cd.toNat + 32) c.data.length = ⟨c.data.toArray⟩
  value : c.value = 0

abbrev Entry := EntryFor .solidity gasWindowPC

/-- The charge is tied to the grant and refund in the actual child execution,
not merely to an upper bound on the cost of a separate local run. -/
def Receipt (pr : Bridge.Program) (c : Input) (cd aw cont : U256) (rest : List U256)
    (e f : Frame) (used : Nat) : Prop :=
  ∃ (call child after : Frame) (gw is : U256),
    let st := cont :: BitVec.ofNat 256 (e.gas - 2) :: rest
    Trace e (gasWindow.take 9) call ∧ call.gas = e.gas - 25 ∧ gw.toNat = call.gas ∧
    PoisedFor pr c gw aw (cd + 32) is 0 32 st call ∧
    budget pr ≤ grant call gw (cd + 32) is 0 32 ∧
    Invocation pr c gw aw (cd + 32) is 0 32 st call child after ∧
    Returned (decision pr c) st call after ∧ Trace after afterCall f ∧
    used = 136 + (grant call gw (cd + 32) is 0 32 - child.gas)

private theorem loaded {m : ByteArray} {i : Nat} (fit : i + 32 ≤ m.size) :
    loadWord (memoryReadBytes m i 32) 0 32 = word (memoryReadBytes m i 32).data.toList := by
  have len : (memoryReadBytes m i 32).data.toList.length = 32 := by
    simp [memoryReadBytes]
    omega
  rw [loadWord, bufferRead_eq, slice_eq_take _ _ _ (by omega), List.drop_zero,
    List.take_of_length_le len.le, ofBE_eq]
  rfl

variable {pr : Bridge.Program} {start : Nat} {c : Input} {cd aw cont : U256} {rest : List U256} {e : Frame}

/-- Derive every call operand, in particular the forwarded gas request and
input range, from the compiled prefix and the `bytes` object in memory. -/
private theorem setup (p : EntryFor pr start c cd aw cont rest e) :
    ∃ (call : Frame) (gw is : U256), Trace e (gasWindow.take 9) call ∧
      call.gas = e.gas - 25 ∧ call.code = e.code ∧ call.pc = start + 9 ∧
      32 ≤ call.memory.size ∧ gw.toNat = call.gas ∧
      PoisedFor pr c gw aw (cd + 32) is 0 32 (cont :: BitVec.ofNat 256 (e.gas - 2) :: rest) call := by
  have allocated := p.allocated
  have fit : cd.toNat + 32 ≤ e.memory.size := by omega
  have limit := p.noWrap
  have offset : (cd + 32).toNat = cd.toNat + 32 := by
    rw [BitVec.toNat_add, show (32 : U256).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  have bytes : Region e.code e.pc ((gasWindow.take 9) ++ 0xfa :: afterCall) := by
    rw [p.pc]; exact p.region
  have gas := p.gas
  have buffer := margin pr
  have fits := p.fits
  have block := prepare (aw := aw) (cont := cont) (g := e.gas) (by omega) p.space fit
  rw [loaded fit] at block
  obtain ⟨_, trace⟩ := block.run p.running bytes.split.1 p.stack
  refine ⟨_, BitVec.ofNat 256 (e.gas - 25), word (memoryReadBytes e.memory cd.toNat 32).data.toList,
    trace, rfl, rfl, ?_, ?_, ?_, p.running, bytes.split.2.head, rfl, p.warm, p.code, p.depth,
    p.plain, ?_, ?_, p.value, ?_⟩
  · exact congrArg (· + 9) p.pc
  · exact (show 32 ≤ e.memory.size by omega)
  · exact Nat.mod_eq_of_lt (show e.gas - 25 < 2^256 by omega)
  · rw [offset, p.length]; exact allocated
  · rw [offset, p.length]; exact p.data
  · have input : (cd + 32).toNat + (word (memoryReadBytes e.memory cd.toNat 32).data.toList).toNat ≤
        e.memory.size := by rw [offset, p.length]; exact allocated
    change 100 + (growth e (cd + 32) (word (memoryReadBytes e.memory cd.toNat 32).data.toList)
      0 32).cost ≤ e.gas - 25
    rw [no_growth input (show 32 ≤ e.memory.size by omega)]
    exact (show 100 + 0 ≤ e.gas - 25 by omega)

private theorem returned_stack {result : Option Bool} {after : Frame}
    (ret : Returned result rest e after) (output : 32 ≤ e.memory.size) :
    after.stack.val = after.stack.val.headD 0 :: rest ∧ 32 ≤ after.memory.size := by
  cases result with
  | none =>
    obtain ⟨st, _, memory⟩ := ret
    rw [st, memory]
    exact ⟨rfl, output⟩
  | some v =>
    obtain ⟨st, data, copy⟩ := ret
    have len : (memoryReadBytes after.memory 0 32).data.toList.length = 32 := by
      rw [copy, data]; simp [answer, length_bytes]
    simp [memoryReadBytes] at len
    rw [st]
    exact ⟨rfl, by omega⟩

private theorem finish_call {after : Frame} {first : U256} {result : Option Bool}
    (ret : Returned result (cont :: first :: rest) e after) (output : 32 ≤ e.memory.size)
    (running : after.running = true) (code : Region after.code after.pc afterCall)
    (space : rest.length + 8 ≤ 1024) (gas : 13 ≤ after.gas) :
    ∃ f : Frame, Trace after afterCall f ∧ f.running = true ∧ f.code = after.code ∧
      f.pc = after.pc + 5 ∧ f.gas = after.gas - 13 ∧
      f.stack.val = BitVec.ofNat 256 (after.gas - 13) :: first :: cont ::
        (if result = some true then 1 else 0) :: rest := by
  obtain ⟨st, allocated⟩ := returned_stack ret output
  have block := finish (flag := after.stack.val.headD 0) (cont := cont) (first := first)
    gas space allocated
  rw [loaded (i := 0) allocated, BitVec.and_comm, caller_bit ret] at block
  obtain ⟨_, trace⟩ := block.run running code st
  exact ⟨_, trace, running, rfl, rfl, rfl, rfl⟩

/-- Execute all fifteen bytes, from the first GAS through the second GAS.
Both readings are the actual words on the stack. Neither wraps, and their
ordinary unsigned difference is bounded for all three verifier outcomes. -/
theorem probe (p : EntryFor pr start c cd aw cont rest e) :
    ∃ (f : Frame) (first second : U256) (used : Nat), Trace e gasWindow f ∧
      f.running = true ∧ f.code = e.code ∧ f.pc = start + gasWindow.length ∧
      f.stack.val = second :: first :: cont :: (if decision pr c = some true then 1 else 0) :: rest ∧
      first.toNat = e.gas - 2 ∧ second.toNat = f.gas ∧ second.toNat ≤ first.toNat ∧
      first.toNat - second.toNat = used ∧ used ≤ budget pr + 136 ∧ 6 ≤ f.gas ∧
      Receipt pr c cd aw cont rest e f used := by
  obtain ⟨call, gw, is, pre, left, code, pc, output, requested, poised⟩ := setup p
  have gas := p.gas
  have enough : callGas pr ≤ call.gas := by omega
  obtain ⟨child, after, inv, mid, running, same, next, ret, paid, exactCost, cost⟩ :=
    warm_trace poised output requested enough
  have bytes : Region after.code after.pc afterCall := by
    rw [same, code, next, pc]
    have r : Region e.code start ((gasWindow.take 9) ++ 0xfa :: afterCall) := p.region
    exact r.split.2.tail
  obtain ⟨f, post, live, finalCode, finalPC, remaining, stack⟩ :=
    finish_call ret output running bytes p.space (by omega)
  have trace : Trace e gasWindow f := (pre.append mid).append post
  have fits := p.fits
  have le := mid.gas_le
  have first : (BitVec.ofNat 256 (e.gas - 2)).toNat = e.gas - 2 :=
    Nat.mod_eq_of_lt (by omega)
  have second : (BitVec.ofNat 256 (after.gas - 13)).toNat = f.gas :=
    (Nat.mod_eq_of_lt (show after.gas - 13 < 2^256 by omega)).trans remaining.symm
  refine ⟨f, _, _, _, trace, live, finalCode.trans (same.trans code), ?_, stack, first, second,
    by omega, rfl, by omega, by omega, call, child, after, gw, is, pre, left, requested, poised,
    enough_grant poised.input output requested enough, inv, ret, post, by omega⟩
  rw [finalPC, next, pc]
  rfl

end Comparison.Eth.Harness

/-- info: 'Comparison.Eth.Harness.probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Harness.probe
