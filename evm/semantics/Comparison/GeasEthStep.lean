module

public import Comparison.EthSound

/-! The four straight-line instructions used by Geas in addition to the Solidity subset. -/

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge

namespace Memory
open EthLib.Execution.Evm

private theorem mload_run {e : Frame} {cap credit : Nat} {x : Wd} {xs : List Wd}
    (hs : e.stack.val = x :: xs)
    (aligned : e.memory.size % 32 = 0) (bound : e.memory.size ≤ 32 * words cap)
    (paid : credit + memCost cap ≤ e.gas + memCost e.memory.size)
    (fits : x.toNat + 32 ≤ cap) (base : 3 ≤ credit) :
    ∃ k gas p, mloadStep e = .ok { e with
        stack := ⟨loadWord (memoryReadBytes (memoryExtend e.memory k) x.toNat 32) 0 32 :: xs, p⟩,
        gas := gas, pc := e.pc + 1, memory := memoryExtend e.memory k } ∧
      credit - 3 + memCost cap ≤ gas + memCost (e.memory.size + k) ∧
      (e.memory.size + k) % 32 = 0 ∧ e.memory.size + k ≤ 32 * words cap ∧
      x.toNat + 32 ≤ e.memory.size + k := by
  have hl : xs.length + 1 ≤ STACK_LIMIT := stack_drop (ys := [x]) hs
  have p : xs.length ≤ STACK_LIMIT := Nat.le_of_succ_le hl
  have np : xs.length ≠ STACK_LIMIT := Nat.ne_of_lt hl
  obtain ⟨k, gas, hc, h1, h2, h3, h4⟩ := charge_memory (e := { e with stack := ⟨xs, p⟩ })
    (A := x) (N := 32) aligned bound paid (.inr fits) base
  refine ⟨k, gas, hl, ?_, h1, h2, h3, h4.resolve_left (by decide)⟩
  simp only [mloadStep, popWord, stack_eq hs, Stack.pop, bind, Except.bind, pure, Except.pure,
    GasCosts.OPCODE_MLOAD_BASE, GasCosts.VERY_LOW, hc, pushWord, Stack.push, np, dite_false]
  rfl

private theorem mstore8_run {e : Frame} {cap credit : Nat} {x y : Wd} {xs : List Wd}
    (hs : e.stack.val = x :: y :: xs)
    (aligned : e.memory.size % 32 = 0) (bound : e.memory.size ≤ 32 * words cap)
    (paid : credit + memCost cap ≤ e.gas + memCost e.memory.size)
    (fits : x.toNat + 1 ≤ cap) (base : 3 ≤ credit) :
    ∃ k gas p, mstore8Step e = .ok { e with
        stack := ⟨xs, p⟩, gas := gas, pc := e.pc + 1,
        memory := memoryWrite (memoryExtend e.memory k) x.toNat ⟨#[UInt8.ofNat y.toNat]⟩ } ∧
      credit - 3 + memCost cap ≤ gas + memCost (e.memory.size + k) ∧
      (e.memory.size + k) % 32 = 0 ∧ e.memory.size + k ≤ 32 * words cap ∧
      x.toNat + 1 ≤ e.memory.size + k := by
  have p : xs.length ≤ STACK_LIMIT := by
    have := stack_drop (ys := [x, y]) hs
    omega
  obtain ⟨k, gas, hc, h1, h2, h3, h4⟩ := charge_memory (e := { e with stack := ⟨xs, p⟩ })
    (A := x) (N := 1) aligned bound paid (.inr fits) base
  refine ⟨k, gas, p, ?_, h1, h2, h3, h4.resolve_left (by decide)⟩
  simp only [mstore8Step, popWord, stack_eq hs, Stack.pop, bind, Except.bind, pure, Except.pure,
    GasCosts.OPCODE_MSTORE8_BASE, GasCosts.VERY_LOW, hc]
  rfl

private theorem read_word {m : Mem} {buf : ByteArray} {a : Nat} (h : Reads m buf)
    (fits : a + 32 ≤ buf.size) : loadWord (memoryReadBytes buf a 32) 0 32 = word (m a 32) := by
  have size : (m a 32).length = 32 := by rw [h, length_slice]
  rw [loadWord, bufferRead_eq, Reads.readBytes h (.inr fits), ofBE_eq,
    slice_eq_take _ _ _ (by omega), List.drop_zero, List.take_of_length_le size.le]
  rfl

end Memory

open Memory
open EthLib.Execution.Evm (memoryExtend memoryWrite binaryOp bitwiseXor readFrame mloadStep mstore8Step)

private theorem xor_extra (imm : Nat) : Extra (modelFor .geas) ⟨24, imm⟩ := by
  intro c cap pc g s t e _ atpc _ hstep _ hcost rep
  obtain ⟨stk, m, cost, top⟩ := s
  rcases stk with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [Geas.straight, step] at hstep
  subst t
  dsimp only at hcost rep ⊢
  have cr := rep.credit
  obtain ⟨f, run, tick⟩ := binaryOp_tick (cost := 3) (F := bitwiseXor) rep.stack (by omega)
  refine ⟨f, ⟨rep.running, dispatch (op := .xor) (run := binaryOp 3 bitwiseXor)
    rep.code rep.pos atpc rfl rfl run, tick.toIsolated⟩, ?_⟩
  rw [← Nat.sub_sub]
  exact tick.rep rep (by omega)

private theorem pc_extra (imm : Nat) : Extra (modelFor .geas) ⟨88, imm⟩ := by
  intro c cap pc g s t e ann atpc depth hstep _ hcost rep
  have pos : imm = pc := ann rfl
  subst imm
  cases hstep
  dsimp only at hcost ⊢
  have cr := rep.credit
  obtain ⟨f, run, tick⟩ := readFrame_tick (cost := 2) (V := fun e => BitVec.ofNat 256 e.pc)
    (e := e) (by rw [rep.stack]; exact depth) (by omega)
  refine ⟨f, ⟨rep.running, dispatch (op := .pc) (run := readFrame 2 fun e => BitVec.ofNat 256 e.pc)
    rep.code rep.pos atpc rfl rfl run, tick.toIsolated⟩, ?_⟩
  dsimp only at tick
  rw [rep.pos, rep.stack] at tick
  rw [← Nat.sub_sub]
  exact tick.rep rep (by omega)

private theorem mload_extra (imm : Nat) : Extra (modelFor .geas) ⟨81, imm⟩ := by
  intro c cap pc g s t e _ atpc _ hstep htop hcost rep
  obtain ⟨stk, m, cost, top⟩ := s
  rcases stk with _ | ⟨x, xs⟩ <;> simp [Geas.straight, step] at hstep
  subst t
  dsimp only at hcost rep ⊢
  have fits : x.toNat + 32 ≤ cap := (touch_fits htop).resolve_left (by decide)
  obtain ⟨k, gas, p, run, paid, aligned, bound, fits'⟩ := mload_run rep.stack rep.aligned
    rep.bound rep.paid fits (by omega)
  have hb : x.toNat + 32 ≤ (memoryExtend e.memory k).size := by rwa [size_extend]
  refine ⟨_, ⟨rep.running, dispatch (op := .mload) (run := mloadStep) rep.code rep.pos
    atpc rfl rfl run, ⟨rfl, rfl, rfl, rfl⟩⟩, rep_update rep ?_ (Reads.extend rep.reads k) ?_ ?_ ?_⟩
  · exact congrArg (· :: xs) (read_word (Reads.extend rep.reads k) hb)
  · rwa [size_extend]
  · rwa [size_extend]
  · rwa [size_extend, ← Nat.sub_sub]

private theorem mstore8_extra (imm : Nat) : Extra (modelFor .geas) ⟨83, imm⟩ := by
  intro c cap pc g s t e _ atpc _ hstep htop hcost rep
  obtain ⟨stk, m, cost, top⟩ := s
  rcases stk with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [Geas.straight, step] at hstep
  subst t
  dsimp only at hcost rep ⊢
  have fits : x.toNat + 1 ≤ cap := (touch_fits htop).resolve_left (by decide)
  obtain ⟨k, gas, p, run, paid, aligned, bound, fits'⟩ := mstore8_run rep.stack rep.aligned
    rep.bound rep.paid fits (by omega)
  have hb : 1 = 0 ∨ x.toNat + 1 ≤ (memoryExtend e.memory k).size := by
    rw [size_extend]; exact .inr fits'
  have hs := size_write (v := ⟨#[UInt8.ofNat y.toNat]⟩) hb
  refine ⟨_, ⟨rep.running, dispatch (op := .mstore8) (run := mstore8Step) rep.code rep.pos
    atpc rfl rfl run, ⟨rfl, rfl, rfl, rfl⟩⟩, rep_update rep rfl (Reads.write (Reads.extend rep.reads k)
      (d := [UInt8.ofNat y.toNat]) rfl rfl hb) ?_ ?_ ?_⟩
  · rwa [hs, size_extend]
  · rwa [hs, size_extend]
  · rwa [hs, size_extend, ← Nat.sub_sub]

theorem geas_extra (o : Op) (h : o.tag ∈ [24, 81, 83, 88]) : Extra (modelFor .geas) o := by
  obtain ⟨tag, imm⟩ := o
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact xor_extra imm
  · exact mload_extra imm
  · exact mstore8_extra imm
  · exact pc_extra imm

end Comparison.Eth
