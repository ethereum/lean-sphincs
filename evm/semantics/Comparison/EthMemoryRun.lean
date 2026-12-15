module

public import Comparison.EthMemoryGas

/-!
# The memory instructions of EthLib, run on a frame with enough gas

KECCAK256, CALLDATALOAD, CALLDATACOPY, MSTORE and RETURN, each on a frame whose stack holds
the operands and whose gas pays the price and the growth of memory within `cap`.
-/

@[expose] public section
namespace Comparison.Eth.Memory
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm

theorem stack_drop {e : Frame} {ys xs : List Wd} (hs : e.stack.val = ys ++ xs) :
    xs.length + ys.length ≤ STACK_LIMIT := by
  have := e.stack.property
  rw [hs, List.length_append] at this
  omega

theorem stack_eq {e : Frame} {xs : List Wd} (hs : e.stack.val = xs) :
    e.stack = ⟨xs, hs ▸ e.stack.property⟩ := Subtype.ext hs

theorem mstore_run {e : Frame} {cap credit : Nat} {x y : Wd} {xs : List Wd}
    (hs : e.stack.val = x :: y :: xs)
    (aligned : e.memory.size % 32 = 0) (bound : e.memory.size ≤ 32 * words cap)
    (paid : credit + memCost cap ≤ e.gas + memCost e.memory.size)
    (fits : x.toNat + 32 ≤ cap) (base : 3 ≤ credit) :
    ∃ k gas p, mstoreStep e = .ok { e with
        stack := ⟨xs, p⟩, gas := gas, pc := e.pc + 1,
        memory := memoryWrite (memoryExtend e.memory k) x.toNat (wordBytes y) } ∧
      credit - 3 + memCost cap ≤ gas + memCost (e.memory.size + k) ∧
      (e.memory.size + k) % 32 = 0 ∧ e.memory.size + k ≤ 32 * words cap ∧
      x.toNat + 32 ≤ e.memory.size + k := by
  have p : xs.length ≤ STACK_LIMIT := by
    have := stack_drop (ys := [x, y]) hs
    omega
  obtain ⟨k, gas, hc, h1, h2, h3, h4⟩ := charge_memory (e := { e with stack := ⟨xs, p⟩ })
    (A := x) (N := 32) aligned bound paid (.inr fits) base
  refine ⟨k, gas, p, ?_, h1, h2, h3, h4.resolve_left (by decide)⟩
  simp only [mstoreStep, popWord, stack_eq hs, Stack.pop, bind, Except.bind, pure, Except.pure,
    GasCosts.OPCODE_MSTORE_BASE, GasCosts.VERY_LOW, hc]
  rfl

theorem keccak_run {e : Frame} {cap credit : Nat} {x y : Wd} {xs : List Wd}
    (hs : e.stack.val = x :: y :: xs)
    (aligned : e.memory.size % 32 = 0) (bound : e.memory.size ≤ 32 * words cap)
    (paid : credit + memCost cap ≤ e.gas + memCost e.memory.size)
    (fits : y.toNat = 0 ∨ x.toNat + y.toNat ≤ cap) (base : 30 + 6 * words y.toNat ≤ credit) :
    ∃ k gas p, keccak256Step e = .ok { e with
        stack := ⟨keccak (memoryReadBytes (memoryExtend e.memory k) x.toNat y.toNat) :: xs, p⟩,
        gas := gas, pc := e.pc + 1, memory := memoryExtend e.memory k } ∧
      credit - (30 + 6 * words y.toNat) + memCost cap ≤ gas + memCost (e.memory.size + k) ∧
      (e.memory.size + k) % 32 = 0 ∧ e.memory.size + k ≤ 32 * words cap ∧
      (y.toNat = 0 ∨ x.toNat + y.toNat ≤ e.memory.size + k) := by
  have hl := stack_drop (ys := [x, y]) hs
  have p : xs.length ≤ STACK_LIMIT := by simp only [List.length_cons] at hl; omega
  have np : xs.length ≠ STACK_LIMIT := by simp only [List.length_cons] at hl; omega
  obtain ⟨k, gas, hc, h1, h2, h3, h4⟩ := charge_memory (e := { e with stack := ⟨xs, p⟩ })
    (A := x) (N := y) aligned bound paid fits base
  refine ⟨k, gas, by simp only [List.length_cons, STACK_LIMIT] at hl ⊢; omega,
    ?_, h1, h2, h3, h4⟩
  simp only [keccak256Step, keccak256Cost, GasCosts.OPCODE_KECCAK256_BASE,
    GasCosts.OPCODE_KECCAK256_PER_WORD, wordCount_eq, popWord, stack_eq hs, Stack.pop, bind,
    Except.bind, pure, Except.pure, hc, pushWord, Stack.push, np, dite_false]
  rfl

theorem calldatacopy_run {e : Frame} {cap credit : Nat} {x y n : Wd} {xs : List Wd}
    (hs : e.stack.val = x :: y :: n :: xs)
    (aligned : e.memory.size % 32 = 0) (bound : e.memory.size ≤ 32 * words cap)
    (paid : credit + memCost cap ≤ e.gas + memCost e.memory.size)
    (fits : n.toNat = 0 ∨ x.toNat + n.toNat ≤ cap) (base : 3 + 3 * words n.toNat ≤ credit) :
    ∃ k gas p, copyToMemory GasCosts.OPCODE_CALLDATACOPY_BASE e.message.data e = .ok { e with
        stack := ⟨xs, p⟩, gas := gas, pc := e.pc + 1,
        memory := memoryWrite (memoryExtend e.memory k) x.toNat
          (bufferBytes e.message.data y.toNat n.toNat) } ∧
      credit - (3 + 3 * words n.toNat) + memCost cap ≤ gas + memCost (e.memory.size + k) ∧
      (e.memory.size + k) % 32 = 0 ∧ e.memory.size + k ≤ 32 * words cap ∧
      (n.toNat = 0 ∨ x.toNat + n.toNat ≤ e.memory.size + k) := by
  have p : xs.length ≤ STACK_LIMIT := by
    have := stack_drop (ys := [x, y, n]) hs
    omega
  obtain ⟨k, gas, hc, h1, h2, h3, h4⟩ := charge_memory (e := { e with stack := ⟨xs, p⟩ })
    (A := x) (N := n) aligned bound paid fits base
  refine ⟨k, gas, p, ?_, h1, h2, h3, h4⟩
  simp only [copyToMemory, GasCosts.OPCODE_CALLDATACOPY_BASE, GasCosts.VERY_LOW,
    GasCosts.OPCODE_COPY_PER_WORD, wordCount_eq, popWord, stack_eq hs, Stack.pop, bind,
    Except.bind, pure, Except.pure, hc]
  rfl

theorem calldataload_run {e : Frame} {x : Wd} {xs : List Wd}
    (hs : e.stack.val = x :: xs) (gas : 3 ≤ e.gas) :
    ∃ p, calldataloadStep e = .ok { e with
        stack := ⟨loadWord e.message.data x.toNat 32 :: xs, p⟩,
        gas := e.gas - 3, pc := e.pc + 1 } := by
  have hl := stack_drop (ys := [x]) hs
  have p : xs.length ≤ STACK_LIMIT := by simp only [List.length_cons] at hl; omega
  have np : xs.length ≠ STACK_LIMIT := by simp only [List.length_cons] at hl; omega
  have ng : ¬ e.gas < 3 := by omega
  refine ⟨by simp only [List.length_cons, STACK_LIMIT] at hl ⊢; omega, ?_⟩
  simp only [calldataloadStep, GasCosts.OPCODE_CALLDATALOAD, GasCosts.VERY_LOW, popWord,
    stack_eq hs, Stack.pop, bind, Except.bind, pure, Except.pure, chargeGas, GasMeter.charge, ng,
    ite_false, pushWord, Stack.push, np, dite_false]
  rfl

theorem return_run {e : Frame} {cap credit : Nat} {x n : Wd} {xs : List Wd}
    (hs : e.stack.val = x :: n :: xs)
    (aligned : e.memory.size % 32 = 0) (bound : e.memory.size ≤ 32 * words cap)
    (paid : credit + memCost cap ≤ e.gas + memCost e.memory.size)
    (fits : n.toNat = 0 ∨ x.toNat + n.toNat ≤ cap) :
    ∃ k gas p, returnStep e = .ok { e with
        stack := ⟨xs, p⟩, gas := gas, memory := memoryExtend e.memory k, running := false,
        output := memoryReadBytes (memoryExtend e.memory k) x.toNat n.toNat } ∧
      (n.toNat = 0 ∨ x.toNat + n.toNat ≤ e.memory.size + k) ∧ credit ≤ gas := by
  have p : xs.length ≤ STACK_LIMIT := by
    have := stack_drop (ys := [x, n]) hs
    omega
  obtain ⟨k, gas, hc, hcost, -, hb, h4⟩ := charge_memory (e := { e with stack := ⟨xs, p⟩ })
    (A := x) (N := n) (base := 0) aligned bound paid fits (Nat.zero_le _)
  have hmem := memCost_mono (a := e.memory.size + k) (b := cap) (by
    dsimp only at hb
    unfold words at hb ⊢
    omega)
  dsimp only at hcost
  refine ⟨k, gas, p, ?_, h4, by omega⟩
  simp only [returnStep, haltWithOutput, popWord, stack_eq hs, Stack.pop, bind, Except.bind,
    pure, Except.pure, hc]

end Comparison.Eth.Memory
