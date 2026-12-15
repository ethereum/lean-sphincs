module

public import Comparison.NestedStep

/-! The straight-line pieces of the compiled gas probe. Each byte is checked by
EthLib's decoder and `step`; only PC, gas and stack change in these pieces. -/

@[expose] public section
namespace Comparison.Eth.Harness.Probe
open EthLib.Base (U256)
open EthLib.Execution.Evm
open Nested (F)

/-- The effect of one byte on any frame with this memory, gas and stack. -/
def One (m : ByteArray) (byte : UInt8) (g : Nat) (xs : List U256) (left : Nat)
    (ys : List U256) : Prop :=
  ∀ {e : F}, e.code[e.pc]? = some byte → e.memory = m → e.gas = g → e.stack.val = xs →
    ∃ h, step .dencun e = .ok (.next { e with pc := e.pc + 1, gas := left, stack := ⟨ys, h⟩ })

/-- A sequence of ordinary instructions, indexed by the actual gas and stack at both ends. -/
inductive Block (m : ByteArray) : List UInt8 → Nat → List U256 → Nat → List U256 → Prop where
  | nil {g xs} : Block m [] g xs g xs
  | cons {byte bs g xs g' ys left zs} : One m byte g xs g' ys → Block m bs g' ys left zs →
      Block m (byte :: bs) g xs left zs

private theorem dispatch {e f : F} {byte : UInt8} (op : Op) (run : F → Except EvmError F)
    (fetch : e.code[e.pc]? = some byte) (decode : Op.ofByte .dencun byte = some op)
    (instr : instruction .dencun op = some run) (exec : run e = .ok f) :
    step .dencun e = .ok (.next f) := by
  obtain ⟨h, hb⟩ := getElem?_eq_some_iff.mp fetch
  unfold step stepWith
  simp only [dite_eq_left h, hb, decode, instr, exec]
  rfl

private theorem charge {e : F} {k : Nat} (h : k ≤ e.gas) :
    chargeGas e k = .ok { e with gas := e.gas - k } := by
  simp only [chargeGas, GasMeter.charge, bind, Except.bind, pure, Except.pure,
    Nat.not_lt.mpr h, ite_false]

private theorem push {e : F} {x : U256} (h : e.stack.val.length < STACK_LIMIT) :
    pushWord e x = .ok { e with stack := ⟨x :: e.stack.val, Nat.succ_le_of_lt h⟩ } := by
  unfold pushWord Stack.push
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  rfl

variable {m : ByteArray} {g : Nat} {xs : List U256} {x y : U256} {byte : UInt8}

private theorem gas (hg : 2 ≤ g) (hs : xs.length < STACK_LIMIT) :
    One m 0x5a g xs (g - 2) (BitVec.ofNat 256 (g - 2) :: xs) := by
  intro e fetch _ he st
  subst g xs
  refine ⟨Nat.succ_le_of_lt hs, dispatch .gas
    (readFrame 2 fun f => BitVec.ofNat 256 f.gas) fetch rfl rfl ?_⟩
  unfold readFrame
  rw [charge hg, show ∀ f : F, (Except.ok f : Except EvmError F) = pure f from fun _ => rfl,
    pure_bind, push (e := { e with gas := e.gas - 2 }) hs]
  rfl

private theorem push0 (hg : 2 ≤ g) (hs : xs.length < STACK_LIMIT) :
    One m 0x5f g xs (g - 2) (0 :: xs) := by
  intro e fetch _ he st
  subst g xs
  refine ⟨Nat.succ_le_of_lt hs, dispatch (.push 0) (pushN 0) fetch rfl rfl ?_⟩
  have zero : pushData e.code e.pc 0 = 0 := by
    unfold pushData bufferRead bufferBytes
    have cut : e.code.extract (e.pc + 1) (min (e.pc + 1 + 0) e.code.size) = .empty := by
      ext1
      simp only [ByteArray.data_extract, ByteArray.data_empty, Array.extract_eq_empty_iff]
      omega
    rw [cut, ite_self]
    rfl
  unfold pushN
  rw [show (if (0 : Fin 33).val = 0 then GasCosts.OPCODE_PUSH0 else GasCosts.OPCODE_PUSH) = 2
      from rfl, charge hg,
    show ∀ f : F, (Except.ok f : Except EvmError F) = pure f from fun _ => rfl,
    pure_bind, push (e := { e with gas := e.gas - 2 }) hs]
  dsimp only
  rw [show (0 : Fin 33).val = 0 from rfl, zero]
  rfl

theorem dup (n : Fin 16) (decode : Op.ofByte .dencun byte = some (.dup n))
    (hg : 3 ≤ g) (hs : xs.length < STACK_LIMIT) (hv : xs[n.val]? = some x) :
    One m byte g xs (g - 3) (x :: xs) := by
  intro e fetch _ he st
  subst g xs
  refine ⟨Nat.succ_le_of_lt hs, dispatch (.dup n) (dupN n) fetch decode rfl ?_⟩
  unfold dupN
  rw [show GasCosts.OPCODE_DUP = 3 from rfl, charge hg,
    show ∀ f : F, (Except.ok f : Except EvmError F) = pure f from fun _ => rfl, pure_bind]
  simp only [hv]
  rw [push (e := { e with gas := e.gas - 3 }) hs]
  rfl

private theorem swap (n : Fin 16) (decode : Op.ofByte .dencun byte = some (.swap n))
    (hg : 3 ≤ g) (hv : xs[n.val]? = some y) :
    One m byte g (x :: xs) (g - 3) (y :: xs.set n.val x) := by
  intro e fetch _ he st
  subst g
  have hl := e.stack.property
  rw [st] at hl
  refine ⟨by simpa using hl, dispatch (.swap n) (swapN n) fetch decode rfl ?_⟩
  unfold swapN
  rw [show GasCosts.OPCODE_SWAP = 3 from rfl, charge hg,
    show ∀ f : F, (Except.ok f : Except EvmError F) = pure f from fun _ => rfl, pure_bind]
  rcases e with ⟨_, ⟨stk, _⟩⟩
  dsimp only at st
  subst st
  simp only [hv]
  rfl

theorem binary (op : Op) (f : U256 → U256 → U256)
    (decode : Op.ofByte .dencun byte = some op)
    (instr : instruction (Meter := Nat) .dencun op = some (binaryOp 3 f)) (hg : 3 ≤ g) :
    One m byte g (x :: y :: xs) (g - 3) (f x y :: xs) := by
  intro e fetch _ he st
  subst g
  have hl := e.stack.property
  rw [st] at hl
  simp only [List.length_cons] at hl
  refine ⟨by simp only [List.length_cons]; omega, dispatch op (binaryOp 3 f) fetch decode instr ?_⟩
  have hst : e.stack = ⟨x :: y :: xs, hl⟩ := Subtype.ext st
  simp only [binaryOp, popWord, hst, Stack.pop, bind, Except.bind, pure, Except.pure,
    chargeGas, GasMeter.charge, Nat.not_lt.mpr hg, ite_false, pushWord, Stack.push,
    show xs.length ≠ STACK_LIMIT by omega, dite_false]
  rfl

private theorem free_load (fit : x.toNat + 32 ≤ m.size) :
    extendMemory m.size [(x, 32)] = ⟨0, 0⟩ := by
  have le : ceil32 (x.toNat + (32 : U256).toNat) ≤ ceil32 m.size := by
    change ceil32 (x.toNat + 32) ≤ _
    unfold ceil32 WORD_BYTES
    split <;> split <;> omega
  simp only [extendMemory, le, ite_true]
  split <;> rfl

private theorem pay_load {e : F} (hg : 3 ≤ e.gas) (fit : x.toNat + 32 ≤ e.memory.size) :
    chargeGasAndMemory e GasCosts.OPCODE_MLOAD_BASE [(x, 32)] =
      .ok { e with gas := e.gas - 3 } := by
  unfold chargeGasAndMemory
  rw [free_load fit]
  dsimp only
  rw [show GasCosts.OPCODE_MLOAD_BASE + 0 = 3 from rfl, charge hg]
  rfl

private theorem mload (hg : 3 ≤ g) (fit : x.toNat + 32 ≤ m.size) :
    One m 0x51 g (x :: xs) (g - 3) (loadWord (memoryReadBytes m x.toNat 32) 0 32 :: xs) := by
  intro e fetch mem he st
  subst g m
  have hl := e.stack.property
  rw [st, List.length_cons] at hl
  refine ⟨hl, dispatch .mload mloadStep fetch rfl rfl ?_⟩
  let popped : F := { e with stack := ⟨xs, Nat.le_of_succ_le hl⟩ }
  have pop : popWord e = .ok (x, popped) := by
    have hst : e.stack = ⟨x :: xs, hl⟩ := Subtype.ext st
    unfold popWord
    rw [hst]
    rfl
  unfold mloadStep
  rw [pop, show ∀ p : U256 × F, (Except.ok p : Except EvmError (U256 × F)) = pure p
        from fun _ => rfl, pure_bind]
  dsimp only
  rw [pay_load (e := popped) hg fit,
    show ∀ f : F, (Except.ok f : Except EvmError F) = pure f from fun _ => rfl,
    pure_bind, push (e := { popped with gas := popped.gas - 3 }) hl]
  rfl

/-- GAS through the GAS that requests the call grant, inclusive. -/
theorem prepare {cd aw cont : U256} (hg : 25 ≤ g) (space : xs.length + 8 ≤ 1024)
    (fit : cd.toNat + 32 ≤ m.size) :
    Block m [0x5a, 0x94, 0x83, 0x82, 0x51, 0x92, 0x01, 0x90, 0x5a] g
      (cd :: 0 :: 32 :: cont :: aw :: xs) (g - 25)
      (BitVec.ofNat 256 (g - 25) :: aw :: (cd + 32) ::
        loadWord (memoryReadBytes m cd.toNat 32) 0 32 :: 0 :: 32 :: cont ::
        BitVec.ofNat 256 (g - 2) :: xs) := by
  refine .cons (gas (by omega) (by simp only [List.length_cons, STACK_LIMIT]; omega)) ?_
  refine .cons (swap (y := aw) 4 rfl (by omega) rfl) ?_
  refine .cons (dup (x := 32) 3 rfl (by omega)
    (by simp only [List.length_cons, List.length_set, STACK_LIMIT]; omega) rfl) ?_
  refine .cons (dup (x := cd) 2 rfl (by omega)
    (by simp only [List.length_cons, List.length_set, STACK_LIMIT]; omega) rfl) ?_
  refine .cons (mload (by omega) fit) ?_
  refine .cons (swap (y := cd) 2 rfl (by omega) rfl) ?_
  refine .cons (binary .add add rfl rfl (by omega)) ?_
  refine .cons (swap (y := aw) 0 rfl (by omega) rfl) ?_
  refine .cons (gas (by omega) (by simp [STACK_LIMIT]; omega)) ?_
  simp only [Nat.sub_sub]
  exact .nil

/-- PUSH0, MLOAD, AND, SWAP2, GAS. Even a failed call executes MLOAD. -/
theorem finish {flag cont first : U256} (hg : 13 ≤ g) (space : xs.length + 8 ≤ 1024)
    (fit : 32 ≤ m.size) :
    Block m [0x5f, 0x51, 0x16, 0x91, 0x5a] g (flag :: cont :: first :: xs) (g - 13)
      (BitVec.ofNat 256 (g - 13) :: first :: cont ::
        (loadWord (memoryReadBytes m 0 32) 0 32 &&& flag) :: xs) := by
  refine .cons (push0 (by omega) (by simp only [List.length_cons, STACK_LIMIT]; omega)) ?_
  refine .cons (mload (x := 0) (m := m) (by omega) fit) ?_
  refine .cons (binary .and bitwiseAnd rfl rfl (by omega)) ?_
  refine .cons (swap (y := first) 1 rfl (by omega) rfl) ?_
  refine .cons (gas (by omega) (by simp only [List.length_cons, List.length_set, STACK_LIMIT]; omega)) ?_
  simp only [Nat.sub_sub]
  exact .nil

end Comparison.Eth.Harness.Probe
