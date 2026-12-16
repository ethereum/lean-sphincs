module

public import Comparison.EthHelpers
public import Comparison.JumpDest

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (markJumpDestsFrom nextOpcode validJumpDestinations isValidJumpDest
  jumpStep jumpiStep)
open EthLib.Base (byteAtOrZero)

/-! ## The scan of jump destinations

The scan walks the opcodes of the code from 0. On the bytes of the image of well-formed blocks,
each step of the walk goes past one `Op.encode`, so it reaches the start of every block; a block
that starts with JUMPDEST gets its flag. -/

/-- The code of bytes, as a byte array. -/
abbrev arr (bs : Bytes) : ByteArray := ⟨bs.toArray⟩

namespace Scan

/-- The data that PUSHn skips, read from `Op.decode` as `nextOpcode` does. -/
def skip (b : UInt8) : Nat :=
  match EthLib.Execution.Evm.Op.decode b with
  | some (.push n) => n.val
  | _ => 0

theorem next_eq (code : ByteArray) (pc : Nat) :
    nextOpcode code pc = pc + skip (byteAtOrZero code pc) + 1 := by
  unfold nextOpcode skip
  split <;> rename_i h
  · simp only [h]
  · split
    · rename_i n h'; exact absurd h' (h n)
    · rfl

theorem skip_eq : ∀ t, t < 256 → skip (UInt8.ofNat t) = (⟨t, 0⟩ : Op).width := by
  decide +kernel

/-- From `pc`, enough fuel to reach the end of the code sets the flag of `i`. -/
def Sets (code : ByteArray) (pc i : Nat) : Prop :=
  ∀ fuel, code.size - pc ≤ fuel → ∀ flags : Vector Bool code.size,
    (markJumpDestsFrom code fuel pc flags).toArray.getD i false = true

theorem mono (code : ByteArray) (i : Nat) : ∀ (fuel pc : Nat) (flags : Vector Bool code.size),
    flags.toArray.getD i false = true →
      (markJumpDestsFrom code fuel pc flags).toArray.getD i false = true
  | 0, _, _, h => h
  | fuel + 1, pc, flags, h => by
    rw [markJumpDestsFrom]
    split
    · apply mono
      split
      · rename_i lt _
        simp only [Array.getD_eq_getD_getElem?, Vector.toArray_set] at h ⊢
        rw [Array.getElem?_set]
        split
        · simp_all
        · exact h
      · exact h
    · exact h

theorem hit {code : ByteArray} {pc : Nat} (lt : pc < code.size)
    (byte : code[pc] = EthLib.Execution.Evm.JUMPDEST) : Sets code pc pc := by
  intro fuel hf flags
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [markJumpDestsFrom]
  simp only [lt, ↓reduceDIte, byte, ↓reduceIte]
  apply mono
  simp [Array.getD_eq_getD_getElem?, lt]

theorem pass {code : ByteArray} {pc i : Nat} (lt : pc < code.size)
    (h : Sets code (nextOpcode code pc) i) : Sets code pc i := by
  intro fuel hf flags
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [markJumpDestsFrom]
  simp only [lt, ↓reduceDIte]
  exact h f (by rw [next_eq]; omega) _

variable {bs : Bytes}

theorem op {o : Op} {pc i : Nat} (ht : o.tag < 256) (hat : At bs pc o.encode)
    (h : Sets (arr bs) (pc + o.encode.length) i) : Sets (arr bs) pc i := by
  obtain ⟨lt, byte⟩ := read_tag (a := arr bs) rfl hat
  apply pass lt
  have len : o.encode.length = o.width + 1 := by simp [Op.encode, be, Nat.add_comm]
  have w : o.width = (⟨o.tag, 0⟩ : Op).width := rfl
  rw [next_eq, byteAtOrZero]
  simp only [lt, ↓reduceDIte, byte]
  rw [skip_eq _ ht, ← w]
  rwa [len, ← Nat.add_assoc] at h

end Scan

open Scan in
/-- In the code of well-formed blocks, a destination is a valid jump destination in EthLib. -/
theorem valid_dest_of {xs : List Segment} {bs : Bytes} {n : Nat} (enc : Encodes xs bs)
    (h : Dest (assemble xs) n) : isValidJumpDest (validJumpDestinations (arr bs)) n = true := by
  have sets := Bridge.scan enc h (fun pc => Sets (arr bs) pc n)
    (fun lt byte => hit lt byte) (fun ht loc _ => op ht loc)
  exact sets (arr bs).size (Nat.sub_le _ _) (Vector.replicate (arr bs).size false)

variable {pr : Bridge.Program}

open Scan in
/-- A checked destination is a valid jump destination of the code in EthLib. -/
theorem valid_dest {n : Nat} (h : pr.dest n) :
    isValidJumpDest (validJumpDestinations (rawFor pr)) n = true := by
  have sets := pr.scan h (fun pc => Sets (rawFor pr) pc n)
    (fun lt byte => hit lt byte) (fun ht loc _ => op ht loc)
  exact sets (rawFor pr).size (Nat.sub_le _ _) (Vector.replicate (rawFor pr).size false)

/-- The frame after a jump to `pc`, which pays `cost` and leaves `xs` on the stack. -/
def jumped (e : Frame) (xs : List Wd) (hx : xs.length ≤ EthLib.Execution.Evm.STACK_LIMIT)
    (cost pc : Nat) : Frame :=
  { e with stack := ⟨xs, hx⟩, gas := e.gas - cost, pc := pc }

theorem jumped_rep {c : Input} {cap pc g cost : Nat} {xs : List Wd} {m : Mem} {e : Frame}
    {hx : xs.length ≤ EthLib.Execution.Evm.STACK_LIMIT} {ys : List Wd} (q : Nat)
    (rep : RepFor pr c cap pc ys m g e) (hg : cost ≤ g) :
    RepFor pr c cap q xs m (g - cost) (jumped e xs hx cost q) where
  running := rep.running
  error := rep.error
  code := rep.code
  flags := rep.flags
  data := rep.data
  value := rep.value
  pos := rfl
  stack := rfl
  reads := rep.reads
  aligned := rep.aligned
  bound := rep.bound
  paid := by
    have p := rep.paid
    have cr := rep.credit
    simp only [jumped]
    omega

theorem jump : JumpAt pr (modelFor pr) := by
  intro c cap pc g d xs m e at_pc dest hg rep
  have hl := rep.stack ▸ e.stack.property
  have hs : e.stack = ⟨d :: xs, hl⟩ := Subtype.ext rep.stack
  have cr := rep.credit
  have exec : jumpStep e = .ok (jumped e xs (by simp at hl; omega) 8 d.toNat) := by
    have v := valid_dest dest
    rw [← rep.flags] at v
    simp only [jumpStep, EthLib.Execution.Evm.popWord, hs, EthLib.Execution.Evm.Stack.pop,
      EthLib.Execution.Evm.chargeGas, EthLib.Execution.Evm.GasMeter.charge,
      EthLib.Execution.Evm.GasCosts.OPCODE_JUMP, EthLib.Execution.Evm.GasCosts.MID,
      bind, Except.bind, pure, Except.pure]
    simp [show ¬ e.gas < 8 by omega, v, jumped]
  exact ⟨_, ⟨rep.running, dispatch rep.code rep.pos at_pc rfl rfl exec, ⟨rfl, rfl, rfl, rfl⟩⟩,
    jumped_rep _ rep hg⟩

theorem branch : BranchAt pr (modelFor pr) := by
  intro c cap pc g d v xs m e at_pc dest hg rep
  have hl := rep.stack ▸ e.stack.property
  have hs : e.stack = ⟨d :: v :: xs, hl⟩ := Subtype.ext rep.stack
  have cr := rep.credit
  have exec : jumpiStep e = .ok (jumped e xs (by simp at hl; omega) 10
      (if v = 0 then pc + 1 else d.toNat)) := by
    simp only [jumpiStep, EthLib.Execution.Evm.popWord, hs, EthLib.Execution.Evm.Stack.pop,
      EthLib.Execution.Evm.chargeGas, EthLib.Execution.Evm.GasMeter.charge,
      EthLib.Execution.Evm.GasCosts.OPCODE_JUMPI, EthLib.Execution.Evm.GasCosts.HIGH,
      bind, Except.bind, pure, Except.pure]
    by_cases hv : v = 0
    · simp [show ¬ e.gas < 10 by omega, hv, jumped, EthLib.Execution.Evm.advance, rep.pos]
    · have w := valid_dest (dest hv)
      rw [← rep.flags] at w
      have hv' : ¬ v = 0#256 := hv
      simp [show ¬ e.gas < 10 by omega, hv', w, jumped]
  exact ⟨_, ⟨rep.running, dispatch rep.code rep.pos at_pc rfl rfl exec, ⟨rfl, rfl, rfl, rfl⟩⟩,
    jumped_rep _ rep hg⟩

end Comparison.Eth
