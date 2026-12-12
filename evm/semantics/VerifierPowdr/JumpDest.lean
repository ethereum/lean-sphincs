module

public import VerifierPowdr.Model
public import Comparison.JumpDest

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics.EVM.Decode (validJumpDestFrom isValidJumpDest pushDataSize opcodeOf)

/-! ## The jumpdest walk of powdr

`isValidJumpDest code n` walks the opcodes of the code from 0 towards `n`. On the bytes of the
image of well-formed blocks each step of the walk goes past one `Op.encode`, so it lands on the
start of every block; at a block that starts with JUMPDEST it answers `true`. -/

namespace Walk

/-- The data that PUSHn hides, read from `opcodeOf` as `pushDataSize` does. -/
def skip (b : UInt8) : Nat :=
  match opcodeOf b with
  | some (.Push p) => p.width.val
  | _ => 0

theorem skip_eq : ∀ t, t < 256 → skip (UInt8.ofNat t) = (⟨t, 0⟩ : Op).width := by
  decide +kernel

/-- From `pc`, enough fuel to reach the end of the code finds `target`. -/
def Sets (code : ByteArray) (target pc : Nat) : Prop :=
  ∀ fuel, code.size + 1 - pc ≤ fuel → validJumpDestFrom code target pc fuel = true

theorem hit {code : ByteArray} {pc : Nat} (lt : pc < code.size) (byte : code[pc] = 0x5b) :
    Sets code pc pc := by
  intro fuel hf
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  simp [validJumpDestFrom, lt, byte]

theorem pass {code : ByteArray} {pc target : Nat} (lt : pc < code.size) (before : pc < target)
    (h : Sets code target (pc + 1 + pushDataSize code pc)) : Sets code target pc := by
  intro fuel hf
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have h1 : ¬ pc = target := by omega
  have h2 : ¬ (pc > target ∨ pc ≥ code.size) := by omega
  simp only [validJumpDestFrom, h1, h2, ↓reduceIte]
  exact h f (by omega)

variable {bs : Bytes}

theorem op {o : Op} {pc target : Nat} (ht : o.tag < 256) (hat : At bs pc o.encode)
    (le : pc + o.encode.length ≤ target)
    (h : Sets (ByteArray.mk bs.toArray) target (pc + o.encode.length)) :
    Sets (ByteArray.mk bs.toArray) target pc := by
  obtain ⟨lt, byte⟩ := read_tag (a := ByteArray.mk bs.toArray) rfl hat
  have len : o.encode.length = o.width + 1 := by simp [Op.encode, be, Nat.add_comm]
  apply pass lt (by omega)
  have w : o.width = (⟨o.tag, 0⟩ : Op).width := rfl
  have skip_at : pushDataSize (ByteArray.mk bs.toArray) pc = skip (UInt8.ofNat o.tag) := by
    unfold pushDataSize skip
    simp only [lt, ↓reduceDIte, byte]
    split <;> split <;> simp_all
  rw [skip_at, skip_eq _ ht, ← w]
  rwa [len, ← Nat.add_assoc, Nat.add_right_comm] at h

end Walk

open Walk in
/-- In the code of well-formed blocks, a destination is a valid jump destination of powdr. -/
theorem valid_dest_of {xs : List Segment} {bs : Bytes} {n : Nat} (enc : Encodes xs bs)
    (h : Dest (assemble xs) n) : isValidJumpDest (ByteArray.mk bs.toArray) n = true := by
  have sets := Bridge.scan enc h (Sets (ByteArray.mk bs.toArray) n)
    (fun lt byte => hit lt byte) (fun ht loc le => op ht loc le)
  exact sets _ (Nat.sub_le _ _)

/-- A destination of the image is a valid jump destination of the code in powdr. -/
theorem valid_dest {n : Nat} (h : Dest (assemble image) n) : isValidJumpDest raw n = true :=
  valid_dest_of runtime_encoded h

end Comparison.Pw
