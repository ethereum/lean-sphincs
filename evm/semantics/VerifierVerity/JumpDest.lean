import VerifierVerity.Model
import Comparison.JumpDest

/-! ## The jump destinations of EvmYulLean

`D_J` walks the opcodes of the code from 0, recording every JUMPDEST it meets. `parseInstr` is
total on bytes, so the walk only stops at the end of the code; on the image of well-formed blocks
each of its steps goes past one `Op.encode`, so it reaches the start of every block. -/

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256)
open EvmYul.EVM (D_J_aux parseInstr argOnNBytesOfInstr)

variable {prog : Bridge.Program}

namespace Scan

/-- Every byte below 256 parses, and the data it skips is the width of its `Op`. -/
theorem parse_width : ∀ t, t < 256 →
    (parseInstr (UInt8.ofNat t)).any (fun o => argOnNBytesOfInstr o == (⟨t, 0⟩ : Op).width) = true := by
  decide +kernel

theorem mono (c : ByteArray) (x : UInt256) : ∀ (fuel i : Nat) (r : Array UInt256),
    x ∈ r → x ∈ D_J_aux c fuel i r
  | 0, _, _, h => h
  | fuel + 1, i, r, h => by
    rw [D_J_aux]
    split
    · split
      · exact h
      · apply mono
        split
        · exact Array.mem_push_of_mem _ h
        · exact h
    · exact h

/-- From `pc`, enough fuel to reach the end of the code records `i`. -/
def Sets (c : ByteArray) (pc i : Nat) : Prop :=
  ∀ fuel, c.size - pc ≤ fuel → ∀ r, UInt256.ofNat i ∈ D_J_aux c fuel pc r

theorem hit {c : ByteArray} {pc : Nat} (lt : pc < c.size) (byte : c[pc] = 91) : Sets c pc pc := by
  intro fuel hf r
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [D_J_aux]
  simp only [lt, ↓reduceDIte, byte]
  exact mono _ _ _ _ _ (Array.mem_push_self ..)

theorem pass {c : ByteArray} {pc i : Nat} {o : EvmYul.Operation .EVM} (lt : pc < c.size)
    (ho : parseInstr c[pc] = some o) (h : Sets c (pc + 1 + argOnNBytesOfInstr o) i) :
    Sets c pc i := by
  intro fuel hf r
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [D_J_aux]
  simp only [lt, ↓reduceDIte, ho]
  exact h f (by omega) _

theorem op {bs : Bytes} {o : Op} {pc i : Nat} (ht : o.tag < 256) (hat : At bs pc o.encode)
    (h : Sets ⟨bs.toArray⟩ (pc + o.encode.length) i) : Sets ⟨bs.toArray⟩ pc i := by
  obtain ⟨lt, byte⟩ := read_tag rfl hat
  have pw := parse_width _ ht
  rw [← byte] at pw
  cases hp : parseInstr ((⟨bs.toArray⟩ : ByteArray)[pc]'lt) with
  | none => rw [hp] at pw; exact absurd pw Bool.false_ne_true
  | some p =>
  rw [hp] at pw
  have hw : argOnNBytesOfInstr p = (⟨o.tag, 0⟩ : Op).width := beq_iff_eq.mp pw
  apply pass lt hp
  have len : o.encode.length = o.width + 1 := by simp [Op.encode, be, Nat.add_comm]
  have w : o.width = (⟨o.tag, 0⟩ : Op).width := rfl
  rw [hw, ← w, Nat.add_assoc, Nat.add_comm 1]
  rwa [len] at h

end Scan

open Scan in
/-- A destination of the image is among the jump destinations EvmYulLean computes. -/
theorem dest_mem {n : Nat} (h : prog.dest n) : UInt256.ofNat n ∈ (jumps prog) := by
  have sets := prog.scan h (fun pc => Sets (raw prog) pc n)
    (fun lt byte => hit lt byte) (fun ht loc _ => op ht loc)
  exact sets (raw prog).size (Nat.sub_le _ _) #[]

theorem notIn_dest {d : Wd} (h : prog.dest d.toNat) :
    EvmYul.EVM.X.notIn (some (liftW d)) (jumps prog) = false := by
  have m := dest_mem h
  have e : UInt256.ofNat d.toNat = liftW d := by
    simp only [UInt256.ofNat, liftW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e] at m
  simp only [EvmYul.EVM.X.notIn, EvmYul.EVM.X.belongs, Array.contains_iff_mem.mpr m, Bool.not_true]

end Comparison.Ve
