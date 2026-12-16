module

public import Proof.Geas.Digest
public import Proof.Evm.Ends
import Proof.Evm.Reduction

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

abbrev tree (d : Wd) := (d >>> 48) &&& 0x1ffffff
abbrev leaf₀ (d : Wd) := (d >>> 40) &&& 31
abbrev leaf₁ (d : Wd) := (d >>> 48) &&& 31
abbrev leaf₂ (d : Wd) := (d >>> 53) &&& 0xfffff
abbrev middle (p d : Wd) := base₁ p d ||| (1 <<< 168)
abbrev upper (p : Wd) := tail p ||| (2 <<< 168)

private theorem middle_parts (p d : Wd) :
    tree d >>> 5 = leaf₂ d ∧ 31 &&& tree d = leaf₁ d ∧
    (1 <<< 168) ||| (tail p ||| (leaf₂ d <<< 104)) = middle p d ∧
    middle p d ||| (leaf₁ d <<< 64) = addr₁ p d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tree, BitVec.ushiftRight_and_distrib, show d >>> 48 >>> 5 = d >>> 53 by
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]]
    rfl
  · rw [tree, BitVec.and_comm, BitVec.and_assoc]; rfl
  · rw [leaf₂, BitVec.and_comm, field d 0xfffff 53 51, BitVec.or_comm]; rfl
  · rw [leaf₁, BitVec.and_comm, field d 31 48 16, middle, BitVec.or_assoc, BitVec.or_comm ((↑(_ <<< 168) : Wd)), ← BitVec.or_assoc]; rfl

private theorem upper_addr (p d : Wd) : upper p ||| (leaf₂ d <<< 64) = addr₂ p d := by
  rw [leaf₂, BitVec.and_comm, field d 0xfffff 53 11, upper, BitVec.or_assoc, BitVec.or_comm ((↑(_ <<< 168) : Wd)), ← BitVec.or_assoc]; rfl

theorem enter₀ (H : Hashes Id) (c : Input) (m : Mem) (p d v : Wd) :
    Steps H c 0x1988 [v, addr₀ p d, base₀ p d, leaf₀ d, tree d, tail p] m 0x1ec2
      [0xff4, addr₀ p d, v, 0x1993, base₀ p d, leaf₀ d, tree d, tail p] m 20 := by
  have b : Body H c 0x1988 [v, addr₀ p d, base₀ p d, leaf₀ d, tree d, tail p] m 0x1993 86
      [0x1ec2, 0xff4, addr₀ p d, v, 0x1993, base₀ p d, leaf₀ d, tree d, tail p] m 12 :=
    body (ops := Listing.b1988.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide)
  exact Steps.jump b rfl

theorem enter₁ (H : Hashes Id) (c : Input) (m : Mem) (p d v : Wd) :
    Steps H c 0x1a69 [v, tree d, tail p] m 0x1ec2
      [0x137c, addr₁ p d, v, 0x1aa2, leaf₁ d, leaf₂ d, middle p d, tail p] m 80 := by
  let a := (1 <<< 168) ||| (tail p ||| ((tree d >>> 5) <<< 104))
  have b : Body H c 0x1a69 [v,tree d,tail p] m 0x1aa2 86
      [0x1ec2, 0x137c, a ||| ((31 &&& tree d) <<< 64), v, 0x1aa2, 31 &&& tree d,
        tree d >>> 5, a, tail p] m 72 :=
    body (ops := Listing.b1a69.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide)
  obtain ⟨t,l,a',key⟩ := middle_parts p d
  unfold a at b
  rw [t, l, a', key] at b
  exact Steps.jump b rfl

theorem enter₂ (H : Hashes Id) (c : Input) (m : Mem) (p d v : Wd) :
    Steps H c 0x1b78 [v, leaf₂ d, tail p] m 0x1ec2
      [0x1704, addr₂ p d, v, 0x1ba3, leaf₂ d, upper p] m 47 := by
  let a := (2 <<< 168) ||| tail p
  have b : Body H c 0x1b78 [v,leaf₂ d,tail p] m 0x1ba3 86
      [0x1ec2, 0x1704, a ||| (leaf₂ d <<< 64), v, 0x1ba3, leaf₂ d, a] m 39 :=
    body (ops := Listing.b1b78.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide)
  rw [show a = upper p from BitVec.or_comm _ _, upper_addr] at b
  exact Steps.jump b rfl

theorem back₀ (H : Hashes Id) (c : Input) (p d w : Wd) (u : Mem) :
    Steps H c 0x1993 [w, base₀ p d, leaf₀ d, tree d, tail p] u 0x19a6
      [w, leaf₀ d, base₀ p d ||| (2 <<< 96), tree d, tail p] u 16 := by
  rw [BitVec.or_comm]
  exact .line (body (ops := Listing.b1993.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide))

theorem back₁ (H : Hashes Id) (c : Input) (p d w : Wd) (u : Mem) :
    Steps H c 0x1aa2 [w, leaf₁ d, leaf₂ d, middle p d, tail p] u 0x1ab5
      [w, leaf₁ d, middle p d ||| (2 <<< 96), leaf₂ d, tail p] u 16 := by
  rw [BitVec.or_comm]
  exact .line (body (ops := Listing.b1aa2.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide))

theorem back₂ (H : Hashes Id) (c : Input) (p d w : Wd) (u : Mem) :
    Steps H c 0x1ba3 [w, leaf₂ d, upper p] u 0x1bb5 [w, leaf₂ d, upper p ||| (2 <<< 96)] u 13 := by
  rw [BitVec.or_comm]
  exact .line (body (ops := Listing.b1ba3.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide))

theorem compare_root (H : Hashes Id) (c : Input) (w : Wd) (u : Mem) :
    Done H c 0x1eb4 [w] u (.ret (answer (high w == high (load c.data 152)))) 28 := by
  let r := load c.data 152
  let ok := flag ((r ^^^ w) >>> 96 = 0)
  have b : Body H c 0x1eb4 [w] u 0x1ec2 243 [0,32] (store u 0 ok) 28 :=
    body (ops := Listing.b1eb4.ops) (top := 32) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide)
  have e : ((r ^^^ w) >>> 96 = 0) ↔ high w = high r := by
    change ((r ^^^ w) >>> 96 = 0#256) ↔ _
    rw [BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff, high_eq_iff, eq_comm]
  have fin := Done.ret b (by decide)
  change Done H c _ _ _ (.ret (store u 0 ok 0 32)) _ at fin
  rw [store_self] at fin
  simpa only [answer, ok, flag, e, beq_iff_eq, r] using fin

end leanSphincs.Evm.Geas
