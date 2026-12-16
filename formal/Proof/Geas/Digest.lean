module

public import Proof.Geas.Bases
import Proof.Evm.Reduction

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

private def frameWord : Wd := 0x126c65616e535048494e43533a3136302d7631000000000000000000000000

private def digestMem (rand p r m n : Wd) : Mem :=
  store (store (store (store (store (store zero 0 rand) 20 p) 40 r) 60 frameWord) 80 m) 112 n

private theorem digestMem_read (rand p r m n : Wd) :
    digestMem rand p r m n 0 120 =
      high rand ++ high p ++ high r ++ FRAME ++ bytes m ++ (bytes n).take 8 := by
  change ((((([] ++ high rand ++ []) ++ high p ++ []) ++ high r ++ []) ++ high frameWord ++ []) ++
    (bytes m).take 32 ++ []) ++ (bytes n).take 8 ++ [] = _
  rw [show high frameWord = FRAME by decide +kernel, List.take_of_length_le (length_bytes m).le]
  simp

private def initMem (u : Mem) (p a : Wd) := store (store (store u 0 p) 96 p) 106 a

private theorem initMem_read (u : Mem) (p a : Wd) :
    Seed (initMem u p a) p ∧ initMem u p a 96 42 = header p a := by
  have e : [] ++ (bytes p).take 10 ++ [] = (bytes p).take 10 := by simp
  refine ⟨⟨e, e⟩, ?_⟩
  change ([] ++ (bytes p).take 10 ++ []) ++ (bytes a).take 32 ++ [] = _
  rw [e, List.take_of_length_le (length_bytes a).le, List.append_nil, header]

private theorem tail_eq (p : Wd) : p >>> 96 <<< 176 = tail p := by
  rw [show 176 = 96 + 80 by rfl, BitVec.shiftLeft_add, BitVec.shiftLeft_ushiftRight,
    BitVec.shiftLeft_and_distrib]
  rfl

theorem field (d k : Wd) (r s : ℕ) :
    (k &&& (d >>> r)) <<< (r+s) = (d <<< s) &&& (k <<< (r+s)) := by
  rw [BitVec.and_comm, BitVec.shiftLeft_and_distrib, BitVec.shiftLeft_add (d >>> r),
    BitVec.shiftLeft_ushiftRight, BitVec.shiftLeft_and_distrib, ← BitVec.shiftLeft_add,
    BitVec.and_assoc, BitVec.allOnes_shiftLeft_and_shiftLeft]

/-- The nine successive increments of the cached FORS address. -/
private def increments (a : Wd) : List Wd :=
  let z : Wd := 1 <<< 32
  let a₁ := z + a
  let a₂ := z + a₁
  let a₃ := z + a₂
  let a₄ := z + a₃
  let a₅ := z + a₄
  let a₆ := z + a₅
  let a₇ := z + a₆
  let a₈ := z + a₇
  [z + a₈, a₈, a₇, a₆, a₅, a₄, a₃, a₂, a₁, a]

private theorem increments_eq (a : Wd) (low : ∀ i, i < 64 → a.getLsbD i = false) :
    increments a = bases a := by
  have add (x : Wd) (hx : x.toNat < 2^64) : x + a = a ||| x := by
    rw [BitVec.add_eq_or_of_and_eq_zero, BitVec.or_comm]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i < 64
    · simp [low i hi]
    · rw [← BitVec.testBit_toNat, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))), Bool.false_and]
  simp only [increments, bases, ← BitVec.add_assoc, List.cons.injEq, and_true]
  refine ⟨add _ ?_, add _ ?_, add _ ?_, add _ ?_, add _ ?_, add _ ?_, add _ ?_, add _ ?_,
    add _ ?_⟩ <;> decide +kernel

private theorem setup_body (H : Hashes Id) (c : Input) :
    let p := load c.data 132
    let u := digestMem (load c.data 324) p (load c.data 152) (load c.data 228) (load c.data 260)
    let d := Evm.hash H (u 0 120)
    let t := p >>> 96 <<< 176
    let tree := (0x1ffffff : Wd) &&& (d >>> 48)
    let leaf := (31 : Wd) &&& (d >>> 40)
    let b := t ||| (tree <<< 104)
    let a := b ||| (leaf <<< 64)
    Body H c 0x55 [] zero 0x137 0
      (increments ((3 <<< 96) ||| a) ++ [d, a, b, leaf, tree, t])
      (initMem u p ((4 <<< 96) ||| a)) 342 := by
  exact body (ops := Listing.b55.ops) (top := 144) (by rfl) (by decide) (by block_rfl) (by decide)

theorem setup (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig) :
    let p := load c.data 132
    let d := digest H sig p (load c.data 152) (load c.data 228) (load c.data 260)
    ∃ u : Mem, Steps H c 0x55 [] zero 0x137
      (bases (addr₀ p d ||| (3 <<< 96)) ++
        [d, addr₀ p d, base₀ p d, (d >>> 40) &&& 31, (d >>> 48) &&& 0x1ffffff, tail p]) u 342 ∧
      Seed u p ∧ u 96 42 = header p (addr₀ p d ||| (4 <<< 96)) := by
  intro p d
  have h := setup_body H c
  dsimp only at h
  have rand : load c.data 324 = load sig 0 := hc.loadAt 0 (by decide)
  rw [increments_eq] at h
  case low =>
    intro i hi
    simp only [show ((3 <<< 96 : ℕ) : Wd) = (3 : Wd) <<< 96 by rfl,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, show i < 96 by omega,
      show i < 104 by omega, show i < 176 by omega, decide_true, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.or_false]
  rw [rand, digestMem_read, ← digest, tail_eq, field d 0x1ffffff 48 56, field d 31 40 24,
    BitVec.or_comm ((3 <<< 96 : ℕ) : Wd), BitVec.or_comm ((4 <<< 96 : ℕ) : Wd),
    BitVec.and_comm (31 : Wd), BitVec.and_comm (0x1ffffff : Wd)] at h
  exact ⟨_, .line h, initMem_read _ _ _⟩

end leanSphincs.Evm.Geas
