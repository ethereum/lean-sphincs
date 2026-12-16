module

public import Proof.Geas.Run

@[expose] public section
namespace leanSphincs.Evm.Geas.Hypertree
open Spec

def address (a x : Wd) (j : ℕ) : Wd := x ||| a ||| (BitVec.ofNat 256 j <<< 32)

def fixedPart (a : Wd) := be 27 (a.toNat / 2^40)

private theorem clear (a : Wd) (ha : a <<< 192 = 0) (k : ℕ) (hk : k < 64) :
    a.getLsbD k = false := by
  have h := congrArg (BitVec.getLsbD · (k + 192)) ha
  simp only [BitVec.getLsbD_shiftLeft, Nat.add_sub_cancel, show k + 192 < 256 by omega,
    show ¬ k + 192 < 192 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and] at h
  rw [h]; simp

private theorem small (x k : ℕ) (hx : x < 256) (hk : 8 ≤ k) : x.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hk))

/-- In the byte-update rounds only bytes 37 and 41 of the header can vary. -/
private theorem address_bytes (a x : Wd) (j : ℕ) (ha : a <<< 192 = 0)
    (hx : x.toNat < 256) (hj : j < 256) :
    bytes (address a x j) = fixedPart a ++ [UInt8.ofNat j,0,0,0,UInt8.ofNat x.toNat] := by
  let w := address a x j
  have xbits (k : ℕ) (hk : 8 ≤ k) : x.getLsbD k = false := by
    rw [← BitVec.testBit_toNat]; exact small _ _ hx hk
  have top : w.toNat / 2^40 = a.toNat / 2^40 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [w, address, Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    simp (disch := omega) [xbits, small j _ hj]
  have mid : w.toNat / 2^32 % 2^8 = j := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < 8
    · simp only [w, address, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        BitVec.testBit_toNat, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
      simp only [Nat.add_sub_cancel, xbits (i+32) (by omega),
        clear a ha (i+32) (by omega)]
      simp [h, show i+32 < 256 by omega, show i < 256 by omega]
    · rw [Nat.testBit_mod_two_pow, small j i hj (by omega)]
      simp [h]
  have low : w.toNat % 2^32 = x.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < 32
    · simp only [w, address, Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, clear a ha i (by omega), h, decide_true, Bool.not_true,
        Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_false]
    · rw [Nat.testBit_mod_two_pow, small _ i hx (by omega)]
      simp [h]
  let bs := fixedPart a ++ [UInt8.ofNat j,0,0,0,UInt8.ofNat x.toNat]
  have len : bs.length = 32 := by simp [bs, fixedPart, length_be]
  have eq : toNat bs = w.toNat := by
    have ht : toNat (fixedPart a) = a.toNat / 2^40 := by
      have := a.isLt
      rw [fixedPart, toNat_be, Nat.mod_eq_of_lt (by omega)]
    change toNat (((((fixedPart a ++ [UInt8.ofNat j]) ++ [0]) ++ [0]) ++ [0]) ++
      [UInt8.ofNat x.toNat]) = w.toNat
    have u (k : ℕ) (hk : k < 256) : (UInt8.ofNat k).toNat = k := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
    have div : (w.toNat / 2^32) / 256 = a.toNat / 2^40 := by
      rw [Nat.div_div_eq_div_mul]; exact top
    simp only [toNat_snoc, ht, u j hj, u _ hx, UInt8.toNat_zero]
    omega
  change be 32 w.toNat = bs
  rw [← eq, ← len, be_toNat]

def Pair (m : Mem) (l r : Wd) := store (store m 42 l) 62 r

def full (m : Mem) (l r a x : Wd) (j : ℕ) := store (Pair m l r) 10 (address a x j)

def patch (m : Mem) (l r x : Wd) (j : ℕ) :=
  store8 (store8 (Pair m l r) 37 (BitVec.ofNat 256 j)) 41 x

/-- The two subreads needed when the next level uses MSTORE8 rather than MSTORE. -/
def Frame (m : Mem) (p a : Wd) :=
  m 0 37 = (bytes p).take 10 ++ fixedPart a ∧ m 38 3 = [0,0,0]

theorem full_seed {m : Mem} {p : Wd} (seed : Seed m p) (l r a x : Wd) (j : ℕ) :
    Seed (full m l r a x j) p := seed

theorem full_read {m : Mem} {p : Wd} (seed : Seed m p) (l r a x : Wd) (j : ℕ) :
    full m l r a x j 0 82 = header p (address a x j) ++ (high l ++ high r) := by
  simp [full, Pair, store, write, length_bytes, seed.1, header, high]

theorem full_frame {m : Mem} {p : Wd} (seed : Seed m p) (l r a x : Wd) (j : ℕ)
    (ha : a <<< 192 = 0) (hx : x.toNat < 256) (hj : j < 256) :
    Frame (full m l r a x j) p a := by
  have len : (fixedPart a).length = 27 := length_be _ _
  simp [Frame, full, Pair, store, write, seed.1, address_bytes a x j ha hx hj,
    List.take_append, List.drop_append, len]

theorem patch_seed {m : Mem} {p : Wd} (seed : Seed m p) (l r x : Wd) (j : ℕ) :
    Seed (patch m l r x j) p := seed

theorem patch_read {m : Mem} {p a : Wd} (fr : Frame m p a) (l r x : Wd) (j : ℕ)
    (ha : a <<< 192 = 0) (hx : x.toNat < 256) (hj : j < 256) :
    patch m l r x j 0 82 = header p (address a x j) ++ (high l ++ high r) := by
  have cast : (BitVec.ofNat 256 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [patch, Pair, store, store8, write, fr.1, fr.2, header, high,
    address_bytes a x j ha hx hj, cast]

theorem patch_frame {m : Mem} {p a : Wd} (fr : Frame m p a) (l r x : Wd) (j : ℕ) :
    Frame (patch m l r x j) p a := fr

end leanSphincs.Evm.Geas.Hypertree
