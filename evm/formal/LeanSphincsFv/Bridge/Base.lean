module

public import LeanSphincsFv.Body
public import LeanSphincsFv.Run
public import Mathlib.Data.Nat.Bitwise

/-!
# The bytes that the code hashes, as the scheme writes them

- An address word of the code is a number: the last 10 bytes of `P`, then the 22 bytes of an
  address of FIPS 205.
- The code hashes the first 10 bytes of `P`, an address word and some bytes: the scheme hashes
  `P`, the address and the same bytes.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open leanSphincs

/-! ## Numbers of disjoint bits -/

/-- OR of a multiple of `2 ^ k` and a number below `2 ^ k` is their sum. -/
theorem or_eq_add {a b k : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) : a ||| b = a + b := by
  have h : a = (a / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)).symm
  rw [h, ← Nat.shiftLeft_add_eq_or_of_lt hb]

/-- OR of a number below `2 ^ k` and a multiple of `2 ^ k` is their sum. -/
theorem or_eq_add' {a b k : Nat} (ha : a < 2 ^ k) (hb : b % 2 ^ k = 0) : a ||| b = b + a := by
  rw [Nat.lor_comm, or_eq_add hb ha]

/-- The number of a word below `2 ^ 256`. -/
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 256) : (BitVec.ofNat 256 n : U256).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-! ## Address words -/

/-- The number of an address word: the last 10 bytes of `P`, then the layer, the tree, the type,
the key pair and the two last words of an address. -/
def adrsNum (tail layer tree typ kp w2 w3 : Nat) : Nat :=
  tail * 2 ^ 176 + layer * 2 ^ 168 + tree * 2 ^ 104 + typ * 2 ^ 96 + kp * 2 ^ 64 + w2 * 2 ^ 32 + w3

/-- The fields of an address that fit their bytes. -/
structure AdrsFits (tail layer tree typ kp w2 w3 : Nat) : Prop where
  tail : tail < 2 ^ 80
  layer : layer < 2 ^ 8
  tree : tree < 2 ^ 64
  typ : typ < 2 ^ 8
  kp : kp < 2 ^ 32
  w2 : w2 < 2 ^ 32
  w3 : w3 < 2 ^ 32

/-- The address of the scheme is the 22 bytes of its number. -/
theorem adrs_eq_be {layer tree typ kp w2 w3 : Nat} (_h1 : layer < 2 ^ 8) (h2 : tree < 2 ^ 64)
    (h3 : typ < 2 ^ 8) (h4 : kp < 2 ^ 32) (h5 : w2 < 2 ^ 32) (h6 : w3 < 2 ^ 32) :
    Spec.adrs layer tree typ kp w2 w3 =
      Spec.be 22 (layer * 2 ^ 168 + tree * 2 ^ 104 + typ * 2 ^ 96 + kp * 2 ^ 64 + w2 * 2 ^ 32 + w3) := by
  simp only [Spec.adrs, be_append, Nat.reduceAdd]
  refine congrArg (Spec.be 22) ?_
  rw [Nat.mod_eq_of_lt (show tree < 256 ^ 8 by simpa using h2),
    Nat.mod_eq_of_lt (show typ < 256 ^ 1 by simpa using h3),
    Nat.mod_eq_of_lt (show kp < 256 ^ 4 by simpa using h4),
    Nat.mod_eq_of_lt (show w2 < 256 ^ 4 by simpa using h5),
    Nat.mod_eq_of_lt (show w3 < 256 ^ 4 by simpa using h6)]
  ring

/-- The bytes of an address word: the last 10 bytes of `P`, then the address. -/
theorem wordBytes_adrs {W : U256} {tail layer tree typ kp w2 w3 : Nat}
    (hf : AdrsFits tail layer tree typ kp w2 w3) (hW : W.toNat = adrsNum tail layer tree typ kp w2 w3) :
    (wordBytes W).data.toList = Spec.be 10 tail ++ Spec.adrs layer tree typ kp w2 w3 := by
  rw [wordBytes_toList, hW, adrs_eq_be hf.layer hf.tree hf.typ hf.kp hf.w2 hf.w3,
    show 32 = 10 + 22 from rfl, be_add]
  generalize hL : layer * 2 ^ 168 + tree * 2 ^ 104 + typ * 2 ^ 96 + kp * 2 ^ 64 + w2 * 2 ^ 32 + w3
    = L
  have hlo : L < 256 ^ 22 := by
    have := hf.layer; have := hf.tree; have := hf.typ; have := hf.kp; have := hf.w2; have := hf.w3
    rw [← hL]
    set_option maxRecDepth 8192 in omega
  have hA : adrsNum tail layer tree typ kp w2 w3 = L + 256 ^ 22 * tail := by
    rw [← hL]; unfold adrsNum; ring
  have e1 : adrsNum tail layer tree typ kp w2 w3 / 256 ^ 22 = tail := by
    rw [hA, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have e2 : Spec.be 22 (adrsNum tail layer tree typ kp w2 w3) = Spec.be 22 L := by
    rw [be_inj, hA, Nat.add_mul_mod_self_left]
  rw [e1, e2]

/-! ## `P` -/

/-- The last 10 bytes of `P` in a word of `P`: its bits 96 to 175. -/
abbrev tailN (P : U256) : Nat := P.toNat / 2 ^ 96 % 2 ^ 80

/-- The first 10 bytes of `P`, then its last 10 bytes, are its 20 bytes. -/
theorem P10_append_tail (P : U256) :
    (P10 P).data.toList ++ Spec.be 10 (tailN P) = (wordBytes P).data.toList.take 20 := by
  rw [toList_memoryReadBytes, List.drop_zero, wordBytes_toList, take_be _ (by omega),
    take_be _ (by omega), be_append]
  congr 1
  rw [show (256 : Nat) ^ (32 - 10) = 2 ^ 96 * 2 ^ 80 by norm_num,
    show (256 : Nat) ^ (32 - 20) = 2 ^ 96 by norm_num, show (256 : Nat) ^ 10 = 2 ^ 80 by norm_num,
    Nat.mod_mod, ← Nat.div_div_eq_div_mul]
  exact Nat.div_add_mod' _ _

/-- What the code hashes: the first 10 bytes of `P`, an address word, then some bytes. -/
theorem hashIn_toList {P W : U256} {R : ByteArray} {layer tree typ kp w2 w3 : Nat}
    (hf : AdrsFits (tailN P) layer tree typ kp w2 w3)
    (hW : W.toNat = adrsNum (tailN P) layer tree typ kp w2 w3) :
    (P10 P ++ (wordBytes W ++ R)).data.toList =
      (wordBytes P).data.toList.take 20 ++ Spec.adrs layer tree typ kp w2 w3 ++ R.data.toList := by
  simp only [ByteArray.data_append, Array.toList_append, wordBytes_adrs hf hW,
    ← P10_append_tail, List.append_assoc]

/-- The 20 high bytes of a hash of the code are the tweakable hash of the scheme. -/
theorem top20_keccak_th {P W : U256} {R : ByteArray} {layer tree typ kp w2 w3 : Nat}
    (hf : AdrsFits (tailN P) layer tree typ kp w2 w3)
    (hW : W.toNat = adrsNum (tailN P) layer tree typ kp w2 w3) :
    (top20 (keccak (P10 P ++ (wordBytes W ++ R)))).data.toList =
      Spec.run (Spec.th ((wordBytes P).data.toList.take 20) (Spec.adrs layer tree typ kp w2 w3)
        R.data.toList) := by
  rw [toList_memoryReadBytes, List.drop_zero]
  exact (run_th_keccak (hashIn_toList hf hW)).symm

/-- The bytes of the 20 high bytes of a word. -/
theorem toList_top20 (w : U256) : (top20 w).data.toList = (wordBytes w).data.toList.take 20 := by
  rw [toList_memoryReadBytes, List.drop_zero]

end LeanSphincsFv
