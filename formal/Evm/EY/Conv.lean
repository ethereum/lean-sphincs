import Evm.EY.Mem
import Evm.EY.Word
import Evm.EY.Bytes

/-!
# Words and bytes in EVMYulLean

`UInt256.toByteArray` (what `mstore` writes) is our `Word.bytes`; the word `fromBytes'` of reversed
bytes (what `keccak256` and `calldataload` push) is the spec's `toNat`, i.e. our `ofBytes`.
-/

namespace leanSphincs.EY
open EvmYul leanSphincs.Evm

theorem fromBytes'_reverse (l : List UInt8) : fromBytes' l.reverse = Spec.toNat l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, fromBytes', ih]
    simp only [Spec.toNat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    show b.toNat + 2 ^ 8 * _ = _
    ring

theorem tw_ofBytes_rev (l : List UInt8) : tw (UInt256.ofNat (fromBytes' l.reverse)) = ofBytes l := by
  rw [tw_ofNat, fromBytes'_reverse]; rfl

theorem mb_toList_ofList (l : List UInt8) (i : ℕ) : mb l.toByteArray i = l.getD i 0 := by
  rw [mb, List.getD_eq_getElem?_getD, ← Array.getElem?_toList, List.toList_data_toByteArray]

/-- The bytes `mstore` writes. -/
theorem mb_toByteArray (hz : ZeroesSpec) (v : UInt256) (j : ℕ) (hj : j < 32) :
    mb v.toByteArray j = (tw v).bytes.getD j 0 := by
  have hL : (toBytesBigEndian v.toNat).length ≤ 32 :=
    toBytesBigEndian_length_le (lt_of_lt_of_eq (toNat_lt v) (by norm_num))
  have hBs : (BE v.toNat).size = (toBytesBigEndian v.toNat).length := by
    simp [BE, ByteArray.size, ← Array.length_toList]
  rw [UInt256.toByteArray, show (32 : BitVec System.Platform.numBits) = ((32 : ℕ) : BitVec _) from rfl]
  rw [mb_append, hz, size_rep, usize_sub _ _ (by omega) (by norm_num), hBs]
  rw [Word.bytes, Spec.be, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_reverse (by simpa using hj)]
  simp only [List.length_range, List.getElem?_range (show 32 - 1 - j < 32 by omega), Option.map_some,
    Option.getD_some, tw_toNat]
  have hlt := lt_toBytesBigEndian_length v.toNat
  set L := (toBytesBigEndian v.toNat).length
  apply UInt8.toNat_inj.mp
  rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  by_cases h2 : j < 32 - L
  · rw [ite_eq_left h2, mb_replicate, Nat.div_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rfl
  · rw [ite_eq_right h2, BE, Function.comp, mb_toList_ofList, toBytesBigEndian_getD _ _ (by omega),
      show L - 1 - (j - (32 - L)) = 32 - 1 - j by omega]

end leanSphincs.EY
