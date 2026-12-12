import Comparison.Hash
import VerifierVerity.Permute

/-!
# Keccak-256: Verity's executable sponge and the local one

`sponge_eq` shows that `KeccakEngine.keccak256`, the Keccak-256 behind Verity's EVMYulLean
interpreter, is the local `Evm.concrete.keccak256` on every input. The absorbed whole blocks, the
padded last block, the little-endian lane reads and the squeezed lanes agree; the permutations agree
by `Comparison.Ve.permute_eq`.
-/

namespace Comparison.Ve.Sponge
open leanSphincs leanSphincs.Keccak Model

theorem byte_bv (b : UInt8) : BitVec.ofNat 64 b.toNat = b.toUInt64.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem lane_bv (bytes : ByteArray) (off : ℕ) (blk : List UInt8) (i : ℕ)
    (h : ∀ k < 8, blk.getD (8 * i + k) 0 = bytes.data.toList.getD (off + k) 0) :
    KeccakEngine.bytesToWordLE bytes off = (littleEndianLane blk i).toBitVec := by
  have hg : ∀ k < 8, KeccakEngine.safeGetByte bytes (off + k) =
      (blk.getD (8 * i + k) 0).toUInt64.toBitVec := by
    intro k hk
    rw [h k hk, KeccakEngine.safeGetByte, byte_bv]
    simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList]
    rfl
  simp only [KeccakEngine.bytesToWordLE]
  rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide),
    hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
  simp only [littleEndianLane, Comparison.Hash.range8, List.foldl_cons, List.foldl_nil]
  simp

theorem fold_xor (W : ℕ → BitVec 64) (v : Vector (BitVec 64) 25) : ∀ n ≤ 25,
    (List.range' 0 n).foldl (fun s i => s.set! i (s.getD i 0#64 ^^^ W i)) v.toArray =
      (Vector.ofFn fun i : Fin 25 => if i.val < n then v[i] ^^^ W i else v[i]).toArray
  | 0, _ => by simp
  | n + 1, hn => by
    rw [List.range'_concat, List.foldl_append, fold_xor W v n (by omega), Nat.zero_add,
      Nat.one_mul, List.foldl_cons, List.foldl_nil, Array.set!_eq_setIfInBounds]
    have e : (Vector.ofFn fun i : Fin 25 => if i.val < n then v[i] ^^^ W i else v[i]).toArray.getD
        n 0#64 = v[n] := by
      simp [Array.getD, show n < 25 by omega]
    rw [e, ← Vector.toArray_setIfInBounds]
    refine congrArg Vector.toArray (Vector.ext fun i hi => ?_)
    rw [Vector.getElem_setIfInBounds hi, Vector.getElem_ofFn, Vector.getElem_ofFn]
    by_cases h : n = i
    · subst h; simp
    · by_cases h' : i < n
      · simp [h, h', show i < n + 1 by omega]
      · simp [h, h', show ¬ i < n + 1 by omega]

theorem absorb_eq (v : KeccakState) (bytes : ByteArray) (off : ℕ) (blk : List UInt8)
    (h : ∀ i < 17, ∀ k < 8,
      blk.getD (8 * i + k) 0 = bytes.data.toList.getD (off + i * 8 + k) 0) :
    KeccakEngine.absorbBlock (lanes v) bytes off = lanes (Vector.ofFn fun i : Fin 25 =>
      if i.val < 17 then lane v i ^^^ littleEndianLane blk i else lane v i) := by
  have hf := fold_xor (fun i => KeccakEngine.bytesToWordLE bytes (off + i * 8))
    (v.map UInt64.toBitVec) 17 (by decide)
  simp only [KeccakEngine.absorbBlock, KeccakEngine.safeSet,
    show [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] = List.range' 0 17 from rfl,
    lanes, ← Vector.toArray_map]
  rw [hf]
  refine congrArg Vector.toArray (Vector.ext fun i hi => ?_)
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_map, Comparison.Hash.lane_eq _ _ hi]
  split
  · rename_i h'
    rw [lane_bv bytes _ blk i (h i h'), UInt64.toBitVec_xor]
  · rfl

theorem pad_getD (l : ByteArray) (hl : l.size < 136) (j : ℕ) (hj : j < 136) :
    (KeccakEngine.padBlock l .ethereum).data.toList.getD j 0 =
      (padBlock padFirst l.data.toList).getD j 0 := by
  have hlen : l.data.toList.length = l.size := Array.length_toList
  rw [Comparison.Hash.getD_padBlock _ _ _ (by omega) hj, hlen]
  rw [KeccakEngine.padBlock, ite_eq_right (by omega)]
  simp only [KeccakEngine.domainSuffix, List.getD_eq_getElem?_getD, Array.getElem?_toList,
    Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  have ha : ∀ k < 136, ((l.data.push 1 ++ Array.replicate (136 - (l.data.push 1).size) 0)[k]?).getD 0 =
      if k < l.size then l.data[k]?.getD 0 else if k = l.size then 1 else 0 := by
    intro k hk
    have hs : l.data.size = l.size := rfl
    rw [Array.getElem?_append, Array.size_push, Array.getElem?_push, hs]
    by_cases h1 : k < l.size
    · simp [h1, show k < l.size + 1 by omega, show k ≠ l.size by omega]
    · by_cases h2 : k = l.size
      · subst h2; simp
      · simp only [h1, h2, show ¬ k < l.size + 1 by omega, Array.getElem?_replicate, ↓reduceIte]
        split <;> rfl
  have hsz : 136 - 1 < (l.data.push 1 ++ Array.replicate (136 - (l.data.push 1).size) 0).size := by
    simp only [Array.size_append, Array.size_push, Array.size_replicate]
    omega
  rw [show 136 - 1 = 135 from rfl] at hsz ⊢
  by_cases hj' : j = 135
  · subst hj'
    rw [ite_eq_left rfl, ite_eq_left hsz, Option.getD_some, ha 135 (by decide)]
    by_cases e : 135 = l.size
    · simp [← e, padFirst, padLast]
    · simp [e, padLast, show ¬ 135 < l.size by omega]
  · rw [ite_eq_right (Ne.symm hj'), ha j hj]
    by_cases h1 : j < l.size
    · simp [h1, hj', show j ≠ l.size by omega]
    · by_cases h2 : j = l.size
      · simp [h2, padFirst, show l.size ≠ 135 by omega]
      · simp [h1, h2, hj']

theorem lanes_getD (v : KeccakState) (i : ℕ) (hi : i < 25) :
    (lanes v).getD i 0#64 = (lane v i).toBitVec := by
  simp [lanes, Array.getD, hi, Comparison.Hash.lane_eq _ _ hi]

theorem byte_of (x : UInt64) (n : ℕ) (hn : n < 64) :
    UInt8.ofNat ((x.toBitVec >>> n) &&& 0xFF#64).toNat = (x >>> n.toUInt64).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have h64 : n.toUInt64.toNat % 64 = n := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  simp only [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h64,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec]
  rw [show (0xFF#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem word_eq (x : UInt64) : (KeccakEngine.wordToBytesLE x.toBitVec).toList = wordBytes x := by
  simp only [KeccakEngine.wordToBytesLE, wordBytes, List.range, List.range.loop, List.map_cons,
    List.map_nil]
  rw [show x.toBitVec &&& 255#64 = x.toBitVec >>> 0 &&& 255#64 by rw [BitVec.ushiftRight_zero]]
  simp (disch := decide) only [byte_of]

theorem squeeze_eq (v : KeccakState) :
    (KeccakEngine.squeeze256 (lanes v)).data.toList =
      digestBytes #v[lane v 0, lane v 1, lane v 2, lane v 3] := by
  simp only [KeccakEngine.squeeze256, lanes_getD v _ (by decide : 0 < 25),
    lanes_getD v _ (by decide : 1 < 25), lanes_getD v _ (by decide : 2 < 25),
    lanes_getD v _ (by decide : 3 < 25), Array.toList_append, word_eq]
  simp [digestBytes]

/-- The permutation as the local sponge applies it. -/
abbrev perm : KeccakState → Id KeccakState := fun s => pure (keccakF1600 s)

theorem loop (hP : ∀ v : KeccakState, KeccakEngine.keccakF1600 (lanes v) = lanes (keccakF1600 v))
    (data : ByteArray) : ∀ n off (v : KeccakState), (data.size - off) / 136 = n →
    KeccakEngine.spongeLoop (lanes v) data off .ethereum =
      lanes (Id.run (absorbWith perm padFirst n v (data.data.toList.drop off)))
  | 0, off, v, hn => by
    rw [KeccakEngine.spongeLoop, dite_eq_right (by omega)]
    have hx : (data.extract off data.size).data.toList = data.data.toList.drop off := by
      rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
        List.take_of_length_le (by simp)]
    have hs : (data.extract off data.size).size < 136 := by
      rw [← ByteArray.size_data, ← Array.length_toList, hx, List.length_drop]
      simpa using (show data.size - off < 136 by omega)
    simp only []
    rw [absorb_eq v _ 0 (padBlock padFirst (data.data.toList.drop off)) fun i hi k hk => by
      rw [Nat.zero_add, pad_getD _ hs _ (by omega), hx, show i * 8 + k = 8 * i + k by omega], hP]
    simp only [absorbWith, absorbBlockWith]
    rfl
  | n + 1, off, v, hn => by
    rw [KeccakEngine.spongeLoop, dite_eq_left (by omega)]
    simp only []
    rw [absorb_eq v data off ((data.data.toList.drop off).take rate) fun i hi k hk => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, rate,
        show 8 * i + k < 136 by omega, ↓reduceIte, show off + (8 * i + k) = off + i * 8 + k by omega],
      hP, loop hP data n (off + 136) _ (by omega)]
    simp only [absorbWith, absorbBlockWith, List.drop_drop, rate]
    rfl

theorem sponge_eq_of
    (hP : ∀ v : KeccakState, KeccakEngine.keccakF1600 (lanes v) = lanes (keccakF1600 v))
    (b : ByteArray) :
    (KeccakEngine.keccak256 b).data.toList = leanSphincs.Evm.concrete.keccak256 b.data.toList := by
  have hz : Array.replicate 25 0#64 = lanes (Vector.replicate 25 0) := by
    simp [lanes]
  have hsize : b.data.toList.length = b.size := Array.length_toList
  simp only [KeccakEngine.keccak256, KeccakEngine.keccak256_core]
  rw [hz, loop hP b (b.size / 136) 0 _ (by rw [Nat.sub_zero]), List.drop_zero, squeeze_eq]
  simp only [leanSphincs.Evm.concrete, keccak256, keccak256With, rate, hsize]
  rfl

end Comparison.Ve.Sponge

namespace Comparison.Ve

/-- Verity's executable Keccak-256 of a byte string is the local Keccak-256 of its bytes. -/
theorem sponge_eq (b : ByteArray) :
    (KeccakEngine.keccak256 b).data.toList = leanSphincs.Evm.concrete.keccak256 b.data.toList :=
  Sponge.sponge_eq_of permute_eq b

end Comparison.Ve

/-- info: 'Comparison.Ve.sponge_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.sponge_eq
