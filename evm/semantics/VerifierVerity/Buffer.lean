import VerifierVerity.Model
import Comparison.EthBuffer

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge

private theorem zeroes_toList (k : Nat) (hk : k < 2^32) :
    (ffi.ByteArray.zeroes ⟨k⟩).data.toList = List.replicate k 0 := by
  have hb : k < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  simp only [ffi.ByteArray.zeroes, USize.toNat, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, Array.toList_replicate]

private theorem zeroes_sub_toList (k s : Nat) (hs : s ≤ k) (hk : k < 2^32) :
    (ffi.ByteArray.zeroes ⟨(k : BitVec System.Platform.numBits) - (s : BitVec _)⟩).data.toList =
      List.replicate (k - s) 0 := by
  have hb : 2^32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h]; decide
  simp only [ffi.ByteArray.zeroes, USize.toNat, BitVec.natCast_eq_ofNat, BitVec.toNat_sub,
    BitVec.toNat_ofNat, Array.toList_replicate]
  generalize 2 ^ System.Platform.numBits = W at hb ⊢
  rw [Nat.mod_eq_of_lt (by omega : s < W), Nat.mod_eq_of_lt (by omega : k < W),
    show W - s + k = W + (k - s) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem readWithout_toList (b : ByteArray) (i n : Nat) :
    (b.readWithoutPadding i n).data.toList = (b.data.toList.drop i).take n := by
  unfold ByteArray.readWithoutPadding
  split
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simpa using h), List.take_nil]
    rfl
  · simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    rw [List.take_eq_take_iff]
    simp only [List.length_drop, Array.length_toList, ByteArray.size_data]
    omega

theorem read_eq (b : ByteArray) (i n : Nat) (hn : n < 2^32) :
    (b.readWithPadding i n).data.toList = slice b.data.toList i n := by
  unfold ByteArray.readWithPadding
  simp only [show ¬ n ≥ 2^64 by omega, ↓reduceIte]
  have hr := readWithout_toList b i n
  have hs : (b.readWithoutPadding i n).size = min n (b.data.toList.length - i) := by
    rw [← ByteArray.size_data, ← Array.length_toList, hr]
    simp
  simp only [ByteArray.data_append, Array.toList_append, hr, hs]
  rw [zeroes_sub_toList _ _ (by omega) hn, slice]
  congr 2
  omega

private theorem zeroes_size (k : Nat) (hk : k < 2^32) : (ffi.ByteArray.zeroes ⟨k⟩).data.size = k := by
  rw [← Array.length_toList, zeroes_toList k hk, List.length_replicate]

private theorem getD_take (L : Bytes) (k j : Nat) :
    (L.take k).getD j 0 = if j < k then L.getD j 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> rfl

private theorem getD_drop (L : Bytes) (k j : Nat) : (L.drop k).getD j 0 = L.getD (k + j) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_rep (k j : Nat) : (List.replicate k (0 : UInt8)).getD j 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

private theorem getD_ge (L : Bytes) (j : Nat) (h : L.length ≤ j) : L.getD j 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

private theorem getD_write (src buf : ByteArray) (i a n : Nat) (hn : 0 < n) (h : a + n < 2^32) (j : Nat) :
    (src.write i buf a n).data.toList.getD j 0 =
      if a ≤ j ∧ j < a + n then (slice src.data.toList i n).getD (j - a) 0
      else buf.data.toList.getD j 0 := by
  unfold ByteArray.write
  simp only [show ¬ n = 0 by omega, ↓reduceIte]
  split
  · rename_i hi
    have z₁ := zeroes_toList (min n (buf.size - a)) (by omega)
    have z₂ := zeroes_size (min n (buf.size - a)) (by omega)
    simp only [ByteArray.copySlice, Array.toList_append, Array.toList_extract,
      List.extract_eq_take_drop, z₁, z₂]
    simp only [← ByteArray.size_data, ← Array.length_toList] at hi ⊢
    generalize buf.data.toList = L
    generalize src.data.toList = S at hi ⊢
    simp only [Comparison.Eth.getD_append', getD_take, getD_drop, getD_rep, List.length_append,
      List.length_take, List.length_drop, List.length_replicate, Comparison.Eth.getD_slice]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)
      | (rw [getD_ge]; omega)
  · rename_i hi
    have z₁ := zeroes_toList (a - buf.size) (by omega)
    have z₂ := zeroes_size (a - buf.size) (by omega)
    have z₃ := zeroes_toList (min buf.size (a + n) - (a + min n (src.size - i))) (by omega)
    have z₄ := zeroes_size (min buf.size (a + n) - (a + min n (src.size - i))) (by omega)
    simp only [ByteArray.copySlice, ByteArray.data_append, Array.toList_append,
      Array.toList_extract, List.extract_eq_take_drop, Array.size_append, z₁, z₂, z₃, z₄]
    simp only [← ByteArray.size_data, ← Array.length_toList] at hi ⊢
    clear z₁ z₂ z₃ z₄
    generalize buf.data.toList = L
    generalize src.data.toList = S at hi ⊢
    generalize hpl : min n (S.length - i) = pl
    have p₁ : pl ≤ n := by omega
    have p₂ : i + pl ≤ S.length := by omega
    have p₃ : pl = n ∨ i + pl = S.length := by omega
    clear hpl
    generalize he : min L.length (a + n) = e
    have e₁ : e ≤ L.length := by omega
    have e₂ : e ≤ a + n := by omega
    have e₃ : e = L.length ∨ e = a + n := by omega
    clear he
    simp only [Nat.sub_zero, Nat.add_sub_cancel_left, List.drop_zero]
    rw [show min (pl + (e - (a + pl))) (S.length + (e - (a + pl)) - i) = pl + (e - (a + pl)) by
      omega]
    generalize hdp : a - L.length = dp
    have d₁ : dp = 0 ∧ a ≤ L.length ∨ a = L.length + dp := by omega
    clear hdp
    generalize hsp : e - (a + pl) = sp
    have s₁ : sp = 0 ∧ e ≤ a + pl ∨ e = a + pl + sp := by omega
    clear hsp
    simp only [Comparison.Eth.getD_append', getD_take, getD_drop, getD_rep, List.length_append,
      List.length_take, List.length_drop, List.length_replicate, Comparison.Eth.getD_slice]
    rw [show min a (L.length + dp) = a by omega,
      show min (pl + sp) (S.length + sp - i) = pl + sp by omega]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)
      | (rw [getD_ge]; omega)

theorem write_eq {m : Mem} {buf : ByteArray} (r : Reads m buf) (src : ByteArray) (i a n : Nat)
    (h : n = 0 ∨ a + n < 2^32) :
    Reads (Evm.write m a n (slice src.data.toList i n)) (src.write i buf a n) := by
  have hm : m = fun i k => slice buf.data.toList i k := funext fun i => funext fun k => r i k
  subst hm
  intro i' k
  apply Comparison.Eth.write_slice (Comparison.Eth.length_slice _ _ _)
  intro j
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [ByteArray.write, ↓reduceIte]
    split
    · exfalso; omega
    · rfl
  · exact getD_write src buf i a n hn (by omega) j

end Comparison.Ve
