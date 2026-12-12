module

public import Comparison.EthModel

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (memoryExtend memoryReadBytes memoryWrite bufferBytes bufferRead)

theorem ext_getD {l₁ l₂ : List UInt8} (hl : l₁.length = l₂.length)
    (h : ∀ k < l₁.length, l₁.getD k 0 = l₂.getD k 0) : l₁ = l₂ := by
  apply List.ext_getElem hl
  intro k h₁ h₂
  have := h k h₁
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂, Option.getD_some] at this
  exact this

theorem getD_append' (l₁ l₂ : List UInt8) (k : Nat) :
    (l₁ ++ l₂).getD k 0 = if k < l₁.length then l₁.getD k 0 else l₂.getD (k - l₁.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega)]

theorem length_slice (L : Bytes) (i n : Nat) : (slice L i n).length = n := by
  simp only [slice, List.length_append, List.length_take, List.length_drop,
    List.length_replicate]
  omega

theorem getD_slice (L : Bytes) (i n k : Nat) :
    (slice L i n).getD k 0 = if k < n then L.getD (i + k) 0 else 0 := by
  simp only [slice, getD_append', List.length_take, List.length_drop]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    List.getElem?_replicate]
  split_ifs <;> first
    | rfl
    | (exfalso; omega)
    | (rw [List.getElem?_eq_none (by omega)]; rfl)

theorem slice_eq_take (L : Bytes) (i n : Nat) (h : i + n ≤ L.length) :
    slice L i n = (L.drop i).take n := by
  simp only [slice]
  rw [show n - (L.length - i) = 0 by omega, List.replicate_zero, List.append_nil]

/-- `slice` only sees bytes by index, padded with zeros. -/
theorem slice_congr {L L' : Bytes} {i n : Nat}
    (h : ∀ k < n, L.getD (i + k) 0 = L'.getD (i + k) 0) : slice L i n = slice L' i n := by
  apply ext_getD (by simp [length_slice])
  intro k hk
  rw [length_slice] at hk
  rw [getD_slice, getD_slice]
  simp only [hk, ↓reduceIte, h k hk]

theorem slice_extend (L : Bytes) (n i k : Nat) :
    slice (L ++ List.replicate n 0) i k = slice L i k := by
  apply slice_congr
  intro j _
  rw [getD_append']
  split
  · rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    rw [List.getElem?_eq_none (by omega)]
    split <;> rfl

theorem size_extend (buf : ByteArray) (n : Nat) : (memoryExtend buf n).size = buf.size + n := by
  unfold memoryExtend
  split
  · omega
  · simp [← ByteArray.size_data]

theorem Reads.extend {m : Mem} {buf : ByteArray} (h : Reads m buf) (n : Nat) :
    Reads m (memoryExtend buf n) := by
  intro i k
  unfold memoryExtend
  split
  · exact h i k
  · rw [h i k, ByteArray.data_append]
    simp [slice_extend]

theorem Reads.readBytes {m : Mem} {buf : ByteArray} {i n : Nat} (h : Reads m buf)
    (hb : n = 0 ∨ i + n ≤ buf.size) : (memoryReadBytes buf i n).data.toList = m i n := by
  rw [h i n]
  unfold memoryReadBytes
  split
  · subst_vars; simp [slice]
  · have hb : i + n ≤ buf.size := by omega
    rw [slice_eq_take _ _ _ (by simpa using hb)]
    simp [ByteArray.data_extract, List.take_drop]

/-- `write` over sliced memory reads as the slice of any buffer holding `D` at `[a, a+n)`
and the old bytes elsewhere. -/
theorem write_slice {L L' D : Bytes} {a n : Nat} (hD : D.length = n)
    (hL : ∀ j, L'.getD j 0 = if a ≤ j ∧ j < a + n then D.getD (j - a) 0 else L.getD j 0)
    (i k : Nat) : write (fun i k => slice L i k) a n D i k = slice L' i k := by
  unfold write
  split
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    apply slice_congr
    intro j hj
    rw [hL]
    split
    · exfalso; omega
    · rfl
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    obtain ⟨hc₁, hc₂⟩ := hc
    dsimp only
    have f₁ := Nat.le_max_left i a
    have f₂ := Nat.le_max_right i a
    have f₃ := max_choice i a
    have g₁ := Nat.min_le_left (i + k) (a + n)
    have g₂ := Nat.min_le_right (i + k) (a + n)
    have g₃ := min_choice (i + k) (a + n)
    generalize max i a = lo at *
    generalize min (i + k) (a + n) = hi at *
    have hmid : (D.drop (lo - a)).take (hi - lo) = slice D (lo - a) (hi - lo) :=
      (slice_eq_take _ _ _ (by omega)).symm
    rw [hmid]
    by_cases h₁ : i < lo <;> by_cases h₂ : hi < i + k <;>
      simp only [h₁, h₂, ↓reduceIte, List.nil_append, List.append_nil] <;>
      apply ext_getD (by simp only [List.length_append, length_slice]; omega) <;>
      intro j hj <;>
      simp only [List.length_append, length_slice] at hj <;>
      simp only [getD_append', getD_slice, List.length_append, length_slice, hL] <;>
      split_ifs <;> first
        | rfl
        | (exfalso; omega)
        | (congr 1; omega)

theorem toList_memoryWrite {buf v : ByteArray} {a : Nat} (hv : v.size ≠ 0) :
    (memoryWrite buf a v).data.toList =
      buf.data.toList.take a ++ v.data.toList ++ buf.data.toList.drop (a + v.size) := by
  unfold memoryWrite
  simp only [hv, ↓reduceIte, ByteArray.copySlice, Array.toList_append, Array.toList_extract,
    List.extract_eq_take_drop]
  simp only [← ByteArray.size_data, ← Array.length_toList] at hv ⊢
  generalize buf.data.toList = L
  generalize v.data.toList = V at hv ⊢
  simp only [List.drop_zero, Nat.sub_zero, Nat.zero_add, Nat.min_self, List.take_length]
  rw [List.take_of_length_le (l := List.drop (a + V.length) L) (by simp)]

/-- The bytes of `V` spliced into `L` at `a`, read by index. -/
theorem getD_splice {L V : Bytes} {a : Nat} (hb : a + V.length ≤ L.length) (j : Nat) :
    (L.take a ++ V ++ L.drop (a + V.length)).getD j 0 =
      if a ≤ j ∧ j < a + V.length then V.getD (j - a) 0 else L.getD j 0 := by
  rw [getD_append', getD_append']
  simp only [List.length_append, List.length_take]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first
    | rfl
    | (exfalso; omega)
    | (congr 2; omega)

theorem size_write {buf : ByteArray} {a : Nat} {v : ByteArray}
    (hb : v.size = 0 ∨ a + v.size ≤ buf.size) : (memoryWrite buf a v).size = buf.size := by
  by_cases hv : v.size = 0
  · simp [memoryWrite, hv]
  · rw [← ByteArray.size_data, ← Array.length_toList, toList_memoryWrite hv]
    simp only [List.length_append, List.length_take, List.length_drop, Array.length_toList,
      ByteArray.size_data]
    omega

theorem Reads.write {m : Mem} {buf : ByteArray} {a n : Nat} {v : ByteArray} {d : Bytes}
    (h : Reads m buf) (hv : v.data.toList = d) (hn : v.size = n)
    (hb : n = 0 ∨ a + n ≤ buf.size) : Reads (write m a n d) (memoryWrite buf a v) := by
  have hm : m = fun i k => slice buf.data.toList i k := funext fun i => funext fun k => h i k
  subst hm hv hn
  intro i k
  apply write_slice (by simp)
  intro j
  by_cases hz : v.size = 0
  · simp only [memoryWrite, hz, ↓reduceIte]
    split
    · exfalso; omega
    · rfl
  · have hb : a + v.size ≤ buf.size := by omega
    rw [toList_memoryWrite hz]
    have e : v.size = v.data.toList.length := by simp
    rw [e]
    apply getD_splice
    simpa using hb

/-- Padding a prefix of the window with zeros up to `n` bytes gives the slice. -/
theorem pad_eq {inside : ByteArray} {L : Bytes} {i n : Nat}
    (hin : inside.data.toList = (L.drop i).take n) :
    (if inside.size = n then inside
      else inside ++ ByteArray.mk (Array.replicate (n - inside.size) 0)).data.toList =
      slice L i n := by
  have hs : inside.size = min n (L.length - i) := by
    rw [← ByteArray.size_data, ← Array.length_toList, hin]
    simp
  unfold slice
  split
  · rw [hin, show n - (L.length - i) = 0 by omega, List.replicate_zero, List.append_nil]
  · rw [ByteArray.data_append, Array.toList_append, hin, hs]
    simp only [Array.toList_replicate]
    congr 2
    omega

theorem bufferRead_eq (d : ByteArray) (i n : Nat) : bufferRead d i n = slice d.data.toList i n := by
  apply pad_eq
  split
  · simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    rw [List.take_eq_take_iff]
    simp only [List.length_drop, Array.length_toList, ByteArray.size_data]
    omega
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp

theorem size_bufferBytes (d : ByteArray) (i n : Nat) : (bufferBytes d i n).size = n := by
  rw [← ByteArray.size_data, ← Array.length_toList]
  exact (congrArg List.length (bufferRead_eq d i n)).trans (length_slice _ _ _)

theorem reads_zero : Reads zero .empty := by
  intro i n
  simp [zero, slice]

end Comparison.Eth
