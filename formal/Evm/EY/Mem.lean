import EvmYul.Wheels

/-!
# EVMYulLean's memory, byte by byte

`mb m i` is byte `i` of a memory `m`, zero past its end. The memory operations of EVMYulLean
(`ByteArray.write`, `readWithPadding`, `readBytes`) are described through `mb`, assuming only that the
model's FFI `ffi.ByteArray.zeroes n` (a `memset`) is `n` zero bytes.
-/

namespace leanSphincs.EY

/-- What the model's opaque `zeroes` is: `n` zero bytes. -/
def ZeroesSpec : Prop := ∀ n : USize, ffi.ByteArray.zeroes n = ⟨Array.replicate n.toNat 0⟩

/-- Byte `i` of `m`, zero past its end. -/
def mb (m : ByteArray) (i : ℕ) : UInt8 := m.data[i]?.getD 0

theorem mb_append (a b : ByteArray) (i : ℕ) :
    mb (a ++ b) i = if i < a.size then mb a i else mb b (i - a.size) := by
  simp only [mb, ByteArray.data_append, Array.getElem?_append, ByteArray.size]
  split_ifs <;> rfl

theorem mb_extract (a : ByteArray) (b e i : ℕ) :
    mb (a.extract b e) i = if i < min e a.size - b then mb a (b + i) else 0 := by
  simp only [mb, ByteArray.data_extract, Array.getElem?_extract, ByteArray.size]
  split_ifs <;> simp_all [Nat.add_comm]

theorem mb_replicate (n i : ℕ) : mb ⟨Array.replicate n 0⟩ i = 0 := by
  simp only [mb, Array.getElem?_replicate]; split_ifs <;> rfl

theorem mb_ge (m : ByteArray) (i : ℕ) (h : m.size ≤ i) : mb m i = 0 := by
  simp [mb, Array.getElem?_eq_none (show m.data.size ≤ i from h)]

theorem numBits_ge : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

/-- A `USize` made of a small number. -/
theorem usize_toNat (n : ℕ) (h : n < 2 ^ 32) : (USize.ofBitVec (n : BitVec System.Platform.numBits)).toNat = n := by
  show (n : BitVec System.Platform.numBits).toNat = n
  rw [show ((n : BitVec System.Platform.numBits)) = BitVec.ofNat _ n from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) numBits_ge)

theorem mb_copySlice (src : ByteArray) (so : ℕ) (dest : ByteArray) (d L : ℕ) (ex : Bool)
    (hd : d ≤ dest.size) (hs : so + L ≤ src.size) (i : ℕ) :
    mb (src.copySlice so dest d L ex) i =
      if i < d then mb dest i else if i < d + L then mb src (so + (i - d)) else mb dest i := by
  have h3 : min L (src.data.size - so) = L := by
    have : so + L ≤ src.data.size := hs
    omega
  rw [ByteArray.copySlice_eq_append, h3]
  simp only [mb_append, mb_extract, ByteArray.size_append, ByteArray.size_extract]
  have h1 : min d dest.size - 0 = d := by omega
  have h2 : min (so + L) src.size - so = L := by omega
  rw [h1, h2]
  split_ifs <;> first | rfl | (congr 1; omega) | omega |
    (rw [mb_ge]; have : dest.data.size = dest.size := rfl; omega)

theorem size_rep (n : ℕ) : (⟨Array.replicate n 0⟩ : ByteArray).size = n := Array.size_replicate

theorem zeroes_nat (hz : ZeroesSpec) (n : ℕ) (h : n < 2 ^ 32) :
    ffi.ByteArray.zeroes ⟨(n : BitVec System.Platform.numBits)⟩ = ⟨Array.replicate n 0⟩ := by
  rw [hz, usize_toNat n h]

theorem mb_zeroes (hz : ZeroesSpec) (n : USize) (i : ℕ) : mb (ffi.ByteArray.zeroes n) i = 0 := by
  rw [hz, mb_replicate]

theorem size_zeroes (hz : ZeroesSpec) (n : ℕ) (h : n < 2 ^ 32) :
    (ffi.ByteArray.zeroes ⟨(n : BitVec System.Platform.numBits)⟩).size = n := by
  rw [zeroes_nat hz n h]; simp [ByteArray.size]

/-- A padded array reads as the array. -/
theorem mb_pad (hz : ZeroesSpec) (a : ByteArray) (n : USize) (i : ℕ) : mb (a ++ ffi.ByteArray.zeroes n) i = mb a i := by
  rw [mb_append]; split_ifs with h
  · rfl
  · rw [mb_zeroes hz, mb_ge a i (by omega)]

theorem mb_padr (a : ByteArray) (n i : ℕ) : mb (a ++ ⟨Array.replicate n 0⟩) i = mb a i := by
  rw [mb_append]; split_ifs with h
  · rfl
  · rw [mb_replicate, mb_ge a i (by omega)]

/-- **`write`**: bytes `[d, d + len)` of the destination become those of the source from `sa` (zero past
its end); the others stay. -/
theorem mb_write (hz : ZeroesSpec) (src : ByteArray) (sa : ℕ) (dest : ByteArray) (d len : ℕ)
    (hb : d + len < 2 ^ 32) (i : ℕ) :
    mb (src.write sa dest d len) i = if d ≤ i ∧ i < d + len then mb src (sa + (i - d)) else mb dest i := by
  unfold ByteArray.write
  by_cases h0 : len = 0
  · rw [ite_eq_left h0, ite_eq_right (by omega)]
  rw [ite_eq_right h0]
  by_cases hs : sa ≥ src.size
  · rw [ite_eq_left hs]
    simp only []
    rw [zeroes_nat hz _ (by omega), mb_copySlice _ _ _ _ _ _ (by omega) (by rw [size_rep]; omega), mb_replicate]
    by_cases hi : d ≤ i ∧ i < d + len
    · rw [ite_eq_left hi, mb_ge src _ (by omega)]
      split_ifs <;> first | rfl | (rw [mb_ge]; omega)
    · rw [ite_eq_right hi]
      split_ifs <;> first | rfl | omega | (rw [mb_ge]; omega)
  · rw [ite_eq_right hs]
    simp only []
    rw [zeroes_nat hz _ (by omega), zeroes_nat hz _ (by omega),
      mb_copySlice _ _ _ _ _ _ (by rw [ByteArray.size_append, size_rep]; omega)
        (by rw [ByteArray.size_append, size_rep]; omega), mb_padr, mb_padr]
    by_cases hi : d ≤ i ∧ i < d + len
    · rw [ite_eq_left hi]
      split_ifs <;> first | omega | rfl | (rw [mb_ge, mb_ge] <;> omega) | (rw [mb_ge]; omega)
    · rw [ite_eq_right hi]
      split_ifs <;> first | rfl | omega | (rw [mb_ge, mb_ge] <;> omega) | (rw [mb_ge]; omega)

/-- Two byte arrays with the same size and bytes are equal. -/
theorem ba_ext (a b : ByteArray) (hs : a.size = b.size) (h : ∀ i, mb a i = mb b i) : a = b := by
  cases a with | mk a => cases b with | mk b =>
  congr 1
  apply Array.ext hs
  intro i h1 h2
  have := h i
  simp only [mb, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this

/-- The array of bytes `f 0, …, f (n - 1)`. -/
def ofFn (n : ℕ) (f : ℕ → UInt8) : ByteArray := ⟨((List.range n).map f).toArray⟩

theorem size_ofFn (n : ℕ) (f : ℕ → UInt8) : (ofFn n f).size = n := by
  simp [ofFn, ByteArray.size]

theorem mb_ofFn (n : ℕ) (f : ℕ → UInt8) (i : ℕ) : mb (ofFn n f) i = if i < n then f i else 0 := by
  simp only [mb, ofFn]
  split_ifs with h <;> simp [h]

theorem bv_natCast (n : ℕ) (h : n < 2 ^ 32) : ((n : BitVec System.Platform.numBits)).toNat = n := by
  rw [show ((n : BitVec System.Platform.numBits)) = BitVec.ofNat _ n from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) numBits_ge))]

theorem usize_sub (n k : ℕ) (hk : k ≤ n) (h : n < 2 ^ 32) :
    (USize.ofBitVec ((n : BitVec System.Platform.numBits) - (k : BitVec System.Platform.numBits))).toNat = n - k := by
  show ((n : BitVec System.Platform.numBits) - (k : BitVec System.Platform.numBits)).toNat = n - k
  have hw : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) numBits_ge
  rw [BitVec.toNat_sub, bv_natCast n h, bv_natCast k (by omega),
    show 2 ^ System.Platform.numBits - k + n = (n - k) + 2 ^ System.Platform.numBits by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **`readWithPadding`**: `n` bytes from `a`, zero past the end. -/
theorem readWithPadding_eq (hz : ZeroesSpec) (m : ByteArray) (a n : ℕ) (h : n < 2 ^ 32) :
    m.readWithPadding a n = ofFn n fun j ↦ mb m (a + j) := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [ite_eq_right (by omega)]
  simp only []
  have hr : (if a ≥ m.size then ByteArray.empty else m.extract a (a + min n m.size)).size ≤ n := by
    split_ifs <;> simp; omega
  apply ba_ext
  · rw [ByteArray.size_append, hz, size_rep, usize_sub _ _ hr h, size_ofFn]; omega
  intro i
  rw [mb_append, hz, mb_replicate, mb_ofFn]
  by_cases ha : a ≥ m.size
  · simp only [ite_eq_left ha, ByteArray.size_empty]
    rw [ite_eq_right (by omega)]
    split_ifs <;> first | rfl | (rw [mb_ge]; omega)
  · simp only [ite_eq_right ha, ByteArray.size_extract]
    by_cases hi : i < min (a + min n m.size) m.size - a
    · rw [ite_eq_left hi, mb_extract, ite_eq_left hi, ite_eq_left (by omega)]
    · rw [ite_eq_right hi]
      split_ifs <;> first | rfl | (rw [mb_ge]; omega)

theorem toList_loop (bs : ByteArray) : ∀ k i r, bs.size - i = k →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro k
  induction k with
  | zero =>
    intro i r hk
    have : bs.size = bs.data.size := rfl
    rw [ByteArray.toList.loop, ite_eq_right (by omega), List.drop_of_length_le (by simp; omega)]
    simp
  | succ k ih =>
    intro i r hk
    rw [ByteArray.toList.loop, ite_eq_left (by omega), ih (i + 1) _ (by omega)]
    have : bs.size = bs.data.size := rfl
    have hi : i < bs.data.toList.length := by simp; omega
    rw [List.reverse_cons, List.append_assoc]
    congr 1
    rw [← List.cons_getElem_drop_succ (h := hi)]
    simp only [ByteArray.get!, Array.getElem_toList]
    rw [getElem!_pos bs.data i (by simpa using hi)]; rfl

theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [ByteArray.toList, toList_loop bs _ 0 [] rfl]; simp

theorem mb_ofList (l : List UInt8) (i : ℕ) : mb ⟨l.toArray⟩ i = l.getD i 0 := by
  simp [mb, List.getD_eq_getElem?_getD]

/-- **`readBytes`**: `n` bytes from `start`, zero past the end (whatever the size of `start`). -/
theorem readBytes_eq (hz : ZeroesSpec) (src : ByteArray) (start n : ℕ) (h : n < 2 ^ 32) :
    src.readBytes start n = ofFn n fun j ↦ mb src (start + j) := by
  unfold ByteArray.readBytes
  simp only []
  split_ifs with hc
  · have hr : (src.copySlice start ByteArray.empty 0 n).size ≤ n := by
      rw [ByteArray.copySlice_eq_append]; simp; omega
    apply ba_ext
    · rw [ByteArray.size_append, hz, size_rep, usize_sub _ _ hr h, size_ofFn]; omega
    intro i
    rw [mb_append, hz, mb_replicate, mb_ofFn, ByteArray.copySlice_eq_append]
    simp only [mb_append, mb_extract, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_empty]
    split_ifs <;> first | rfl | omega | (congr 1; omega) | (rw [mb_ge]; omega) | simp_all
  · have hr : (⟨⟨(src.toList.drop start).take n⟩⟩ : ByteArray).size ≤ n := by
      simp [ByteArray.size]
    apply ba_ext
    · rw [ByteArray.size_append, hz, size_rep, usize_sub _ _ hr h, size_ofFn]; omega
    intro i
    rw [mb_append, hz, mb_replicate, mb_ofFn]
    have hl : ∀ j, mb ⟨⟨(src.toList.drop start).take n⟩⟩ j =
        if j < n then mb src (start + j) else 0 := by
      intro j
      rw [toList_eq]
      simp only [mb, List.getElem?_toArray, List.getElem?_take, List.getElem?_drop, Array.getElem?_toList]
      split_ifs <;> rfl
    rw [hl]
    have hsz : (⟨⟨(src.toList.drop start).take n⟩⟩ : ByteArray).size = min n (src.size - start) := by
      show ((src.toList.drop start).take n).length = _
      rw [toList_eq]; simp
    rw [hsz]
    split_ifs <;> first | rfl | omega | (rw [mb_ge]; omega)

end leanSphincs.EY
