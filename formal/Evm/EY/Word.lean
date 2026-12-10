import EvmYul.UInt256
import Evm.Yul

/-!
# EVMYulLean's words as `BitVec 256`

`tw a` is the word of a `UInt256`; each operation the verifier uses is the `BitVec` operation of our
semantics (`Evm.builtin`).
-/

namespace leanSphincs.EY
open EvmYul leanSphincs.Evm

theorem size_eq : UInt256.size = 2 ^ 256 := by decide

/-- The word of a `UInt256`. -/
def tw (a : UInt256) : Word := BitVec.ofNat 256 a.toNat

theorem toNat_lt (a : UInt256) : a.toNat < 2 ^ 256 := lt_of_lt_of_eq a.val.2 size_eq

theorem tw_toNat (a : UInt256) : (tw a).toNat = a.toNat := by
  simp only [tw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNat_lt a)

theorem tw_inj {a b : UInt256} (h : tw a = tw b) : a = b := by
  have := congrArg BitVec.toNat h
  rw [tw_toNat, tw_toNat] at this
  cases a; cases b; congr 1; exact Fin.ext this

theorem tw_eq_iff (a b : UInt256) : tw a = tw b ↔ a = b := ⟨tw_inj, fun h ↦ h ▸ rfl⟩

theorem tw_ofNat (n : ℕ) : tw (UInt256.ofNat n) = BitVec.ofNat 256 n := by
  apply BitVec.eq_of_toNat_eq
  simp [tw, UInt256.ofNat, UInt256.toNat, Id.run, size_eq]

theorem tw_mk (n : ℕ) (h : n < UInt256.size) : tw ⟨⟨n, h⟩⟩ = BitVec.ofNat 256 n := rfl

theorem tw_zero : tw ⟨0⟩ = 0 := by
  apply BitVec.eq_of_toNat_eq; simp [tw, UInt256.toNat]

private theorem ext' (a : UInt256) (w : Word) (h : a.toNat = w.toNat) : tw a = w := by
  apply BitVec.eq_of_toNat_eq; rw [tw_toNat, h]

theorem tw_add (a b : UInt256) : tw (UInt256.add a b) = tw a + tw b := by
  apply ext'; simp [UInt256.add, UInt256.toNat, BitVec.toNat_add, tw_toNat, Fin.val_add, size_eq]

theorem tw_sub (a b : UInt256) : tw (UInt256.sub a b) = tw a - tw b := by
  apply ext'; simp [UInt256.sub, UInt256.toNat, BitVec.toNat_sub, tw_toNat, Fin.sub_def, size_eq]

theorem tw_mul (a b : UInt256) : tw (UInt256.mul a b) = tw a * tw b := by
  apply ext'; simp [UInt256.mul, UInt256.toNat, BitVec.toNat_mul, tw_toNat, Fin.val_mul, size_eq]

theorem tw_land (a b : UInt256) : tw (UInt256.land a b) = tw a &&& tw b := by
  apply ext'; simp [UInt256.land, UInt256.toNat, BitVec.toNat_and, tw_toNat, Fin.land]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left a.val.2)

theorem tw_lor (a b : UInt256) : tw (UInt256.lor a b) = tw a ||| tw b := by
  apply ext'; simp [UInt256.lor, UInt256.toNat, BitVec.toNat_or, tw_toNat, Fin.lor]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_eq (Nat.or_lt_two_pow (toNat_lt a) (toNat_lt b)) size_eq.symm)

theorem tw_shl (a b : UInt256) : tw (flip UInt256.shiftLeft a b) = tw b <<< a.toNat := by
  apply ext'
  simp only [flip, UInt256.shiftLeft]
  rw [BitVec.toNat_shiftLeft, tw_toNat]
  split_ifs with h
  · show 0 = _
    have h' : 256 ≤ a.toNat := h
    rw [Nat.shiftLeft_eq, Nat.mod_eq_zero_of_dvd]
    exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 h') _
  · show (b.toNat <<< a.toNat) % UInt256.size = _
    rw [size_eq]

theorem tw_shr (a b : UInt256) : tw (flip UInt256.shiftRight a b) = tw b >>> a.toNat := by
  apply ext'
  simp only [flip, UInt256.shiftRight]
  rw [BitVec.toNat_ushiftRight, tw_toNat]
  split_ifs with h
  · show 0 = _
    have h' : 256 ≤ a.toNat := h
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
    exact lt_of_lt_of_le (toNat_lt b) (Nat.pow_le_pow_right (by norm_num) h')
  · show (b.toNat >>> a.toNat) % UInt256.size = _
    rw [size_eq, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) (toNat_lt b))]

theorem tw_bool (b : Bool) : tw (Bool.toUInt256 b) = if b then 1 else 0 := by
  cases b <;> simp [Bool.toUInt256, tw_ofNat]

theorem tw_lt (a b : UInt256) : tw (UInt256.lt a b) = if a.toNat < b.toNat then 1 else 0 := by
  rw [UInt256.lt, UInt256.fromBool, tw_bool]
  by_cases h : a.toNat < b.toNat
  · rw [ite_eq_left h, ite_eq_left (by simpa using (show a < b from h))]
  · rw [ite_eq_right h, ite_eq_right (by simpa using (show ¬ a < b from h))]

theorem tw_eq (a b : UInt256) : tw (UInt256.eq a b) = if tw a = tw b then 1 else 0 := by
  rw [UInt256.eq, UInt256.fromBool, tw_bool]
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right (by simpa using h), ite_eq_right (fun e ↦ h (tw_inj e))]

theorem beq_def : ∀ a b : UInt256, (a == b) = decide (a = b)
  | ⟨x⟩, ⟨y⟩ => by
    show (x == y) = _
    rw [Bool.eq_iff_iff]; simp

theorem tw_isZero (a : UInt256) : tw (UInt256.isZero a) = if tw a = 0 then 1 else 0 := by
  rw [UInt256.isZero, UInt256.fromBool, tw_bool, ← tw_zero]
  by_cases h : a = ⟨0⟩
  · subst h; simp [UInt256.eq0, beq_def]
  · rw [ite_eq_right (by simpa [UInt256.eq0, beq_def] using h), ite_eq_right (fun e ↦ h (tw_inj e))]

theorem tw_byte (a b : UInt256) :
    tw (UInt256.byteAt a b) =
      if a.toNat < 32 then BitVec.ofNat 256 (((tw b).bytes.getD a.toNat 0).toNat) else 0 := by
  unfold UInt256.byteAt
  by_cases h : a.toNat < 32
  · rw [ite_eq_right (show ¬ (⟨31⟩ : UInt256) < a from fun h' ↦ by
        have : 31 < a.toNat := h'
        omega), ite_eq_left h]
    have hl : a.toNat < (List.range 32).reverse.length := by simp; omega
    rw [Word.bytes, Spec.be, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_reverse (by simpa using hl)]
    simp only [List.length_range, List.getElem?_range (show 32 - 1 - a.toNat < 32 by omega), Option.map_some,
      Option.getD_some, tw_toNat]
    change tw (UInt256.land (flip UInt256.shiftRight (UInt256.ofNat ((31 - a.toNat) * 8)) b) ⟨⟨255, by rw [size_eq]; norm_num⟩⟩) = _
    rw [tw_land, tw_shr, tw_mk]
    have hs : (UInt256.ofNat ((31 - a.toNat) * 8)).toNat = (31 - a.toNat) * 8 := by
      simp [UInt256.ofNat, UInt256.toNat, Id.run, size_eq]; omega
    rw [hs]
    apply BitVec.eq_of_toNat_eq
    have hp : 2 ^ ((31 - a.toNat) * 8) = 256 ^ (32 - 1 - a.toNat) := by
      rw [show 32 - 1 - a.toNat = 31 - a.toNat by omega, pow_mul']; norm_num
    have h255 : (255 : ℕ) = 2 ^ 8 - 1 := by norm_num
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, tw_toNat, Nat.shiftRight_eq_div_pow,
      hp, UInt8.toNat_ofNat', Nat.toUInt8_eq]
    change b.toNat % 2 ^ 256 / 256 ^ (32 - 1 - a.toNat) &&& 255 = _
    rw [Nat.mod_eq_of_lt (toNat_lt b), h255, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (a := b.toNat / 256 ^ (32 - 1 - a.toNat) % 2 ^ 8) (b := 2 ^ 256)
        (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]
  · rw [ite_eq_left (show (⟨31⟩ : UInt256) < a from by
        show 31 < a.toNat
        omega), ite_eq_right h, tw_zero]

end leanSphincs.EY
