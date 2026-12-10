import Evm.Proof.Wots

/-!
# The digit sum

`wots` checks that the 36 digits sum to 340 with three SWAR steps: add the nibbles in pairs, the bytes
in pairs, and sum the 9 resulting 16-bit lanes with one multiplication. Each step is a sum of lanes
that never carries into the next lane.
-/

namespace leanSphincs.Evm

open Finset

/-- A mask of `r` lanes of `w` one bits, `p` bits apart. -/
def laneMask (w p : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => (2 ^ w - 1) + 2 ^ p * laneMask w p r

theorem land_split (k a b A B : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a + 2 ^ k * A) &&& (b + 2 ^ k * B) = (a &&& b) + 2 ^ k * (A &&& B) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hab : (a &&& b) < 2 ^ k := lt_of_le_of_lt Nat.and_le_left ha
  rw [add_comm a, add_comm b, add_comm (a &&& b), Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hab]
  split_ifs <;> simp [Nat.testBit_and]

/-- Masking with lanes keeps the lanes. -/
theorem land_laneMask (w p : ℕ) (hw : w ≤ p) :
    ∀ (r y : ℕ), y &&& laneMask w p r = ∑ k ∈ range r, y / 2 ^ (p * k) % 2 ^ w * 2 ^ (p * k)
  | 0, y => by simp [laneMask]
  | r + 1, y => by
    have hy : y = y % 2 ^ p + 2 ^ p * (y / 2 ^ p) := (Nat.mod_add_div y _).symm
    have h1 : 2 ^ w - 1 < 2 ^ p := lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos)
      (Nat.pow_le_pow_right two_pos hw)
    rw [laneMask, hy, land_split p _ _ _ _ (Nat.mod_lt _ (by positivity)) h1, land_laneMask w p hw r,
      sum_range_succ', Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw),
      mul_sum]
    rw [← hy]
    simp only [pow_zero, mul_zero, Nat.div_one, mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intro k _
    rw [Nat.div_div_eq_div_mul, ← pow_add, show p + p * k = p * (k + 1) by ring]
    ring

theorem sum_split (B : ℕ) (e : ℕ → ℕ) (r : ℕ) :
    ∑ k ∈ range (r + 1), e k * B ^ k = e 0 + B * ∑ k ∈ range r, e (k + 1) * B ^ k := by
  rw [sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · apply sum_congr rfl; intro k _; ring

/-- Digits of a number with small digits. -/
theorem digit_sum (B : ℕ) (hB : 0 < B) (e : ℕ → ℕ) (he : ∀ k, e k < B) :
    ∀ (r j : ℕ), (∑ k ∈ range r, e k * B ^ k) / B ^ j % B = if j < r then e j else 0
  | 0, j => by simp
  | r + 1, 0 => by
    rw [sum_split, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (he 0)]; simp
  | r + 1, j + 1 => by
    rw [sum_split, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt (he 0), zero_add, digit_sum B hB (fun k ↦ e (k + 1)) (fun k ↦ he _) r j]
    simp

theorem M4_eq : M4 = laneMask 4 8 18 := by decide
theorem M8_eq : M8 = laneMask 8 16 9 := by decide

/-- Step 1: the nibbles added in pairs, one byte lane each. -/
theorem swar1 (x : ℕ) :
    (x &&& M4) + (x / 16 &&& M4) =
      ∑ k ∈ range 18, (x / 16 ^ (2 * k) % 16 + x / 16 ^ (2 * k + 1) % 16) * 256 ^ k := by
  rw [M4_eq, land_laneMask 4 8 (by omega), land_laneMask 4 8 (by omega), ← sum_add_distrib]
  apply sum_congr rfl; intro k _
  rw [Nat.div_div_eq_div_mul]
  have e1 : (2 : ℕ) ^ (8 * k) = 16 ^ (2 * k) := by rw [show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_mul]; ring_nf
  have e2 : 16 * (2 : ℕ) ^ (8 * k) = 16 ^ (2 * k + 1) := by rw [e1, pow_succ]; ring
  have e3 : (2 : ℕ) ^ (8 * k) = 256 ^ k := by rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← pow_mul]
  rw [e2, ← e3, e1]; norm_num; ring

/-- Step 2: the byte lanes added in pairs, one 16-bit lane each. -/
theorem swar2 (e : ℕ → ℕ) (he : ∀ k, e k < 256) (d1 : ℕ) (hd : d1 = ∑ k ∈ range 18, e k * 256 ^ k) :
    (d1 &&& M8) + (d1 / 256 &&& M8) = ∑ m ∈ range 9, (e (2 * m) + e (2 * m + 1)) * 65536 ^ m := by
  rw [M8_eq, land_laneMask 8 16 (by omega), land_laneMask 8 16 (by omega), ← sum_add_distrib]
  apply sum_congr rfl; intro m hm
  simp only [mem_range] at hm
  have e1 : (2 : ℕ) ^ (16 * m) = 256 ^ (2 * m) := by rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← pow_mul]; ring_nf
  have e2 : (2 : ℕ) ^ (16 * m) = 65536 ^ m := by rw [show (65536 : ℕ) = 2 ^ 16 by rfl, ← pow_mul]
  rw [Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 8 = 256 by rfl, e1,
    show 256 * 256 ^ (2 * m) = 256 ^ (2 * m + 1) by ring, hd, digit_sum 256 (by omega) e he,
    digit_sum 256 (by omega) e he, ite_eq_left (by omega), ite_eq_left (by omega), ← e1, e2]
  ring

/-- Step 3: the 9 lanes summed by one multiplication, read from lane 8. -/
theorem swar3 (u : ℕ → ℕ) (hu : ∀ m, u m ≤ 60) :
    (∑ m ∈ range 9, u m * 65536 ^ m) * ONES % 2 ^ 256 / 2 ^ 128 % 2 ^ 16 = ∑ m ∈ range 9, u m := by
  set c : ℕ → ℕ := fun t ↦ ∑ m ∈ range 9, if m ≤ t ∧ t < m + 9 then u m else 0
  have hc : ∀ t, c t < 65536 := by
    intro t
    calc c t ≤ ∑ m ∈ range 9, 60 := sum_le_sum fun m _ ↦ by split_ifs <;> simp [hu m]
      _ < 65536 := by simp
  have hprod : (∑ m ∈ range 9, u m * 65536 ^ m) * ONES = ∑ t ∈ range 17, c t * 65536 ^ t := by
    simp only [c, ONES, sum_range_succ, sum_range_zero]
    norm_num
    ring
  have hmod : ∀ y : ℕ, y % 2 ^ 256 / 2 ^ 128 % 2 ^ 16 = y / 2 ^ 128 % 2 ^ 16 := by
    intro y
    rw [show (2 : ℕ) ^ 256 = 2 ^ 128 * 2 ^ 128 by norm_num, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (by norm_num)]
  rw [hmod, hprod, show (2 : ℕ) ^ 128 = 65536 ^ 8 by norm_num,
    show (2 : ℕ) ^ 16 = 65536 by rfl, digit_sum 65536 (by omega) c hc, ite_eq_left (by omega)]
  simp only [c]
  apply sum_congr rfl; intro m hm; simp at hm; rw [ite_eq_left (by omega)]

theorem M4_lt : M4 < 2 ^ 256 := by decide
theorem M8_lt : M8 < 2 ^ 256 := by decide
theorem ONES_lt : ONES < 2 ^ 256 := by decide

/-- The sum of the 36 digits of a word, 4 bits each from the top. -/
def digitSum (D : Word) : ℕ := ∑ i ∈ range 36, D.toNat / 2 ^ (252 - 4 * i) % 16

theorem regroup (x : ℕ) :
    ∑ m ∈ range 9, ((x / 16 ^ (2 * (2 * m)) % 16 + x / 16 ^ (2 * (2 * m) + 1) % 16) +
      (x / 16 ^ (2 * (2 * m + 1)) % 16 + x / 16 ^ (2 * (2 * m + 1) + 1) % 16)) =
    ∑ j ∈ range 36, x / 16 ^ j % 16 := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  ring

theorem reflect (n : ℕ) : ∑ j ∈ range 36, n / 2 ^ 112 / 16 ^ j % 16 =
    ∑ i ∈ range 36, n / 2 ^ (252 - 4 * i) % 16 := by
  rw [← sum_range_reflect]
  apply sum_congr rfl; intro i hi; simp at hi
  rw [Nat.div_div_eq_div_mul, show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_mul, ← pow_add,
    show 112 + 4 * (36 - 1 - i) = 252 - 4 * i by omega]

/-- The word operations of the digit sum, as operations on numbers. -/
theorem sumWord_toNat (D : Word) (x : ℕ) (hx : x = D.toNat / 2 ^ 112)
    (hb1 : (x &&& M4) + (x / 16 &&& M4) < 2 ^ 256)
    (hb2 : (((x &&& M4) + (x / 16 &&& M4)) &&& M8) + (((x &&& M4) + (x / 16 &&& M4)) / 256 &&& M8) < 2 ^ 256) :
    (((((D >>> 112 &&& BitVec.ofNat 256 M4) + ((D >>> 112 >>> 4) &&& BitVec.ofNat 256 M4) &&&
      BitVec.ofNat 256 M8) + ((((D >>> 112 &&& BitVec.ofNat 256 M4) + ((D >>> 112 >>> 4) &&&
      BitVec.ofNat 256 M4)) >>> 8) &&& BitVec.ofNat 256 M8)) * BitVec.ofNat 256 ONES) >>> 128 &&&
      0xffff#256).toNat =
    ((((x &&& M4) + (x / 16 &&& M4)) &&& M8) + (((x &&& M4) + (x / 16 &&& M4)) / 256 &&& M8)) * ONES
      % 2 ^ 256 / 2 ^ 128 % 2 ^ 16 := by
  subst hx
  have a0 : (D >>> 112).toNat = D.toNat / 2 ^ 112 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have a1 : (D >>> 112 >>> 4).toNat = D.toNat / 2 ^ 112 / 16 := by
    rw [BitVec.toNat_ushiftRight, a0, Nat.shiftRight_eq_div_pow]
  have m4 : (BitVec.ofNat 256 M4).toNat = M4 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt M4_lt]
  have m8 : (BitVec.ofNat 256 M8).toNat = M8 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt M8_lt]
  have o1 : (BitVec.ofNat 256 ONES).toNat = ONES := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ONES_lt]
  have w1 : ((D >>> 112 &&& BitVec.ofNat 256 M4) + (D >>> 112 >>> 4 &&& BitVec.ofNat 256 M4)).toNat =
      (D.toNat / 2 ^ 112 &&& M4) + (D.toNat / 2 ^ 112 / 16 &&& M4) := by
    rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, a0, a1, m4, Nat.mod_eq_of_lt hb1]
  have w1' : (((D >>> 112 &&& BitVec.ofNat 256 M4) + (D >>> 112 >>> 4 &&& BitVec.ofNat 256 M4)) >>> 8).toNat =
      ((D.toNat / 2 ^ 112 &&& M4) + (D.toNat / 2 ^ 112 / 16 &&& M4)) / 256 := by
    rw [BitVec.toNat_ushiftRight, w1, Nat.shiftRight_eq_div_pow]
  have ff : (0xffff#256).toNat = 2 ^ 16 - 1 := rfl
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_and,
    BitVec.toNat_and, w1, w1', m8, o1, ff, Nat.mod_eq_of_lt hb2, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]

theorem sumWord_eq (D : Word) : sumWord D = if digitSum D = 340 then 1 else 0 := by
  set x := D.toNat / 2 ^ 112 with hx
  have hx144 : x < 2 ^ 144 := by have := D.isLt; omega
  set e : ℕ → ℕ := fun k ↦ x / 16 ^ (2 * k) % 16 + x / 16 ^ (2 * k + 1) % 16
  have he : ∀ k, e k < 256 := fun k ↦ by simp only [e]; omega
  have hd1 : (x &&& M4) + (x / 16 &&& M4) = ∑ k ∈ range 18, e k * 256 ^ k := swar1 x
  have hb1 : (x &&& M4) + (x / 16 &&& M4) < 2 ^ 256 := by
    have := Nat.and_le_right (n := x) (m := M4); have := Nat.and_le_right (n := x / 16) (m := M4)
    have := M4_lt; unfold M4 at *; omega
  set d1 := (x &&& M4) + (x / 16 &&& M4)
  have hd2 := swar2 e he d1 hd1
  have hb2 : (d1 &&& M8) + (d1 / 256 &&& M8) < 2 ^ 256 := by
    have := Nat.and_le_right (n := d1) (m := M8); have := Nat.and_le_right (n := d1 / 256) (m := M8)
    unfold M8 at *; omega
  have h3 := swar3 (fun m ↦ e (2 * m) + e (2 * m + 1)) (fun m ↦ by simp only [e]; omega)
  have hsum : ∑ m ∈ range 9, (e (2 * m) + e (2 * m + 1)) = digitSum D := by
    simp only [e]; rw [regroup, hx, reflect]; rfl
  have hval : (((((D >>> 112 &&& BitVec.ofNat 256 M4) + ((D >>> 112 >>> 4) &&& BitVec.ofNat 256 M4) &&&
      BitVec.ofNat 256 M8) + ((((D >>> 112 &&& BitVec.ofNat 256 M4) + ((D >>> 112 >>> 4) &&&
      BitVec.ofNat 256 M4)) >>> 8) &&& BitVec.ofNat 256 M8)) * BitVec.ofNat 256 ONES) >>> 128 &&&
      0xffff#256).toNat = digitSum D := by
    rw [sumWord_toNat D x hx hb1 hb2, hd2, h3, hsum]
  unfold sumWord sumD
  by_cases h : digitSum D = 340
  · rw [ite_eq_left h, ite_eq_left]; apply BitVec.eq_of_toNat_eq; rw [hval, h]; rfl
  · rw [ite_eq_right h, ite_eq_right]; intro h'; apply h; rw [← hval, h']; rfl

end leanSphincs.Evm
