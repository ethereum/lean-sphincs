import Evm.Proof.Exec

/-!
# Big-endian byte strings and numbers
-/

namespace leanSphincs.Evm

theorem toNat_append (a b : Bytes) : Spec.toNat (a ++ b) = Spec.toNat a * 256 ^ b.length + Spec.toNat b := by
  induction b using List.reverseRecOn with
  | nil => simp [Spec.toNat]
  | append_singleton b x ih =>
    rw [← List.append_assoc, toNat_concat, toNat_concat, ih, List.length_append, List.length_singleton, pow_succ]; ring

theorem toNat_be (n x : ℕ) : Spec.toNat (Spec.be n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [Spec.be, Spec.toNat, Nat.mod_one]
  | succ n ih =>
    have hb : (x.toUInt8).toNat = x % 256 := by simp [Nat.toUInt8]
    rw [be_succ, toNat_concat, ih, hb, pow_succ, mul_comm (256 ^ n), Nat.mod_mul]; ring

theorem be_add (a b x : ℕ) : Spec.be (a + b) x = Spec.be a (x / 256 ^ b) ++ Spec.be b x := by
  induction b generalizing x with
  | zero => simp [Spec.be]
  | succ b ih =>
    rw [← Nat.add_assoc, be_succ, ih, be_succ, List.append_assoc, Nat.div_div_eq_div_mul, ← pow_succ']

theorem mask_shift (x k s : ℕ) : x &&& ((2 ^ k - 1) * 2 ^ s) = x / 2 ^ s % 2 ^ k * 2 ^ s := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftRight_eq_div_pow, Nat.testBit_and,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases h : s ≤ i
  · simp only [h, decide_true, Bool.true_and]
    rw [Nat.add_sub_cancel' h]; cases x.testBit i <;> simp
  · simp [h]

theorem length_be (n x : ℕ) : (Spec.be n x).length = n := by simp [Spec.be]

theorem take_bytes (h : Word) (k : ℕ) (hk : k ≤ 32) :
    h.bytes.take k = Spec.be k (h.toNat / 256 ^ (32 - k)) := by
  rw [Word.bytes, show 32 = k + (32 - k) by omega, be_add, List.take_left' (length_be _ _),
    Nat.add_sub_cancel_left]

/-- Keeping the top 18 bytes of a word. -/
theorem and_top18 (h : Word) :
    h &&& BitVec.ofNat 256 ((2 ^ 144 - 1) * 2 ^ 112) = ofBytes (h.bytes.take 18 ++ List.replicate 14 0) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (2 ^ 144 - 1) * 2 ^ 112 < 2 ^ 256 := by norm_num
  have hz : Spec.toNat (List.replicate 14 (0 : UInt8)) = 0 := rfl
  have hx := h.isLt
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, mask_shift, ofBytes, BitVec.toNat_ofNat,
    toNat_append, hz, take_bytes h 18 (by omega), toNat_be, List.length_replicate, Nat.add_zero,
    show (256 : ℕ) ^ (32 - 18) = 2 ^ 112 by norm_num, show (256 : ℕ) ^ 18 = 2 ^ 144 by norm_num]
  symm; apply Nat.mod_eq_of_lt
  have := Nat.mod_lt (h.toNat / 2 ^ 112) (show 0 < 2 ^ 144 by positivity)
  calc h.toNat / 2 ^ 112 % 2 ^ 144 * 2 ^ 112 < 2 ^ 144 * 2 ^ 112 :=
        Nat.mul_lt_mul_of_pos_right this (by positivity)
    _ = 2 ^ 256 := by norm_num

theorem be_mod (n x : ℕ) : Spec.be n (x % 256 ^ n) = Spec.be n x := by
  have h := be_toNat (Spec.be n x)
  rw [length_be, toNat_be] at h
  exact h

theorem be_split (a b h l : ℕ) (hl : l < 256 ^ b) :
    Spec.be (a + b) (h * 256 ^ b + l) = Spec.be a h ++ Spec.be b l := by
  have hp : 0 < 256 ^ b := by positivity
  rw [be_add, ← be_mod b, show h * 256 ^ b + l = l + h * 256 ^ b by ring, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hl, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hl, Nat.zero_add]

/-- The number of an address. -/
def adrsNat (L tree typ kp w2 w3 : ℕ) : ℕ :=
  L * 2 ^ 168 + tree * 2 ^ 104 + typ * 2 ^ 96 + kp * 2 ^ 64 + w2 * 2 ^ 32 + w3

theorem be_adrs (L tree typ kp w2 w3 : ℕ) (hL : L < 2 ^ 8) (ht : tree < 2 ^ 64) (hy : typ < 2 ^ 8)
    (hk : kp < 2 ^ 32) (h2 : w2 < 2 ^ 32) (h3 : w3 < 2 ^ 32) :
    Spec.be 22 (adrsNat L tree typ kp w2 w3) = Spec.adrs L tree typ kp w2 w3 := by
  have e : adrsNat L tree typ kp w2 w3 =
      ((((L * 256 ^ 8 + tree) * 256 ^ 1 + typ) * 256 ^ 4 + kp) * 256 ^ 4 + w2) * 256 ^ 4 + w3 := by
    simp only [adrsNat]; ring
  rw [e, show 22 = 18 + 4 by rfl, be_split _ _ _ _ (by omega), show 18 = 14 + 4 by rfl,
    be_split _ _ _ _ (by omega), show 14 = 10 + 4 by rfl, be_split _ _ _ _ (by omega),
    show 10 = 9 + 1 by rfl, be_split _ _ _ _ (by omega), show 9 = 1 + 8 by rfl, be_split _ _ _ _ (by omega)]
  simp only [Spec.adrs, List.append_assoc]

/-- The 8 bytes before an address word and the word are `P ‖ address`. -/
theorem addr_bytes (P : Bytes) (hP : P.length = 18) (L tree typ kp w2 w3 : ℕ) (hL : L < 2 ^ 8)
    (ht : tree < 2 ^ 64) (hy : typ < 2 ^ 8) (hk : kp < 2 ^ 32) (h2 : w2 < 2 ^ 32) (h3 : w3 < 2 ^ 32)
    (w : Word) (hw : w.toNat = Spec.toNat (P.drop 8) * 2 ^ 176 + adrsNat L tree typ kp w2 w3) :
    P.take 8 ++ w.bytes = P ++ Spec.adrs L tree typ kp w2 w3 := by
  have ha : adrsNat L tree typ kp w2 w3 < 256 ^ 22 := by simp only [adrsNat]; omega
  rw [Word.bytes, hw, show 32 = 10 + 22 by rfl, show (2 : ℕ) ^ 176 = 256 ^ 22 by norm_num,
    be_split _ _ _ _ ha, be_adrs _ _ _ _ _ _ hL ht hy hk h2 h3,
    show 10 = (P.drop 8).length by simp [hP], be_toNat, ← List.append_assoc, List.take_append_drop]

theorem shl_shl (x a b : ℕ) : x <<< (a + b) = (x <<< a) <<< b := by
  simp only [Nat.shiftLeft_eq, pow_add, mul_assoc]

theorem or_shift (a b k : ℕ) (hb : b < 2 ^ k) : a <<< k ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

/-- An address word with its fields or-ed in, as the contract builds it. -/
def awN (T L tree typ kp w2 w3 : ℕ) : ℕ :=
  T <<< 176 ||| L <<< 168 ||| tree <<< 104 ||| typ <<< 96 ||| kp <<< 64 ||| w2 <<< 32 ||| w3

theorem awN_eq (T L tree typ kp w2 w3 : ℕ) (hL : L < 2 ^ 8) (ht : tree < 2 ^ 64) (hy : typ < 2 ^ 8)
    (hk : kp < 2 ^ 32) (h2 : w2 < 2 ^ 32) (h3 : w3 < 2 ^ 32) :
    awN T L tree typ kp w2 w3 = T * 2 ^ 176 + adrsNat L tree typ kp w2 w3 := by
  have e1 : T <<< 176 ||| L <<< 168 = (T * 2 ^ 8 + L) <<< 168 := by
    rw [show T <<< 176 = (T <<< 8) <<< 168 by rw [← shl_shl], ← Nat.shiftLeft_or_distrib,
      or_shift _ _ _ hL]
  have e2 : (T * 2 ^ 8 + L) <<< 168 ||| tree <<< 104 = ((T * 2 ^ 8 + L) * 2 ^ 64 + tree) <<< 104 := by
    rw [show (T * 2 ^ 8 + L) <<< 168 = ((T * 2 ^ 8 + L) <<< 64) <<< 104 by rw [← shl_shl],
      ← Nat.shiftLeft_or_distrib, or_shift _ _ _ ht]
  have e3 : ((T * 2 ^ 8 + L) * 2 ^ 64 + tree) <<< 104 ||| typ <<< 96 =
      (((T * 2 ^ 8 + L) * 2 ^ 64 + tree) * 2 ^ 8 + typ) <<< 96 := by
    rw [show ((T * 2 ^ 8 + L) * 2 ^ 64 + tree) <<< 104 = (((T * 2 ^ 8 + L) * 2 ^ 64 + tree) <<< 8) <<< 96 by
      rw [← shl_shl], ← Nat.shiftLeft_or_distrib, or_shift _ _ _ hy]
  have e4 : ∀ X, X <<< 96 ||| kp <<< 64 = (X * 2 ^ 32 + kp) <<< 64 := fun X ↦ by
    rw [show X <<< 96 = (X <<< 32) <<< 64 by rw [← shl_shl], ← Nat.shiftLeft_or_distrib,
      or_shift _ _ _ hk]
  have e5 : ∀ X, X <<< 64 ||| w2 <<< 32 = (X * 2 ^ 32 + w2) <<< 32 := fun X ↦ by
    rw [show X <<< 64 = (X <<< 32) <<< 32 by rw [← shl_shl], ← Nat.shiftLeft_or_distrib,
      or_shift _ _ _ h2]
  rw [awN, e1, e2, e3, e4, e5, or_shift _ _ _ h3, adrsNat]
  ring

end leanSphincs.Evm
