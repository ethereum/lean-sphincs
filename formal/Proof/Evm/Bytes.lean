module

public import Proof.Evm.Blocks

@[expose] public section

/-! The byte views of the words of `Proof/Evm/Blocks.lean`: `bytes`, `word`, `high`, `load` and `hash`
against `be` and `toNat`, and `finish` as a comparison of the high 20 bytes. -/

namespace leanSphincs.Evm
open Spec

theorem length_be (n x : ℕ) : (be n x).length = n := by simp [be]

theorem getElem_be (n x j : ℕ) (hj : j < (be n x).length) :
    (be n x)[j] = (x / 256 ^ (n - 1 - j)).toUInt8 := by
  simp only [be, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]

theorem be_succ (n x : ℕ) : be (n + 1) x = be n (x / 256) ++ [x.toUInt8] := by
  apply List.ext_getElem
  · simp [length_be]
  · intro j h₁ h₂
    rw [getElem_be]
    by_cases hj : j < n
    · rw [List.getElem_append_left (by simpa [length_be] using hj), getElem_be,
        Nat.div_div_eq_div_mul, ← pow_succ']
      congr 3
      omega
    · have : j = n := by simp [length_be] at h₁; omega
      subst this
      rw [List.getElem_append_right (by simp [length_be])]
      simp

theorem toNat_snoc (l : Bytes) (b : UInt8) : toNat (l ++ [b]) = 256 * toNat l + b.toNat := by
  simp [toNat, List.foldl_append]

theorem toNat_be (n x : ℕ) : toNat (be n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [be, toNat, Nat.mod_one]
  | succ n ih =>
    rw [be_succ, toNat_snoc, ih, pow_succ', Nat.mod_mul]
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    omega

theorem be_toNat (bs : Bytes) : be bs.length (toNat bs) = bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton, be_succ, toNat_snoc]
    have hb := b.toNat_lt
    have h₁ : (256 * toNat l + b.toNat) / 256 = toNat l := by omega
    have h₂ : (256 * toNat l + b.toNat).toUInt8 = b := by
      apply UInt8.toNat_inj.mp
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    rw [h₁, h₂, ih]

theorem be_mod (n x : ℕ) : be n (x % 256 ^ n) = be n x := by
  have := be_toNat (be n x)
  rwa [length_be, toNat_be] at this

theorem be_inj (n x y : ℕ) (hx : x < 256 ^ n) (hy : y < 256 ^ n) : be n x = be n y ↔ x = y := by
  constructor
  · intro h
    have := congrArg toNat h
    rwa [toNat_be, toNat_be, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · rintro rfl; rfl

theorem drop_take_be (n x a c : ℕ) (h : a + c ≤ n) :
    ((be n x).drop a).take c = be c (x / 256 ^ (n - a - c)) := by
  apply List.ext_getElem
  · simp [length_be]; omega
  · intro j h₁ h₂
    rw [List.getElem_take, List.getElem_drop, getElem_be, getElem_be, Nat.div_div_eq_div_mul,
      ← pow_add]
    simp only [List.length_take, List.length_drop, length_be] at h₁
    congr 3
    omega

theorem bytes_word (bs : Bytes) (h : bs.length = 32) : bytes (word bs) = bs := by
  rw [bytes, word, BitVec.toNat_ofNat, show 2 ^ 256 = 256 ^ 32 by norm_num, be_mod, ← h, be_toNat]

theorem word_bytes (p : Wd) : word (bytes p) = p := by
  apply BitVec.eq_of_toNat_eq
  rw [word, bytes, BitVec.toNat_ofNat, toNat_be, show 256 ^ 32 = 2 ^ 256 by norm_num,
    Nat.mod_eq_of_lt p.isLt, Nat.mod_eq_of_lt p.isLt]

theorem length_bytes (p : Wd) : (bytes p).length = 32 := length_be _ _

theorem length_high (p : Wd) : (high p).length = 20 := by simp [high, length_bytes]

theorem high_load (sig : Bytes) (off : ℕ) (h : off + 20 ≤ sig.length) :
    high (load sig off) = (sig.drop off).take 20 := by
  have hl : ((sig.drop off).take 32 ++ List.replicate (32 - (sig.drop off).length) 0).length = 32 := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate]
    omega
  rw [high, load, bytes_word _ hl, List.take_append_of_le_length (by simp; omega), List.take_take]
  rfl

theorem bytes_hash (H : Hashes Id) (hH : Sized H) (bs : Bytes) :
    bytes (hash H bs) = H.keccak256 bs := bytes_word _ (hH bs)

theorem high_hash (H : Hashes Id) (hH : Sized H) (bs : Bytes) :
    high (hash H bs) = (H.keccak256 bs).take 20 := by
  rw [high, bytes_hash H hH]

theorem bytes_slice (p : Wd) (off count : ℕ) (h : off + count ≤ 32) :
    ((bytes p).drop off).take count = be count (p.toNat / 256 ^ (32 - off - count)) :=
  drop_take_be _ _ _ _ h

theorem high_eq_be (p : Wd) : high p = be 20 (p.toNat / 256 ^ 12) := by
  have := bytes_slice p 0 20 (by omega)
  rwa [List.drop_zero] at this

theorem high_eq_iff (v r : Wd) : high v = high r ↔ v >>> 96 = r >>> 96 := by
  have hlt : ∀ w : Wd, w.toNat / 256 ^ 12 < 256 ^ 20 := fun w => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact w.isLt
  rw [high_eq_be, high_eq_be, be_inj _ _ _ (hlt v) (hlt r), ← BitVec.toNat_inj,
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, show (256 : ℕ) ^ 12 = 2 ^ 96 by norm_num]

theorem mask_eq : (0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000 : Wd) =
    BitVec.allOnes 256 <<< 96 := by
  decide +kernel

theorem and_mask_iff (v r : Wd) :
    v &&& (BitVec.allOnes 256 <<< 96) = r ↔ r <<< 160 = 0 ∧ v >>> 96 = r >>> 96 := by
  constructor
  · rintro rfl
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]
      by_cases h : i < 160
      · simp [h]
      · simp [h]; omega
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_allOnes]
      by_cases h : 96 + i < 256 <;> simp [h]
      · omega
      · simp [BitVec.getLsbD_of_ge v (96 + i) (by omega)]
  · rintro ⟨h₁, h₂⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
    by_cases h : i < 96
    · have := congrArg (BitVec.getLsbD · (i + 160)) h₁
      simp only [BitVec.getLsbD_shiftLeft, Nat.add_sub_cancel] at this
      simp only [show i + 160 < 256 by omega, show ¬ i + 160 < 160 by omega, decide_true,
        decide_false, Bool.not_false, Bool.true_and] at this
      rw [this]
      simp [h]
    · have := congrArg (BitVec.getLsbD · (i - 96)) h₂
      simp only [BitVec.getLsbD_ushiftRight, show 96 + (i - 96) = i by omega] at this
      rw [this]
      simp [h, hi]; omega

theorem finish_eq (p r n v : Wd) :
    finish p r n v = (decide (p <<< 160 = 0 ∧ r <<< 160 = 0 ∧ n <<< 64 = 0) &&
      (high v == high r)) := by
  have hor : ∀ x y : Wd, x ||| y = 0 ↔ x = 0 ∧ y = 0 := fun _ _ => BitVec.or_eq_zero_iff
  rw [finish, mask_eq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hor, and_mask_iff, high_eq_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨⟨h₁, h₃, h₂⟩, h₄⟩
  · rintro ⟨⟨h₁, h₃, h₂⟩, h₄⟩
    exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩

end leanSphincs.Evm
