module

public import Proof.Evm.Fields

@[expose] public section

/-! The addresses the verifier builds are the spec's `P ‖ ADRSc`, and its digest fields are the
spec's hypertree index and FORS indices. -/

namespace leanSphincs.Evm
open Spec

/-! ### Big-endian bytes -/

private theorem be_length (w x : ℕ) : (be w x).length = w := by simp [be]

private theorem be_add (a b x : ℕ) : be (a + b) x = be a (x / 256 ^ b) ++ be b x := by
  simp only [be]
  rw [Nat.add_comm a b, List.range_add, List.reverse_append, List.map_append, List.map_reverse,
    List.map_map, ← List.map_reverse]
  congr 2
  funext i
  simp [Nat.pow_add, Nat.div_div_eq_div_mul]

private theorem be_congr (w x y : ℕ) (h : x % 2 ^ (8 * w) = y % 2 ^ (8 * w)) : be w x = be w y := by
  simp only [be]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  have key : ∀ u : ℕ, u / 256 ^ i % 256 = u % 2 ^ (8 * w) / 256 ^ i % 256 := by
    intro u
    apply Nat.eq_of_testBit_eq
    intro j
    have e : (256 : ℕ) ^ i = 2 ^ (8 * i) := by rw [Nat.pow_mul]
    rw [e, show (256 : ℕ) = 2 ^ 8 by norm_num]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hj : j < 8
    · simp [hj]; intro; omega
    · simp [hj]
  apply UInt8.toNat_inj.mp
  simp [Nat.toUInt8, UInt8.toNat_ofNat']
  rw [key x, key y, h]

private theorem be32_split (x : ℕ) : be 32 x = be 10 (x / 256^22) ++ (be 1 (x / 256^21) ++
    (be 8 (x/256^13) ++ (be 1 (x/256^12) ++ (be 4 (x/256^8) ++ (be 4 (x/256^4) ++ be 4 x))))) := by
  rw [be_add 10 22 x, be_add 1 21 x, be_add 8 13 x, be_add 1 12 x, be_add 4 8 x, be_add 4 4 x]

/-- The number of a byte string, split. -/
private theorem foldl_shift (y : Bytes) (n : ℕ) :
    y.foldl (fun n byte ↦ 256 * n + byte.toNat) n = n * 256 ^ y.length + toNat y := by
  induction y generalizing n with
  | nil => simp [toNat]
  | cons b y ih =>
    simp only [List.foldl_cons, toNat, List.length_cons] at ih ⊢
    rw [ih, ih (256 * 0 + b.toNat), Nat.pow_succ]
    ring

private theorem toNat_append (x y : Bytes) : toNat (x ++ y) = toNat x * 256 ^ y.length + toNat y := by
  rw [toNat, List.foldl_append, foldl_shift]; rfl

private theorem toNat_lt (x : Bytes) : toNat x < 256 ^ x.length := by
  induction x with
  | nil => simp [toNat]
  | cons b y ih =>
    rw [show b :: y = [b] ++ y from rfl, toNat_append]
    have hb : toNat [b] < 256 := by simp [toNat]; exact b.toNat_lt
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.pow_add] at ih ⊢
    nlinarith

private theorem be_toNat (x : Bytes) : be x.length (toNat x) = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.length_append, List.length_singleton, be_add, toNat_append]
    have hb : toNat [b] = b.toNat := by simp [toNat]
    have hb' := b.toNat_lt
    simp only [List.length_singleton, pow_one, hb]
    rw [show (toNat xs * 256 + b.toNat) / 256 = toNat xs by omega, ih]
    simp [be, Nat.toUInt8, UInt8.ofNat_toNat]

/-! ### Addresses -/

/-- `header p a` is `P ‖ ADRSc` when the fields of `a` are those of the address. -/
private theorem header_fields (p a : Wd) (l tree typ leaf z i : ℕ)
    (h0 : a.toNat / 2^176 % 2^80 = p.toNat / 2^96 % 2^80)
    (h1 : a.toNat / 2^168 % 2^8 = l) (h2 : a.toNat / 2^104 % 2^64 = tree)
    (h3 : a.toNat / 2^96 % 2^8 = typ) (h4 : a.toNat / 2^64 % 2^32 = leaf)
    (h5 : a.toNat / 2^32 % 2^32 = z) (h6 : a.toNat % 2^32 = i) :
    header p a = ad p l tree typ leaf z i := by
  have hp : (bytes p).take 20 = (bytes p).take 10 ++ be 10 (p.toNat / 256^12) := by
    rw [bytes, be_add 10 22, be_add 10 12]
    simp [List.take_append, be_length]
  simp only [header, ad, high, hp, adrs, List.append_assoc]
  rw [show bytes a = be 32 a.toNat from rfl, be32_split]
  congr 2
  · exact be_congr _ _ _ (by norm_num at h0 ⊢; exact h0)
  congr 1
  · exact be_congr _ _ _ (by rw [← h1]; norm_num)
  congr 1
  · exact be_congr _ _ _ (by rw [← h2]; norm_num)
  congr 1
  · exact be_congr _ _ _ (by rw [← h3]; norm_num)
  congr 1
  · exact be_congr _ _ _ (by rw [← h4]; norm_num)
  congr 1
  · exact be_congr _ _ _ (by rw [← h5]; norm_num)
  · exact be_congr _ _ _ (by rw [← h6]; norm_num)

private theorem mask0 : (0xffffffffffffffffffff00000000000000000000000000000000000000000000 : Wd) =
    BitVec.allOnes 256 >>> 176 <<< 176 := by decide
private theorem mask1 : (0x7fffff00000000000000000000000000 : Wd) =
    BitVec.allOnes 256 >>> 233 <<< 104 := by decide
private theorem mask2 : (0x1f0000000000000000 : Wd) = BitVec.allOnes 256 >>> 251 <<< 64 := by decide
private theorem mask3 : (0x3ffff00000000000000000000000000 : Wd) =
    BitVec.allOnes 256 >>> 238 <<< 104 := by decide
private theorem mask4 : (0x3ffff0000000000000000 : Wd) = BitVec.allOnes 256 >>> 238 <<< 64 := by
  decide
private theorem mask5 : (0x7fffff : Wd) = BitVec.allOnes 256 >>> 233 := by decide
private theorem mask6 : (31 : Wd) = BitVec.allOnes 256 >>> 251 := by decide
private theorem mask7 : (0x3ffff : Wd) = BitVec.allOnes 256 >>> 238 := by decide
private theorem mask8 : (1023 : Wd) = BitVec.allOnes 256 >>> 246 := by decide
private theorem shift0 : ((2 <<< 96 : ℕ) : Wd) = BitVec.allOnes 256 >>> 255 <<< 97 := by decide
private theorem shift1 : ((2 <<< 168 : ℕ) : Wd) = BitVec.allOnes 256 >>> 255 <<< 169 := by decide
private theorem shift2 : ((1 <<< 168 : ℕ) : Wd) = BitVec.allOnes 256 >>> 255 <<< 168 := by decide

private theorem mask0c : ((0xffffffffffffffffffff00000000000000000000000000000000000000000000 : ℕ) :
    Wd) = BitVec.allOnes 256 >>> 176 <<< 176 := by decide
private theorem mask1c : ((0x7fffff00000000000000000000000000 : ℕ) : Wd) =
    BitVec.allOnes 256 >>> 233 <<< 104 := by decide
private theorem mask2c : ((0x1f0000000000000000 : ℕ) : Wd) = BitVec.allOnes 256 >>> 251 <<< 64 := by
  decide
private theorem mask3c : ((0x3ffff00000000000000000000000000 : ℕ) : Wd) =
    BitVec.allOnes 256 >>> 238 <<< 104 := by decide
private theorem mask4c : ((0x3ffff0000000000000000 : ℕ) : Wd) = BitVec.allOnes 256 >>> 238 <<< 64 := by
  decide
private theorem testBit_one (j : ℕ) : Nat.testBit 1 j = decide (j = 0) := by
  simpa [eq_comm] using @Nat.testBit_two_pow 0 j
private theorem testBit_two (j : ℕ) : Nat.testBit 2 j = decide (j = 1) := by
  simpa [eq_comm] using @Nat.testBit_two_pow 1 j

private theorem testBit_high {x k : ℕ} (hx : x < 2 ^ k) : ∀ n, k ≤ n → x.testBit n = false :=
  fun _ h ↦ Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) h))

/-- Two numbers given by bits of words agree bit by bit. -/
local macro "bits" : tactic => `(tactic| (
  apply Nat.eq_of_testBit_eq; intro j
  simp only [addr₀, base₀, addr₁, base₁, addr₂, tail, mask0, mask1, mask2, mask3, mask4, mask5,
    mask6, mask7, mask8, mask0c, mask1c, mask2c, mask3c, mask4c, shift0, shift1, shift2,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat, testBit_one, testBit_two]
  try simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_allOnes]
  try simp (disch := omega) [*]
  try grind))

private theorem pos_div (d : Wd) : pos d / 2 ^ 5 = (d >>> 56 &&& 0x7fffff).toNat := by
  have : (d >>> 48 &&& 31).toNat < 32 := by
    rw [mask6, BitVec.toNat_and, BitVec.toNat_ushiftRight]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [pos]; omega

private theorem pos_mod (d : Wd) : pos d % 2 ^ 5 = (d >>> 48 &&& 31).toNat := by
  have : (d >>> 48 &&& 31).toNat < 32 := by
    rw [mask6, BitVec.toNat_and, BitVec.toNat_ushiftRight]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [pos]; omega

private theorem position_zero (d : Wd) :
    position (pos d) 0 = ((d >>> 56 &&& 0x7fffff).toNat, (d >>> 48 &&& 31).toNat) := by
  simp only [position, LAYERS, List.take_zero, List.sum_nil, pow_zero, Nat.div_one,
    List.getD_cons_zero, pos_div, pos_mod]

private theorem position_one (d : Wd) :
    position (pos d) 1 = ((d >>> 56 &&& 0x7fffff).toNat / 2 ^ 5,
      (d >>> 56 &&& 0x7fffff).toNat % 2 ^ 5) := by
  simp only [position, LAYERS, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    Nat.add_zero, List.getD_cons_succ, List.getD_cons_zero, pos_div]

private theorem position_two (d : Wd) :
    position (pos d) 2 = (0, (d >>> 56 &&& 0x7fffff).toNat / 2 ^ 5) := by
  have h : (d >>> 56 &&& 0x7fffff).toNat < 2 ^ 23 := by
    rw [mask5, BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have e : pos d / 2 ^ 10 = (d >>> 56 &&& 0x7fffff).toNat / 2 ^ 5 := by
    rw [show (2 : ℕ) ^ 10 = 2 ^ 5 * 2 ^ 5 by norm_num, ← Nat.div_div_eq_div_mul, pos_div]
  simp only [position, LAYERS, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    Nat.add_zero, List.getD_cons_succ, List.getD_cons_zero, e, Prod.mk.injEq]
  constructor <;> omega

theorem header₀ (p d : Wd) (typ z i : ℕ) (ht : typ < 256) (hz : z < 2^32) (hi : i < 2^32) :
    header p (BitVec.ofNat 256 i ||| (addr₀ p d ||| (BitVec.ofNat 256 typ <<< 96)) |||
      (BitVec.ofNat 256 z <<< 32)) =
    ad p 0 (position (pos d) 0).1 typ (position (pos d) 0).2 z i := by
  have ht' := testBit_high (k := 8) (by simpa using ht)
  have hz' := testBit_high hz
  have hi' := testBit_high hi
  rw [position_zero]
  apply header_fields <;> bits

theorem layerAddr₀ (p d : Wd) :
    LayerAddr p (addr₀ p d) (base₀ p d ||| (2 <<< 96)) ((d >>> 48) &&& 31) 0
      (position (pos d) 0).1 (position (pos d) 0).2 where
  leaf_eq := by rw [position_zero]
  tree_eq z i hz hi := by
    have hz' := testBit_high hz
    have hi' := testBit_high hi
    rw [position_zero]
    apply header_fields <;> bits
  key_eq typ ht := by
    have ht' := testBit_high (k := 8) (by simpa using ht)
    rw [position_zero]
    apply header_fields <;> bits

theorem layerAddr₁ (p d : Wd) :
    LayerAddr p (addr₁ p d) (base₁ p d ||| (1 <<< 168) ||| (2 <<< 96)) ((d >>> 56) &&& 31) 1
      (position (pos d) 1).1 (position (pos d) 1).2 where
  leaf_eq := by rw [position_one]; bits
  tree_eq z i hz hi := by
    have hz' := testBit_high hz
    have hi' := testBit_high hi
    rw [position_one]
    apply header_fields <;> bits
  key_eq typ ht := by
    have ht' := testBit_high (k := 8) (by simpa using ht)
    rw [position_one]
    apply header_fields <;> bits

theorem layerAddr₂ (p d : Wd) :
    LayerAddr p (addr₂ p d) (tail p ||| (2 <<< 168) ||| (2 <<< 96)) ((d >>> 61) &&& 0x3ffff) 2
      (position (pos d) 2).1 (position (pos d) 2).2 where
  leaf_eq := by rw [position_two]; bits
  tree_eq z i hz hi := by
    have hz' := testBit_high hz
    have hi' := testBit_high hi
    rw [position_two]
    apply header_fields <;> bits
  key_eq typ ht := by
    have ht' := testBit_high (k := 8) (by simpa using ht)
    rw [position_two]
    apply header_fields <;> bits


/-! ### The digest -/

private theorem high_load (sig : Bytes) (h : 32 ≤ sig.length) : high (load sig 0) = sig.take 20 := by
  have hl : (sig.take 32).length = 32 := by simp; omega
  have hb := be_toNat (sig.take 32)
  rw [hl] at hb
  have hlt : toNat (sig.take 32) < 2 ^ 256 :=
    lt_of_lt_of_le (toNat_lt _) (by rw [hl]; norm_num)
  simp only [high, load, List.drop_zero, show 32 - sig.length = 0 by omega, List.replicate_zero,
    List.append_nil, bytes, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hb, List.take_take]
  rfl

private theorem toNat_shift (x : Wd) (k : ℕ) : (x >>> k &&& 1023).toNat = x.toNat / 2 ^ k % 2 ^ 10 := by
  bits

private theorem toNat_tree (x : Wd) : (x >>> 56 &&& 0x7fffff).toNat = x.toNat / 2 ^ 56 % 2 ^ 23 := by
  bits

private theorem toNat_leaf (x : Wd) : (x >>> 48 &&& 31).toNat = x.toNat / 2 ^ 48 % 2 ^ 5 := by
  bits

theorem digest_eq (H : Hashes Id) (hH : Sized H) (sig : Bytes) (p r m n : Wd)
    (hs : sig.length = 6732) :
    Id.run (Gen.digest H (sig.take 20) (high p) (high r) (bytes m ++ (bytes n).take 8)) =
      (pos (digest H sig p r m n), (List.range 17).map (idx (digest H sig p r m n))) := by
  have hl := high_load sig (by omega)
  simp only [Gen.digest, digest, hash, hl, List.append_assoc]
  generalize he : (H.keccak256 _ : Bytes) = e
  have hlen : e.length = 32 := he ▸ hH _
  simp only [Id.run_bind, Id.run_pure, K, A]
  simp only [Id.run]
  have d25 : e.drop 25 = [e.getD 25 0] ++ e.drop 26 := by
    rw [List.drop_eq_getElem_cons (by omega : 25 < e.length)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 25 < e.length)]
  have hE : toNat e = toNat (e.take 22) * 2 ^ 80 + toNat ((e.drop 22).take 3) * 2 ^ 56 +
      (e.getD 25 0).toNat * 2 ^ 48 + toNat (e.drop 26) := by
    conv_lhs => rw [← List.take_append_drop 22 e, ← List.take_append_drop 3 (e.drop 22),
      List.drop_drop, d25]
    have hb : toNat [e.getD 25 0] = (e.getD 25 0).toNat := by simp [toNat]
    simp only [toNat_append, List.length_append, List.length_take, List.length_drop, hlen,
      List.length_singleton, hb]
    norm_num
    ring
  have h3 : toNat ((e.drop 22).take 3) < 2 ^ 24 :=
    lt_of_lt_of_le (toNat_lt _) (by simp [hlen])
  have h6 : toNat (e.drop 26) < 2 ^ 48 :=
    lt_of_lt_of_le (toNat_lt _) (by simp [hlen])
  have hb := (e.getD 25 0).toNat_lt
  have hW : (word e).toNat = toNat e := by
    simp only [word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (toNat_lt e) (by rw [hlen]; norm_num))
  have hT : toNat (e.take 22) = toNat e / 2 ^ 80 := by omega
  simp only [pos, toNat_tree, toNat_leaf, hW, Prod.mk.injEq]
  constructor
  · omega
  · apply List.map_congr_left
    intro c hc
    simp only [List.mem_range] at hc
    simp only [idx, toNat_shift, hW, hT, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 3
    omega

end leanSphincs.Evm
