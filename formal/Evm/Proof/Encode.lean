import Evm.Proof.Main

/-!
# From the contract's words to the specification's bytes

The inputs as the ABI passes them (left-aligned, zero-padded), and the address words the contract
builds by or-ing fields, as `P ‖ adrs …`.
-/

namespace leanSphincs.Evm

/-- A byte string of at most 32 bytes, left-aligned in a word. -/
def wordOf (b : Bytes) : Word := ofBytes (b ++ List.replicate (32 - b.length) 0)

theorem toNat_replicate_zero (n : ℕ) : Spec.toNat (List.replicate n (0 : UInt8)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', toNat_concat, ih]; rfl

theorem wordOf_toNat (b : Bytes) (hb : b.length ≤ 32) :
    (wordOf b).toNat = Spec.toNat b * 2 ^ (8 * (32 - b.length)) := by
  have hl := toNat_lt b
  rw [wordOf, ofBytes, BitVec.toNat_ofNat, toNat_append, toNat_replicate_zero, List.length_replicate,
    Nat.add_zero, show (256 : ℕ) ^ (32 - b.length) = 2 ^ (8 * (32 - b.length)) by rw [pow_mul]; norm_num]
  apply Nat.mod_eq_of_lt
  calc Spec.toNat b * 2 ^ (8 * (32 - b.length)) < 256 ^ b.length * 2 ^ (8 * (32 - b.length)) :=
        Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = 2 ^ 256 := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega

theorem wordOf_bytes (b : Bytes) (hb : b.length ≤ 32) : (wordOf b).bytes = b ++ List.replicate (32 - b.length) 0 :=
  ofBytes_bytes _ (by simp; omega)

/-- The top 10 bytes of the address words: bytes `8 … 17` of `P`. -/
theorem tail_toNat (P : Bytes) (hP : P.length = 18) :
    ((wordOf P >>> 112) <<< 176).toNat = Spec.toNat (P.drop 8) <<< 176 := by
  have h1 := wordOf_toNat P (by omega)
  rw [hP] at h1
  have hs : P = P.take 8 ++ P.drop 8 := (List.take_append_drop 8 P).symm
  have hd : (P.drop 8).length = 10 := by simp [hP]
  have hlt := toNat_lt (P.drop 8)
  rw [hd] at hlt
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (by positivity), Nat.shiftLeft_eq, Nat.shiftLeft_eq, hs, toNat_append, hd,
    List.drop_left' (by simp [hP])]
  rw [show (256 : ℕ) ^ 10 = 2 ^ 80 by norm_num, add_mul, mul_assoc, ← pow_add,
    show (2 : ℕ) ^ (80 + 176) = 2 ^ 256 by norm_num, add_comm, Nat.add_mul_mod_self_right]
  apply Nat.mod_eq_of_lt
  calc Spec.toNat (P.drop 8) * 2 ^ 176 < 2 ^ 80 * 2 ^ 176 :=
        Nat.mul_lt_mul_of_pos_right (by norm_num at hlt ⊢; omega) (by positivity)
    _ = 2 ^ 256 := by norm_num

theorem shl_toNat (x : Word) (k : ℕ) (h : x.toNat * 2 ^ k < 2 ^ 256) : (x <<< k).toNat = x.toNat <<< k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem ofNat_shl (n k : ℕ) (h : n * 2 ^ k < 2 ^ 256) : (BitVec.ofNat 256 (n * 2 ^ k)).toNat = n <<< k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]

/-- An address word is `P ‖ adrs …` once its number is known. -/
theorem addr_of (P : Bytes) (hP : P.length = 18) (w : Word) (L tree typ kp w2 w3 : ℕ) (hL : L < 2 ^ 8)
    (ht : tree < 2 ^ 64) (hy : typ < 2 ^ 8) (hk : kp < 2 ^ 32) (h2 : w2 < 2 ^ 32) (h3 : w3 < 2 ^ 32)
    (hw : w.toNat = awN (Spec.toNat (P.drop 8)) L tree typ kp w2 w3) :
    (wordOf P).bytes.take 8 ++ w.bytes = P ++ Spec.adrs L tree typ kp w2 w3 := by
  rw [wordOf_bytes _ (by omega), List.take_append_of_le_length (by omega)]
  exact addr_bytes P hP L tree typ kp w2 w3 hL ht hy hk h2 h3 w (hw.trans (awN_eq _ _ _ _ _ _ _ hL ht hy hk h2 h3))

/-- The top part of the address words of layer `L`. -/
def layW (P : Bytes) (L : ℕ) (tree : Word) : Word :=
  ((wordOf P >>> 112) <<< 176 ||| BitVec.ofNat 256 (L * 2 ^ 168)) ||| tree <<< 104

theorem layW_toNat (P : Bytes) (hP : P.length = 18) (L : ℕ) (hL : L < 2 ^ 8) (tree : Word)
    (ht : tree.toNat < 2 ^ 64) :
    (layW P L tree).toNat = Spec.toNat (P.drop 8) <<< 176 ||| L <<< 168 ||| tree.toNat <<< 104 := by
  rw [layW, BitVec.toNat_or, BitVec.toNat_or, tail_toNat P hP, ofNat_shl _ _ (by omega),
    shl_toNat _ _ (by omega)]

theorem layW_zero (P : Bytes) (tree : Word) :
    layW P 0 tree = (wordOf P >>> 112) <<< 176 ||| tree <<< 104 := by
  simp [layW]

/-- The address of a node of a hypertree tree. -/
theorem addr_tree (P : Bytes) (hP : P.length = 18) (L : ℕ) (hL : L < 2 ^ 8) (tree leaf : Word)
    (ht : tree.toNat < 2 ^ 64) (hl : leaf.toNat < 2 ^ 32) (z : ℕ) (hz : z + 1 < 2 ^ 32) :
    (wordOf P).bytes.take 8 ++ ((layW P L tree ||| BitVec.ofNat 256 (2 * 2 ^ 96)) |||
        BitVec.ofNat 256 ((z + 1) * 2 ^ 32) ||| leaf >>> (z + 1)).bytes =
      P ++ Spec.adrs L tree.toNat Spec.TREE 0 (z + 1) (leaf.toNat / 2 ^ (z + 1)) := by
  have hq : leaf.toNat / 2 ^ (z + 1) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hl
  apply addr_of P hP _ _ _ _ _ _ _ hL ht (by decide) (by omega) hz hq
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, layW_toNat P hP L hL tree ht,
    ofNat_shl _ _ (by omega), ofNat_shl _ _ (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [awN, Spec.TREE, Nat.zero_shiftLeft, Nat.or_zero]

/-- A one-time key's address of type `typ` (`WOTS_PK`, `ENCODING`). -/
theorem addr_key (P : Bytes) (hP : P.length = 18) (L : ℕ) (hL : L < 2 ^ 8) (tree leaf : Word)
    (ht : tree.toNat < 2 ^ 64) (hl : leaf.toNat < 2 ^ 32) (typ : ℕ) (hy : typ < 2 ^ 8) :
    (wordOf P).bytes.take 8 ++ ((layW P L tree ||| leaf <<< 64) ||| BitVec.ofNat 256 (typ * 2 ^ 96)).bytes =
      P ++ Spec.adrs L tree.toNat typ leaf.toNat := by
  apply addr_of P hP _ _ _ _ _ _ _ hL ht hy hl (by decide) (by decide)
  rw [BitVec.toNat_or, BitVec.toNat_or, layW_toNat P hP L hL tree ht, ofNat_shl _ _ (by omega),
    shl_toNat _ _ (by omega)]
  rw [awN, Nat.zero_shiftLeft, Nat.or_zero, Nat.or_zero, Nat.or_assoc _ (leaf.toNat <<< 64), Nat.or_comm (leaf.toNat <<< 64),
    ← Nat.or_assoc]

/-- The chain address: the key's address with type `CHAIN`, then chain `i` and step `j`. -/
theorem addr_chain (P : Bytes) (hP : P.length = 18) (L : ℕ) (hL : L < 2 ^ 8) (tree leaf : Word)
    (ht : tree.toNat < 2 ^ 64) (hl : leaf.toNat < 2 ^ 32) (i j : ℕ) (hi : i < 256) (hj : j < 256) :
    (wordOf P).bytes.take 8 ++ (layW P L tree ||| leaf <<< 64).bytes.take 27 ++ [i.toUInt8, 0, 0, 0] ++
        [j.toUInt8] = P ++ Spec.adrs L tree.toNat Spec.CHAIN leaf.toNat i j := by
  have h := addr_key P hP L hL tree leaf ht hl 0 (by decide)
  rw [show (layW P L tree ||| leaf <<< 64 ||| BitVec.ofNat 256 (0 * 2 ^ 96)) = layW P L tree ||| leaf <<< 64 by
    apply BitVec.eq_of_toNat_eq; simp] at h
  have e := congrArg (List.take 35) h
  have h8 : ((wordOf P).bytes.take 8).length = 8 := by simp
  have b4 : ∀ x, x < 256 → Spec.be 4 x = [0, 0, 0, x.toUInt8] := fun x hx ↦ by
    simp [Spec.be, List.range_succ, Nat.div_eq_of_lt (show x < 16777216 by omega),
      Nat.div_eq_of_lt (show x < 65536 by omega), Nat.div_eq_of_lt hx]
  simp only [Spec.adrs, List.append_assoc, List.take_append, h8, hP, length_be] at e
  simp only [Spec.adrs, Spec.CHAIN, List.append_assoc, b4 i hi, b4 j hj, b4 0 (by omega)] at e ⊢
  norm_num only at e
  have tb : ∀ n k x, n ≤ k → (Spec.be n x).take k = Spec.be n x := fun n k x h ↦
    List.take_of_length_le (by rw [length_be]; exact h)
  rw [List.take_of_length_le (l := P) (by omega), tb 1 17 _ (by omega), tb 8 16 _ (by omega),
    tb 1 8 _ (by omega), tb 4 7 _ (by omega), List.take_take, Nat.min_eq_right (by omega)] at e
  rw [← List.append_assoc (List.take 8 _), e]
  simp

/-- The FORS words below the layer part: type, key pair, and the low words `X`. -/
theorem addr_fors (P : Bytes) (hP : P.length = 18) (tree leaf X : Word) (ht : tree.toNat < 2 ^ 64)
    (hl : leaf.toNat < 2 ^ 32) (typ w2 w3 : ℕ) (hy : typ < 2 ^ 8) (h2 : w2 < 2 ^ 32) (h3 : w3 < 2 ^ 32)
    (hX : X.toNat = w2 <<< 32 ||| w3) :
    (wordOf P).bytes.take 8 ++ ((layW P 0 tree ||| (BitVec.ofNat 256 (typ * 2 ^ 96) ||| leaf <<< 64)) |||
        X).bytes = P ++ Spec.adrs 0 tree.toNat typ leaf.toNat w2 w3 := by
  apply addr_of P hP _ _ _ _ _ _ _ (by decide) ht hy hl h2 h3
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, layW_toNat P hP 0 (by decide) tree ht,
    ofNat_shl _ _ (by omega), shl_toNat _ _ (by omega), hX, awN]
  simp only [Nat.or_assoc, Nat.zero_shiftLeft, Nat.zero_or]

theorem forsIndex_toNat (d0 : Word) (c : ℕ) (hc : c < 16) :
    (forsIndex d0 c).toNat = c * 2 ^ 10 + d0.toNat / 2 ^ (246 - 10 * c) % 2 ^ 10 := by
  rw [forsIndex, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (1023#256).toNat = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    show 0x400 * c = c * 2 ^ 10 by ring, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
    or_shift _ _ _ (Nat.mod_lt _ (by positivity)), Nat.shiftLeft_eq]

end leanSphincs.Evm
