module

public import LeanSphincsFv.Spec
public import LeanSphincsFv.Bytes
public import EthLib.Execution.Proofs.Evm.Instructions.Bitwise
public import EthLib.Execution.Evm.Instructions.Comparison
public import EthLib.Execution.Evm.Instructions.Arithmetic
public import ToMathlib.Data.ByteArray

/-!
# The checks of the decoder, as numbers

- Each check of the code is one of the decoder's checks.
- The check of the size needs calldata below `2 ^ 64` bytes, which no chain can pay for.
- Calldata decodes exactly when it is the ABI encoding of a key, a message and a signature.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Base.ByteOrder (ofBE ofBE_lt)
open EthLib.Execution.Evm
open leanSphincs

variable {fork : Fork} {message : Message fork}

/-! ## Words of the calldata -/

/-- The word that CALLDATALOAD reads is the number of the 32 bytes that `word` reads. -/
theorem toNat_loadWord (data : ByteArray) (s : Nat) :
    (loadWord data s 32).toNat = Spec.toNat (word data s) := by
  have h := ofBE_lt (bufferRead data s 32)
  rw [bufferRead_length] at h
  rw [loadWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using h), specToNat_eq_ofBE, word]

/-- The size of the calldata, as a word. -/
theorem toNat_size (hn : message.calldata.size < 2 ^ 64) :
    (BitVec.ofNat 256 message.calldata.size).toNat = message.calldata.size := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- The first `n` bytes of a word of the calldata, as SHR by the other bits leaves them. -/
theorem toNat_shr_loadWord (data : ByteArray) (s : Nat) {n : Nat} (hn : n ≤ 32) :
    (bitwiseShr (BitVec.ofNat 256 (8 * (32 - n))) (loadWord data s 32)).toNat =
      Spec.toNat (bufferRead data s n) := by
  rw [toNat_bitwiseShr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), toNat_loadWord, word,
    show bufferRead data s 32 = bufferRead data s (n + (32 - n)) by congr 1; omega,
    bufferRead_add, specToNat_eq_ofBE, specToNat_eq_ofBE, EthLib.Base.ByteOrder.ofBE_append,
    bufferRead_length]
  have h := ofBE_lt (bufferRead data (s + n) (32 - n))
  rw [bufferRead_length] at h
  rw [show (256 : Nat) ^ (32 - n) = 2 ^ (8 * (32 - n)) by rw [Nat.pow_mul]] at h ⊢
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, Nat.zero_add]

/-- The top 4 bytes of a word of the calldata, as SHR by 224 bits leaves them. -/
theorem toNat_top4 (data : ByteArray) (s : Nat) :
    (bitwiseShr 224#256 (loadWord data s 32)).toNat = Spec.toNat (bufferRead data s 4) :=
  toNat_shr_loadWord data s (n := 4) (by decide)

/-! ## Zero bytes -/

/-- Bytes are all zero exactly when their number is zero. -/
theorem zeros_iff (l : List UInt8) : zeros l = true ↔ Spec.toNat l = 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [zeros, Spec.toNat]
  | append_singleton l b ih =>
    rw [specToNat_eq_ofBE, EthLib.Base.ByteOrder.ofBE_append_singleton, ← specToNat_eq_ofBE]
    simp only [zeros, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, beq_iff_eq] at ih ⊢
    rw [ih]
    constructor
    · rintro ⟨h1, rfl⟩; simp [h1]
    · intro h
      refine ⟨by omega, ?_⟩
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_zero]
      omega

/-- The bytes of a word after the first `k` are zero exactly when `256 ^ (32 - k)` divides it. -/
theorem zeros_drop (w : U256) {k : Nat} (hk : k ≤ 32) :
    zeros ((wordBytes w).data.toList.drop k) = true ↔ w.toNat % 256 ^ (32 - k) = 0 := by
  rw [wordBytes_toList, show 32 = k + (32 - k) by omega, be_add,
    List.drop_left' (length_be _ _), zeros_iff, toNat_be, Nat.add_sub_cancel_left]

/-- A word shifted left by `k` bits is zero exactly when its low `256 - k` bits are. -/
theorem shl_eq_zero_iff (x : Nat) {k : Nat} (hk : k ≤ 256) :
    x * 2 ^ k % 2 ^ 256 = 0 ↔ x % 2 ^ (256 - k) = 0 := by
  rw [show (2 : Nat) ^ 256 = 2 ^ (256 - k) * 2 ^ k by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right, Nat.mul_eq_zero]
  simp

/-- The first 20 bytes of a word are those of its high 160 bits. -/
theorem take20_wordBytes (w : U256) :
    (wordBytes w).data.toList.take 20 = Spec.be 20 (w.toNat / 2 ^ 96) := by
  rw [wordBytes_toList, show 32 = 20 + 12 from rfl, be_add, List.take_left' (length_be _ _)]
  rfl

/-! ## The checks -/

/-- A flag word is zero exactly when its condition fails. -/
theorem flag_eq_zero {c : Prop} [Decidable c] : ((if c then 1 else 0 : U256) = 0) ↔ ¬c := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ⟨fun h1 => absurd h1 (by decide), fun hn => absurd h hn⟩
  · rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩

/-- A word is zero exactly when its number is. -/
theorem eq_zero_iff (w : U256) : w = 0 ↔ w.toNat = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

/-- XOR of two words is zero exactly when they are equal. -/
theorem xor_eq_zero (a b : U256) : bitwiseXor a b = 0 ↔ a.toNat = b.toNat := by
  rw [bitwiseXor, BitVec.toNat_inj]
  exact ⟨BitVec.xor_eq_zero_iff.mp, BitVec.xor_eq_zero_iff.mpr⟩

/-- OR of two words is zero exactly when both are. -/
theorem or_eq_zero (a b : U256) : bitwiseOr a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [eq_zero_iff, eq_zero_iff, eq_zero_iff, toNat_bitwiseOr, Nat.or_eq_zero_iff]

/-! ## The checks of the code -/

/-- The check of the selector. -/
theorem checkSelector (data : ByteArray) :
    bitwiseXor 3733934241#256 (bitwiseShr 224#256 (loadWord data 0 32)) = 0 ↔
      Spec.toNat (bufferRead data 0 4) = SELECTOR := by
  rw [xor_eq_zero, toNat_top4, SELECTOR,
    show (3733934241#256 : U256).toNat = 3733934241 from rfl, eq_comm]

/-- The check of the size of the calldata, which no chain can make `2 ^ 64` bytes. -/
theorem checkSize (hn : message.calldata.size < 2 ^ 64) :
    bitwiseXor 7108#256 (BitVec.ofNat 256 message.calldata.size) = 0 ↔
      message.calldata.size = 7108 := by
  rw [xor_eq_zero, toNat_size hn, show (7108#256 : U256).toNat = 7108 from rfl, eq_comm]

/-- The check of a word of the calldata against a value. -/
theorem checkWord (data : ByteArray) (s : Nat) {v : Nat} (hv : v < 2 ^ 256) :
    bitwiseXor (BitVec.ofNat 256 v) (loadWord data s 32) = 0 ↔ Spec.toNat (word data s) = v := by
  rw [xor_eq_zero, toNat_loadWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, eq_comm]

/-- The check that the first `n` bytes of a word of the calldata are zero. -/
theorem checkZeros (data : ByteArray) (s : Nat) {n : Nat} (hn : n ≤ 32) :
    bitwiseShr (BitVec.ofNat 256 (8 * (32 - n))) (loadWord data s 32) = 0 ↔
      zeros (bufferRead data s n) = true := by
  rw [eq_zero_iff, toNat_shr_loadWord data s hn, zeros_iff]

/-! ## Pieces of lists -/

/-- Two lists that start with pieces of the same length are equal exactly when the pieces are. -/
theorem append_eq_append_iff_of_length {a b c d : List UInt8} (h : a.length = c.length) :
    a ++ b = c ++ d ↔ a = c ∧ b = d :=
  ⟨fun e => List.append_inj e h, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- Bytes of length `n` are the big-endian bytes of a number exactly when that is their number. -/
theorem eq_be_iff {l : List UInt8} {n v : Nat} (hl : l.length = n) (hv : v < 256 ^ n) :
    l = Spec.be n v ↔ Spec.toNat l = v := by
  constructor
  · rintro rfl
    rw [toNat_be, Nat.mod_eq_of_lt hv]
  · rintro rfl
    rw [specToNat_eq_ofBE, ← toList_toBE_eq_be]
    exact (EthLib.Base.ByteOrder.toList_toBE_ofBE_of_length hl).symm

/-- Bytes of length `n` are `n` zeros exactly when they are all zero. -/
theorem eq_replicate_iff_zeros {l : List UInt8} {n : Nat} (hl : l.length = n) :
    l = List.replicate n 0 ↔ zeros l = true := by
  rw [List.eq_replicate_iff, zeros, List.all_eq_true]
  simp [hl]

/-- The 7,108 bytes of calldata of that size, cut where the ABI encoding cuts them. -/
theorem toList_of_size {data : ByteArray} (hs : data.size = 7108) :
    data.toList = bufferRead data 0 4 ++ (bufferRead data 4 32 ++ (bufferRead data 36 32 ++
      (bufferRead data 68 32 ++ (bufferRead data 100 32 ++ (bufferRead data 132 40 ++
        (bufferRead data 172 24 ++ (bufferRead data 196 32 ++ (bufferRead data 228 40 ++
          (bufferRead data 268 24 ++ (bufferRead data 292 32 ++ (bufferRead data 324 6772 ++
            bufferRead data 7096 12))))))))))) := by
  rw [ByteArray.toList_eq_toList_data, ← bufferRead_zero_size, hs,
    bufferRead_add data 0 4 7104, bufferRead_add data 4 32 7072, bufferRead_add data 36 32 7040,
    bufferRead_add data 68 32 7008, bufferRead_add data 100 32 6976,
    bufferRead_add data 132 40 6936, bufferRead_add data 172 24 6912,
    bufferRead_add data 196 32 6880, bufferRead_add data 228 40 6840,
    bufferRead_add data 268 24 6816, bufferRead_add data 292 32 6784,
    bufferRead_add data 324 6772 12]

/-- The ABI encoding of a 40-byte key, a 40-byte message and a 6,772-byte signature, cut. -/
theorem abiEncode_eq {pk message sig : List UInt8} (hpk : pk.length = 40)
    (hm : message.length = 40) (hsig : sig.length = 6772) :
    abiEncode pk message sig = Spec.be 4 SELECTOR ++ (abiWord 0x60 ++ (abiWord 0xc0 ++
      (abiWord 0x120 ++ (abiWord 40 ++ (pk ++ (List.replicate 24 0 ++ (abiWord 40 ++
        (message ++ (List.replicate 24 0 ++ (abiWord 6772 ++ (sig ++
          List.replicate 12 0))))))))))) := by
  have hw : ∀ x, (abiWord x).length = 32 := fun x => length_be _ _
  simp only [abiEncode, abiBytes, List.length_append, List.length_replicate, hw, hpk, hm, hsig,
    List.append_assoc]

/-- The length of the ABI encoding of such arguments: 7,108 bytes. -/
theorem length_abiEncode {pk message sig : List UInt8} (hpk : pk.length = 40)
    (hm : message.length = 40) (hsig : sig.length = 6772) :
    (abiEncode pk message sig).length = 7108 := by
  have hw : ∀ x, (abiWord x).length = 32 := fun x => length_be _ _
  simp only [abiEncode_eq hpk hm hsig, List.length_append, hw, length_be, hpk, hm, hsig,
    List.length_replicate]

/-- **The decoder is the inverse of the ABI encoder.**

Calldata decodes to some arguments exactly when it is their ABI encoding, with a 40-byte key, a
40-byte message and a 6,772-byte signature.

So the decoder lets honest calls through, and nothing else. -/
theorem decode_eq_some {data : ByteArray} {c : Call} :
    decode data = some c ↔ c.pk.length = 40 ∧ c.message.length = 40 ∧ c.sig.length = 6772 ∧
      data.toList = abiEncode c.pk c.message c.sig := by
  obtain ⟨pk, message, sig⟩ := c
  have hw : ∀ x, (abiWord x).length = 32 := fun x => length_be _ _
  -- The pieces of calldata of 7,108 bytes are those of an encoding exactly when the checks pass.
  have pieces : ∀ {pk message sig : List UInt8}, pk.length = 40 → message.length = 40 →
      sig.length = 6772 → data.size = 7108 →
      (data.toList = abiEncode pk message sig ↔
        (Spec.toNat (bufferRead data 0 4) = SELECTOR ∧
          Spec.toNat (word data 0x04) = 0x60 ∧ Spec.toNat (word data 0x24) = 0xc0 ∧
          Spec.toNat (word data 0x44) = 0x120 ∧ Spec.toNat (word data 0x64) = 40 ∧
          Spec.toNat (word data 0xc4) = 40 ∧ Spec.toNat (word data 0x124) = 6772 ∧
          zeros (bufferRead data 0xac 24) = true ∧ zeros (bufferRead data 0x10c 24) = true ∧
          zeros (bufferRead data 0x1bb8 12) = true) ∧
        bufferRead data 0x84 40 = pk ∧ bufferRead data 0xe4 40 = message ∧
          bufferRead data 0x144 6772 = sig) := by
    intro pk message sig hpk hm hsig hs
    rw [toList_of_size hs, abiEncode_eq hpk hm hsig]
    simp (disch := simp only [bufferRead_length, length_be, hw, hpk, hm, hsig,
      List.length_replicate]) only [append_eq_append_iff_of_length]
    simp only [abiWord]
    rw [eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_replicate_iff_zeros (bufferRead_length _ _ _),
      eq_replicate_iff_zeros (bufferRead_length _ _ _),
      eq_replicate_iff_zeros (bufferRead_length _ _ _)]
    simp only [word]
    tauto
  constructor
  · intro h
    have hc := h
    unfold decode at hc
    split at hc
    · next hcond =>
      obtain ⟨rfl, rfl, rfl⟩ := Call.mk.inj (Option.some.inj hc).symm
      obtain ⟨hs, rest⟩ := hcond
      refine ⟨bufferRead_length _ _ _, bufferRead_length _ _ _, bufferRead_length _ _ _, ?_⟩
      exact (pieces (bufferRead_length _ _ _) (bufferRead_length _ _ _) (bufferRead_length _ _ _)
        hs).mpr ⟨rest, rfl, rfl, rfl⟩
    · cases hc
  · rintro ⟨hpk, hm, hsig, h⟩
    have hs : data.size = 7108 := by
      rw [← length_abiEncode hpk hm hsig, ← h, ByteArray.toList_eq_toList_data,
        Array.length_toList]
      rfl
    obtain ⟨hcond, rfl, rfl, rfl⟩ := (pieces hpk hm hsig hs).mp h
    unfold decode
    rw [ite_eq_left ⟨hs, hcond⟩]

end LeanSphincsFv
