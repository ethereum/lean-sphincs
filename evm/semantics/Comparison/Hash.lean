module

public import Comparison.HashPerm
public import EthLib.Cryptography.Proofs.Hash.Keccak.Basic
public import Proof.Evm.Concrete
import EthLib.Base.Proofs.Bytes

/-!
# Keccak-256: EthLib's and the local one

`keccak256_eq` shows that EthLib's Keccak-256 of a byte string is the local Keccak-256 of
`Proof.Evm.Concrete` on its bytes, for messages of every length. The permutations agree by
`Comparison.Hash.keccakF1600_toState`; the sponges absorb the same blocks of the padded message.
-/

@[expose] public section

namespace Comparison.Hash

open leanSphincs leanSphincs.Keccak Model
open EthLib.Base (byteAtOrZero)
open EthLib.Cryptography.Hash.Keccak (State RATE_256 pad)
open EthLib.Cryptography.Hash.Keccak.Internal (laneAt absorbBlocks absorbBlock blockLane)

theorem toUInt64_zero : (0 : ℕ).toUInt64 = 0 := rfl

theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide

/-- A local lane of eight bytes is the lane EthLib reads from the same bytes. -/
theorem littleEndianLane_eq (blk : List UInt8) (i : ℕ) (bytes : ByteArray) (s : ℕ)
    (h : ∀ k < 8, blk.getD (8 * i + k) 0 = byteAtOrZero bytes (s + k)) :
    littleEndianLane blk i = laneAt bytes s := by
  simp (disch := decide) only [littleEndianLane, range8, List.foldl_cons, List.foldl_nil, h]
  simp only [laneAt, Nat.add_zero, Nat.mul_zero, toUInt64_zero, UInt64.zero_or,
    UInt64.shiftLeft_zero]
  rfl

/-- Absorbing a block of 136 bytes, locally and in EthLib, when its bytes are those of `bytes`
from `s` on. -/
theorem absorbBlock_toState (v : KeccakState) (blk : List UInt8) (bytes : ByteArray) (s : ℕ)
    (h : ∀ j < 136, blk.getD j 0 = byteAtOrZero bytes (s + j)) :
    toState (Vector.ofFn fun i : Fin 25 ↦
      if i.val < 17 then lane v i ^^^ littleEndianLane blk i else lane v i) =
      absorbBlock RATE_256 (toState v) (laneAt bytes) s := by
  have hl : ∀ i < 17, littleEndianLane blk i = laneAt bytes (s + 8 * i) := fun i hi =>
    littleEndianLane_eq blk i bytes _ fun k hk => by
      rw [h _ (by omega), Nat.add_assoc]
  simp (disch := decide) only [toState, absorbBlock, blockLane, lane_ofFn, RATE_256, hl,
    Nat.reduceLT, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, UInt64.xor_zero,
    Nat.add_zero]

theorem getD_padBlock (rem : List UInt8) (first : UInt8) (j : ℕ) (hr : rem.length < 136)
    (hj : j < 136) :
    (padBlock first rem).getD j 0 =
      (if j < rem.length then rem.getD j 0 else 0) ^^^ (if j = rem.length then first else 0) ^^^
        (if j = 135 then padLast else 0) := by
  simp only [padBlock, rate, List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_append]
  by_cases h1 : j < rem.length
  · simp [h1, show rem.length ≠ j by omega,
      show ¬ j = rem.length by omega, show 136 - 1 ≠ j by omega, show ¬ j = 135 by omega]
  · rw [ite_eq_right h1, ite_eq_right h1, List.getElem?_replicate, ite_eq_left (by omega)]
    have e : (136 - 1 = j) = (j = 135) := propext (by omega)
    by_cases h2 : j = rem.length <;> by_cases h3 : j = 135
    · simp [h2, show rem.length = 135 by omega]
    · simp [h2, show rem.length ≠ 135 by omega, show 135 ≠ rem.length by omega]
    · simp [h3, show rem.length ≠ 135 by omega, show 135 ≠ rem.length by omega]
    · simp [e, h2, h3, Ne.symm h2]

/-- The local last block is the last block of EthLib's padded message. -/
theorem padBlock_bytes (msg : ByteArray) (start : ℕ) (data : List UInt8) (hs : 136 ∣ start)
    (hlen : start + data.length = msg.size) (hd : data.length < 136)
    (hdata : ∀ j, data.getD j 0 = byteAtOrZero msg (start + j)) (j : ℕ) (hj : j < 136) :
    (padBlock padFirst data).getD j 0 = byteAtOrZero (pad RATE_256 msg) (start + j) := by
  rw [getD_padBlock _ _ _ hd hj]
  by_cases h1 : j < data.length
  · rw [EthLib.Cryptography.Hash.Keccak.byteAtOrZero_pad_of_lt _ (by omega), ← hdata]
    simp [h1, show j ≠ data.length by omega, show j ≠ 135 by omega]
  · have hR : RATE_256 = 136 := rfl
    have hm : msg.size % 136 = data.length := by
      obtain ⟨c, rfl⟩ := hs
      omega
    rw [EthLib.Cryptography.Hash.Keccak.byteAtOrZero_pad_of_le _ (by omega), hR, hm,
      show start + j - msg.size = j - data.length by omega]
    simp only [EthLib.Cryptography.Hash.Keccak.paddingByte, hm, h1, ↓reduceIte,
      show j - data.length < 136 - data.length by omega,
      show (j - data.length = 0) = (j = data.length) from propext (by omega),
      show (j - data.length + 1 = 136 - data.length) = (j = 135) from propext (by omega)]
    by_cases h2 : j = data.length <;> by_cases h3 : j = 135 <;> simp [h2, h3, padFirst, padLast] <;>
      split <;> decide

/-- The local sponge absorbs the blocks EthLib absorbs from the padded message. -/
theorem absorb_toState (msg : ByteArray) : ∀ (n start : ℕ) (v : KeccakState) (data : List UInt8),
    136 ∣ start → start + data.length = msg.size → data.length / 136 = n →
    (∀ j, data.getD j 0 = byteAtOrZero msg (start + j)) →
    toState (Id.run (absorbWith (fun s ↦ (pure (keccakF1600 s) : Id KeccakState)) padFirst n v data)) =
      Id.run (absorbBlocks (fun S ↦ (pure (EthLib.Cryptography.Hash.Keccak.keccakF S) : Id State))
        RATE_256 (laneAt (pad RATE_256 msg)) (n + 1) start (toState v))
  | 0, start, v, data, hs, hlen, hn, hdata => by
    have hd : data.length < 136 := by omega
    change toState (keccakF1600 (Vector.ofFn fun i : Fin 25 ↦
        if i.val < 17 then lane v i ^^^ littleEndianLane (padBlock padFirst data) i else lane v i)) =
      EthLib.Cryptography.Hash.Keccak.keccakF
        (absorbBlock RATE_256 (toState v) (laneAt (pad RATE_256 msg)) start)
    rw [keccakF1600_toState,
      absorbBlock_toState v _ _ start (padBlock_bytes msg start data hs hlen hd hdata)]
  | n + 1, start, v, data, hs, hlen, hn, hdata => by
    have hd : 136 ≤ data.length := by omega
    change toState (Id.run (absorbWith (fun s ↦ (pure (keccakF1600 s) : Id KeccakState)) padFirst n
        (keccakF1600 (Vector.ofFn fun i : Fin 25 ↦
          if i.val < 17 then lane v i ^^^ littleEndianLane (data.take rate) i else lane v i))
        (data.drop rate))) =
      Id.run (absorbBlocks (fun S ↦ (pure (EthLib.Cryptography.Hash.Keccak.keccakF S) : Id State))
        RATE_256 (laneAt (pad RATE_256 msg)) (n + 1) (start + RATE_256)
        (EthLib.Cryptography.Hash.Keccak.keccakF
          (absorbBlock RATE_256 (toState v) (laneAt (pad RATE_256 msg)) start)))
    have hblk : ∀ j < 136, (data.take rate).getD j 0 = byteAtOrZero (pad RATE_256 msg) (start + j) := by
      intro j hj
      rw [EthLib.Cryptography.Hash.Keccak.byteAtOrZero_pad_of_lt _ (by omega), ← hdata,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
        ite_eq_left (by simp only [rate]; omega)]
    rw [← absorbBlock_toState v _ _ start hblk, ← keccakF1600_toState]
    refine absorb_toState msg n (start + RATE_256) _ (data.drop rate) ?_ ?_ ?_ ?_
    · exact Nat.dvd_add hs (Nat.dvd_refl _)
    · simp only [List.length_drop, rate, RATE_256]
      omega
    · simp only [List.length_drop, rate]
      omega
    · intro j
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, hdata,
        rate, RATE_256, Nat.add_assoc]

/-- EthLib's Keccak-256 of a byte string is the local Keccak-256 of its bytes, at every length. -/
theorem keccak256_eq (msg : ByteArray) :
    (EthLib.Cryptography.Hash.Keccak.keccak256 msg).toList = Evm.concrete.keccak256 msg.data.toList := by
  have hsize : msg.data.toList.length = msg.size := Array.length_toList
  have h := absorb_toState msg (msg.size / 136) 0 (Vector.replicate 25 0) msg.data.toList
    (Nat.dvd_zero _) (by rw [hsize, Nat.zero_add]) (by rw [hsize])
    (fun j => by
      rw [Nat.zero_add, EthLib.Base.byteAtOrZero_eq_getD, List.getD_eq_getElem?_getD,
        Array.getD_eq_getD_getElem?, Array.getElem?_toList])
  have hz : toState (Vector.replicate 25 0) = EthLib.Cryptography.Hash.Keccak.State.zero := rfl
  rw [hz] at h
  rw [EthLib.Cryptography.Hash.Keccak.keccak256_eq_squeeze256,
    EthLib.Cryptography.Hash.Keccak.spongeAbsorb_eq, EthLib.Cryptography.Hash.Keccak.blockCount]
  change _ = digestBytes (Id.run (do
    let state ← absorbWith (fun s ↦ (pure (keccakF1600 s) : Id KeccakState)) padFirst
      (msg.data.toList.length / rate) (Vector.replicate 25 0) msg.data.toList
    pure #v[lane state 0, lane state 1, lane state 2, lane state 3]))
  rw [hsize]
  change _ = digestBytes #v[_, _, _, _]
  rw [show msg.size / RATE_256 = msg.size / 136 from rfl, ← h]
  rfl

/-- The same, for the byte list a verifier hashes. -/
theorem keccak256_list (b : List UInt8) :
    (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨b.toArray⟩).toList = Evm.concrete.keccak256 b :=
  keccak256_eq ⟨b.toArray⟩

end Comparison.Hash

/-- info: 'Comparison.Hash.keccak256_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Hash.keccak256_eq

/-- info: 'Comparison.Hash.keccak256_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Hash.keccak256_list
