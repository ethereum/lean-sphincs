import VerifierVerity.Model
import EvmYul.EVM.Proof.Memory
import EthLib.Base.Proofs.ByteList

/-! EvmYul's byte/word conversions against `Spec.toNat`, `word`, `bytes` and `load`. -/

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec

open EthLib.Base (toList_eq_data_toList)

private theorem fromBytes_rev (l : Bytes) : EvmYul.fromBytes' l.reverse = Spec.toNat l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.reverse_append, toNat_snoc, List.reverse_singleton, List.singleton_append,
      EvmYul.fromBytes', ih]
    show b.toNat + 2 ^ 8 * toNat l = _
    omega

theorem fromBE (b : ByteArray) : EvmYul.fromByteArrayBigEndian b = Spec.toNat b.data.toList := by
  rw [EvmYul.fromByteArrayBigEndian, EvmYul.fromBytesBigEndian, Function.comp_apply, toList_eq_data_toList,
    fromBytes_rev]

theorem ofBytes (b : ByteArray) : EvmYul.uInt256OfByteArray b = liftW (word b.data.toList) := by
  rw [EvmYul.uInt256OfByteArray, fromBytes_rev]
  rfl

private theorem zeroes_list (u : USize) :
    (ffi.ByteArray.zeroes u).data.toList = List.replicate u.toNat 0 := by
  simp [ffi.ByteArray.zeroes]

private theorem be_fixed (n w : Nat) : EvmYul.toBeBytesFixed n w = be w n := by
  apply List.ext_getElem
  · simp [length_be]
  · intro j h₁ h₂
    rw [EvmYul.getElem_toBeBytesFixed, getElem_be]
    simp only [EvmYul.length_toBeBytesFixed] at h₁
    apply UInt8.toNat_inj.mp
    simp [Nat.toUInt8, UInt8.toNat_ofNat']

theorem toBytes (v : Wd) : (liftW v).toByteArray.data.toList = Evm.bytes v := by
  rw [EvmYul.UInt256.toList_data_toByteArray, be_fixed, lift_nat, Evm.bytes]

private theorem read_list (b : ByteArray) (i : Nat) : (b.readBytes i 32).data.toList =
    (b.data.toList.drop i).take 32 ++ List.replicate (32 - (b.data.toList.drop i).length) 0 := by
  have hr : ∀ r : ByteArray, r.data.toList = (b.data.toList.drop i).take 32 →
      (r ++ ffi.ByteArray.zeroes { toBitVec := ((32 : Nat) : BitVec System.Platform.numBits)
        - (r.size : BitVec System.Platform.numBits) }).data.toList
      = (b.data.toList.drop i).take 32 ++ List.replicate (32 - (b.data.toList.drop i).length) 0 := by
    intro r h
    have hs : r.size = min 32 (b.data.toList.drop i).length := by
      rw [← ByteArray.size_data, ← Array.length_toList, h, List.length_take]
    rw [ByteArray.toList_data_append, zeroes_list, h, hs]
    change _ ++ List.replicate ({ toBitVec := (32 : BitVec System.Platform.numBits) -
      (↑(min 32 (b.data.toList.drop i).length) : BitVec _) } : USize).toNat _ = _
    rw [ffi.ByteArray.toNat_usizeSub_of_le _ (Nat.min_le_left ..)]
    congr 2
    omega
  unfold ByteArray.readBytes
  apply hr
  split
  · simp
  · rw [toList_eq_data_toList]

theorem load_eq (b : ByteArray) (i : Nat) :
    EvmYul.uInt256OfByteArray (b.readBytes i 32) = liftW (load b.data.toList i) := by
  rw [ofBytes, load, read_list]

end Comparison.Ve
