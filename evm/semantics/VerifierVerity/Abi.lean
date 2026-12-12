import VerifierVerity.Run
import Compiler.Proofs.YulGeneration.Backends.EvmYulLeanStateBridge
import Verity.EVM.Frame

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec
open Compiler.Proofs.YulGeneration.Backends.StateBridge (calldataToByteArray)
open Verity.EVM.Frame
open Verity.Core (Uint256)

private def wordBytes (w : Nat) := ByteArray.ofFn fun i : Fin 32 =>
  UInt8.ofNat (w / 2^((31 - i.val) * 8) % 256)

private theorem wordBytes_eq (w : Nat) : (wordBytes w).data.toList = be 32 w := by
  apply List.ext_getElem
  · simp [wordBytes, length_be]
  · intro i h₁ h₂
    rw [getElem_be, Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data]
    have pow : 2 ^ ((31 - i) * 8) = (256 : Nat) ^ (31 - i) := by
      rw [Nat.mul_comm, Nat.pow_mul]
    apply UInt8.toNat_inj.mp
    simp [wordBytes, pow, Nat.toUInt8]

private theorem fold_eq (ws : List Nat) (b : ByteArray) :
    (ws.foldl (fun a w => a ++ wordBytes w) b).data.toList = b.data.toList ++ ws.flatMap (be 32) := by
  induction ws generalizing b with
  | nil => simp
  | cons w ws ih => rw [List.foldl_cons, ih, ByteArray.toList_data_append, wordBytes_eq,
      List.flatMap_cons, List.append_assoc]

private def chunks : Nat → Bytes → List Nat
  | 0, _ => []
  | n+1, b => Spec.toNat (b.take 32) :: chunks n (b.drop 32)

private theorem chunks_eq (n : Nat) (b : Bytes) (len : b.length = n * 32) :
    (chunks n b).flatMap (be 32) = b := by
  induction n generalizing b with
  | zero => simp_all [chunks]
  | succ n ih =>
    have h := be_toNat (b.take 32)
    rw [List.length_take, Nat.min_eq_left (by omega)] at h
    rw [chunks, List.flatMap_cons, h, ih _ (by rw [List.length_drop]; omega), List.take_append_drop]

/-- The selector is separate from the word list in Verity's state bridge. -/
def arguments (sig : Bytes) (p r m n : Wd) : List Nat :=
  let tail := sig ++ List.replicate ((32 - sig.length % 32) % 32) 0
  [p.toNat, r.toNat, m.toNat, n.toNat, 160, sig.length] ++ chunks (tail.length / 32) tail

def input (sig : Bytes) (p r m n : Wd) : Input :=
  ⟨(calldataToByteArray 0xf2fd7e98 (arguments sig p r m n)).data.toList, 0⟩

theorem input_eq (sig : Bytes) (p r m n : Wd) : input sig p r m n = abi sig p r m n := by
  let tail := sig ++ List.replicate ((32 - sig.length % 32) % 32) 0
  have h : tail.length = tail.length / 32 * 32 := by
    simp only [tail, List.length_append, List.length_replicate]
    omega
  have sel : (calldataToByteArray 0xf2fd7e98 []).data.toList = [0xf2,0xfd,0x7e,0x98] := by decide +kernel
  unfold input
  change Input.mk (((arguments sig p r m n).foldl (fun a w => a ++ wordBytes w)
    (calldataToByteArray 0xf2fd7e98 [])).data.toList) 0 = _
  rw [fold_eq, sel, arguments, List.flatMap_append, chunks_eq _ tail h]
  simp only [abi, bytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, tail]

/-- Project the one-word successful return into Verity's word-addressed CALL interface. -/
def callee (out : Bytes) : CalleeResult :=
  ⟨1, ⟨1, fun _ => Uint256.ofNat (word out).toNat⟩⟩

theorem caller_result (caller : CallerFrame) (offset : Nat) (b : Bool) :
    let t := applyCallResultToCaller caller offset 1 (callee (answer b))
    t.success = 1 ∧ returndataSize t.frame = 1 ∧
      t.frame.memory offset = (if b then 1 else 0) ∧
      (∀ i, i ≠ offset → t.frame.memory i = caller.memory i) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change (applyCallToCaller caller offset 1 (callee (answer b))).memory offset = _
    rw [external_call_copies_returnData_word caller offset 1 (callee (answer b)) offset
        (by change offset ≤ offset ∧ offset < offset + 1; omega)]
    simp only [callee, answer, word_bytes]
    cases b <;> rfl
  · exact fun i h => external_call_preserves_caller_memory_outside_output_buffer caller offset 1 _ i (by omega)

end Comparison.Ve
