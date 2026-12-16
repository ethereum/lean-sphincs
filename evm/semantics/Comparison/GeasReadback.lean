import Comparison.CallerMeter
import VerifierPowdr.Buffer
import VerifierPowdr.Stack
import VerifierVerity.Memory
import VerifierVerity.Stack

namespace Comparison
open leanSphincs leanSphincs.Evm Spec Bridge

/-- Observations at the resumption PC. On failure MLOAD may still see any
old word. The masked bit must nevertheless be zero. -/
def Readback (d : Option Bool) (status : Nat) (data beforeMem afterMem : ByteArray)
    (loaded masked : Nat) : Prop :=
  masked = (if d = some true then 1 else 0) ∧
  match d with
  | none => status = 0 ∧ data.data.toList = [] ∧ afterMem = beforeMem
  | some ok => status = 1 ∧ data.data.toList = answer ok ∧ loaded = (if ok then 1 else 0)

namespace Eth.Harness
open EthLib.Execution.Evm (memoryReadBytes)

def Read (d : Option Bool) (e post : Frame) : Prop :=
  let status := post.stack.val.headD 0
  let loaded := word (memoryReadBytes post.memory 0 32).data.toList
  Readback d status.toNat post.returnData e.memory post.memory loaded.toNat (status &&& loaded).toNat

theorem readback {d : Option Bool} {rest : List Wd} {e post : Frame}
    (h : Returned d rest e post) : Read d e post := by
  unfold Read Readback
  dsimp only
  rw [caller_bit h]
  cases d with
  | none =>
    obtain ⟨st, data, mem⟩ := h
    rw [st]
    exact ⟨rfl, rfl, data, mem⟩
  | some b =>
    obtain ⟨st, data, mem⟩ := h
    rw [st, mem, data, answer, word_bytes]
    cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Eth.Harness

private def contents (buf : ByteArray) : Mem := slice buf.data.toList

namespace Pw
open EvmSemantics (MachineState UInt256)
open EvmSemantics.EVM.State (writeReturn)

def Read (d : Option Bool) (e post : Frame) : Prop :=
  let status := post.stack.headD (liftW 0)
  let loaded := MachineState.readWord post.memory 0
  Readback d status.toNat post.returnData e.memory post.memory loaded.toNat (status.land loaded).toNat

private theorem read_return (buf out : ByteArray) (ok : Bool) (h : out.data.toList = answer ok) :
    MachineState.readWord (writeReturn buf out 0 32) 0 = liftW (if ok then 1 else 0) := by
  have len : out.size = 32 := by simpa [answer, length_bytes] using congrArg List.length h
  have copy : out.extract 0 (min out.size 32) = out := by
    rw [min_eq_left len.le, ByteArray.extract_zero_size]
  have reads : Reads (contents buf) buf := fun _ _ => rfl
  have r := Reads.writeBytes (a := 0) reads h
  rw [len] at r
  rw [writeReturn, copy, ite_eq_right (by omega), Reads.readWord r, answer, ← store, store_self, word_bytes]

theorem readback {d : Option Bool} {e post : Frame} {rest : List UInt256}
    (st : post.stack = liftW (if d.isSome then 1 else 0) :: rest)
    (data : post.returnData.data.toList = (d.map answer).getD [])
    (mem : post.memory = writeReturn e.memory post.returnData 0 32) : Read d e post := by
  unfold Read Readback
  dsimp only
  rw [st, mem, List.headD_cons]
  cases d with
  | none =>
    have empty : post.returnData = ⟨#[]⟩ := Ve.bytes_eq data
    rw [empty, Reads.readWord (m := contents (writeReturn e.memory ⟨#[]⟩ 0 32)) (fun _ _ => rfl),
      ← lift_and]
    refine ⟨?_, rfl, rfl, rfl⟩
    simp
  | some b =>
    rw [read_return _ _ b data, ← lift_and]
    cases b <;> exact ⟨rfl, rfl, data, rfl⟩

end Pw

namespace Ve
open EvmYul (MachineState UInt256)

def Read (d : Option Bool) (e post : Frame) : Prop :=
  let status := post.stack.headD (liftW 0)
  let loaded := post.toMachineState.lookupMemory (liftW 0)
  Readback d status.toNat post.returnData e.memory post.memory loaded.toNat (status.land loaded).toNat

private theorem read_zero (m : MachineState) (active : 0 < m.activeWords.toNat)
    (fits : m.activeWords.toNat * 32 < 2^256) :
    m.lookupMemory (liftW 0) = liftW (word (contents m.memory 0 32)) := by
  unfold MachineState.lookupMemory
  split
  · rename_i h
    rcases h with h | h
    · change m.memory.size ≤ 0 at h
      have noBytes : m.memory.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      rw [contents, noBytes]
      rfl
    · change (m.activeWords.toBitVec * (32 : Wd)).toNat ≤ 0 at h
      rw [BitVec.toNat_mul] at h
      change m.activeWords.toNat * 32 % 2^256 ≤ 0 at h
      rw [Nat.mod_eq_of_lt fits] at h
      omega
  · dsimp only
    rw [fromBE, read_eq _ _ _ (by decide)]
    rfl

private theorem read_return (buf out : ByteArray) (ok : Bool) (h : out.data.toList = answer ok) :
    word (contents (out.write 0 buf 0 (min (UInt256.ofNat 32) (.ofNat out.size)).toNat) 0 32) =
      (if ok then 1 else 0) := by
  have len : out.size = 32 := by simpa [answer, length_bytes] using congrArg List.length h
  have reads : Reads (contents buf) buf := fun _ _ => rfl
  have copy := write_eq reads out 0 0 32 (by decide)
  rw [len]
  change word (slice (out.write 0 buf 0 32).data.toList 0 32) = _
  rw [← copy, h, answer, slice_bytes, ← store, store_self, word_bytes]

theorem readback {d : Option Bool} {e post : Frame} {rest : List UInt256}
    (st : post.stack = liftW (if d.isSome then 1 else 0) :: rest)
    (data : post.returnData.data.toList = (d.map answer).getD [])
    (mem : post.memory = post.returnData.write 0 e.memory 0 (min (UInt256.ofNat 32) (.ofNat post.returnData.size)).toNat)
    (active : 0 < post.activeWords.toNat) (fits : post.activeWords.toNat * 32 < 2^256) : Read d e post := by
  unfold Read Readback
  dsimp only
  rw [st, List.headD_cons, read_zero _ active fits, lift_and, mem]
  cases d with
  | none =>
    rw [bytes_eq data]
    refine ⟨?_, rfl, rfl, rfl⟩
    simp
  | some b =>
    rw [read_return _ _ b data]
    cases b <;> exact ⟨rfl, rfl, data, rfl⟩

end Ve
end Comparison
