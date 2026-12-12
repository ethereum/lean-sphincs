module

public import VerifierPowdr.Model
public import Comparison.Decode
public import EthLib.Base.Proofs.ByteList

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (Operation UInt256)

theorem bigEndian (b : ByteArray) : EvmSemantics.Data.Bytes.bytesToBigEndianNat b =
    Spec.toNat b.data.toList := by
  rw [EvmSemantics.Data.Bytes.bytesToBigEndianNat, EthLib.Base.toList_eq_data_toList, Spec.toNat]
  simp only [Nat.mul_comm 256]

set_option maxRecDepth 4096 in
theorem runtime_size : runtime.length = 11775 := by decide +kernel

theorem at_bound {pc : Nat} {bs : List UInt8} (h : At runtime pc bs) (hne : bs ≠ []) :
    pc + bs.length < 2^256 := by
  obtain ⟨tail, he⟩ := h
  have len := congrArg List.length he
  rw [List.length_drop, List.length_append, runtime_size] at len
  have := List.length_pos_of_ne_nil hne
  omega

def Simple : Operation → Bool
  | .Push _ | .DupN _ | .SwapN _ | .Exchange _ => false
  | _ => true

private theorem simple_decode {b : ByteArray} {i : Nat} {op : Operation} (h : i < b.size)
    (dec : EvmSemantics.EVM.Decode.opcodeOf b[i] = some op) (simple : Simple op = true) :
    EvmSemantics.EVM.Decode.decodeAt b i = some (op, none) := by
  rw [EvmSemantics.EVM.Decode.decodeAt, dite_eq_left h, dec]
  cases op <;> first | rfl | contradiction

theorem Rep.decode {c cap pc xs m g e} (r : Rep c cap pc xs m g e) {tag : UInt8}
    {tail : List UInt8} {op : Operation} (atpc : At runtime pc (tag :: tail))
    (dec : EvmSemantics.EVM.Decode.opcodeOf tag = some op)
    (avail : op.availableInFork .Cancun = true) (simple : Simple op = true) :
    e.decodedOp = some op := by
  obtain ⟨lt, byte⟩ := read_tag r.code atpc
  apply EvmSemantics.EVM.State.decoded_to_op (imm := none)
  rw [EvmSemantics.EVM.State.decoded, r.pos, simple_decode lt (byte ▸ dec) simple, r.fork]
  simp [avail]

theorem Rep.succ {c cap pc xs m g e} (r : Rep c cap pc xs m g e) {tag : UInt8}
    {tail : List UInt8} (atpc : At runtime pc (tag :: tail)) : e.pc.succ.toNat = pc+1 := by
  have lt := at_bound atpc (by simp)
  rw [List.length_cons] at lt
  change (e.pc.toNat + 1) % 2^256 = pc+1
  rw [r.pos, Nat.mod_eq_of_lt (by omega)]

end Comparison.Pw
