module

public import LeanSphincsFv.Code
public import EthLib.Execution.Proofs.Evm.Logic.MeterReach
public import EthLib.Execution.Proofs.Evm.Machine.JumpDest

/-!
# The check of the state gas meter on a list of bytes

- `SupportedCode` reads the code one index at a time; on a code of kilobytes the kernel pays for
  each index again, so evaluating it there is too slow.
- The same check here walks the list of bytes once, consuming it, and the list of a code stored as
  one number comes from one shift of the number for each byte.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic

/-- Whether an opcode byte passes the check of `SupportedCode`, given the byte after it. -/
def opSupported (b next : UInt8) : Bool :=
  (Op.decode b).all fun op => meterSupported op || op == .gas &&
    (Op.decode next).any fun n => (callKindOf n).isSome

/-- The bytes of data after an opcode byte: 1 to 32 for PUSH1 to PUSH32, else none. -/
def pushWidth (b : UInt8) : Nat :=
  if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then b.toNat - 0x5f else 0

/-- The check of `SupportedCode` on the bytes from an opcode, over at most `fuel` opcodes. -/
def supportedFrom : Nat → List UInt8 → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | fuel + 1, b :: rest =>
    -- Past the end the next byte reads as 0, as `byteAtOrZero` gives.
    opSupported b (rest.headD 0) && supportedFrom fuel (rest.drop (pushWidth b))

/-- The check of `SupportedCode` on a whole list of bytes. -/
def supportedList (bytes : List UInt8) : Bool := supportedFrom bytes.length bytes

/-- A byte of the code, 0 past its end, is the head of its bytes from that index. -/
theorem byteAtOrZero_eq_headD (code : ByteArray) (i : Nat) :
    byteAtOrZero code i = (code.data.toList.drop i).headD 0 := by
  unfold byteAtOrZero
  split
  · rename_i h
    rw [List.drop_eq_getElem_cons (by simpa using h)]
    simp [ByteArray.getElem_eq_getElem_data]
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl

/-- The check along the opcode positions from `pc` is the check on the bytes from `pc`. -/
theorem all_opcodePositionsFrom (code : ByteArray) : ∀ fuel pc,
    (opcodePositionsFrom code fuel pc).all
        (fun pc => opSupported (byteAtOrZero code pc) (byteAtOrZero code (pc + 1))) =
      supportedFrom fuel (code.data.toList.drop pc)
  | 0, _ => by simp [opcodePositionsFrom, supportedFrom]
  | fuel + 1, pc => by
    unfold opcodePositionsFrom
    split
    · rename_i h
      have hl : pc < code.data.toList.length := by simpa using h
      have hb : byteAtOrZero code pc = code.data.toList[pc] := by
        rw [byteAtOrZero_eq_headD, List.drop_eq_getElem_cons hl]
        rfl
      have hn : nextOpcode code pc = pc + 1 + pushWidth (byteAtOrZero code pc) :=
        nextOpcode_eq code pc
      rw [List.all_cons, all_opcodePositionsFrom code fuel, hn, ← List.drop_drop,
        byteAtOrZero_eq_headD code (pc + 1), hb, List.drop_eq_getElem_cons hl, supportedFrom]
    · rename_i h
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      rfl

/-- `SupportedCode` is the check on the list of the bytes of the code. -/
theorem supportedCode_eq (code : ByteArray) :
    SupportedCode code = supportedList code.data.toList := by
  rw [supportedList, Array.length_toList, ByteArray.size_data]
  exact all_opcodePositionsFrom code code.size 0

/-- The bytes of a code stored as a number, one shift of the number each. -/
theorem data_toList_ofNat (n size : Nat) :
    (NatCode.ofNat n size).data.toList = (List.range size).map (NatCode.natByte n size) := by
  apply List.ext_getElem
  · simp [NatCode.ofNat]
  · intro i _ _
    simp [NatCode.ofNat]

/-- **The code passes the check of the state gas meter of EIP-8037**: it creates and calls
nothing, and it uses no GAS opcode. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
  rw [supportedCode_eq, CODE, data_toList_ofNat]
  decide +kernel

end LeanSphincsFv
