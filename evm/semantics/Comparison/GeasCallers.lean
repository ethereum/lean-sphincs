import Comparison.GeasPwNested
import Comparison.GeasVeCall

/-! Non-vacuity witnesses at the exact forwarding threshold. Start at the
STATICCALL with the input and output overlapping. No caller postcondition,
callee result or successful decode is needed to construct these states. -/

namespace Comparison
open leanSphincs leanSphincs.Evm Spec

private def capacity (n : Nat) := max 1 ((n + 31) / 32)

private theorem full_slice (bs : Bytes) : slice bs 0 bs.length = bs := by simp [slice]

namespace Pw
open EvmSemantics (Account AccountAddress MachineState Substate UInt256)

private def callee := AccountAddress.ofUInt256 (UInt256.ofNat 0x3000)

def callerAtCap (bs : Bytes) : Frame :=
  let e := powdrInit [0xfa, 0x00] 77867
  let accounts := e.accountMap.set callee { Account.empty with code := rawFor .geas }
  { e with
    accountMap := accounts
    substate := { Substate.empty with originalAccountMap := accounts, accessedAccounts := [callee] }
    memory := ⟨bs.toArray⟩
    activeWords := .ofNat (capacity bs.length)
    stack := [.ofNat 77867, .ofNat 0x3000, liftW 0, .ofNat bs.length, liftW 0, liftW 32] }

theorem callerAtCap_ready (bs : Bytes) (size : bs.length < 2^32) :
    Poised ⟨bs, 0⟩ (.ofNat 77867) (.ofNat 0x3000) (liftW 0) (.ofNat bs.length) (liftW 0) (liftW 32)
      [] (callerAtCap bs) := by
  have len : (UInt256.ofNat bs.length).toNat = bs.length := Nat.mod_eq_of_lt (by omega : bs.length < 2^256)
  have cap : (UInt256.ofNat (capacity bs.length)).toNat = capacity bs.length :=
    Nat.mod_eq_of_lt (by unfold capacity; omega : capacity bs.length < 2^256)
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, .inr ?_, .inr ?_, le_rfl, le_rfl⟩
  · exact (by decide +kernel : (EvmSemantics.EVM.Precompile.isPrecompileWithConfig
      (powdrEnv []).precompileConfig .Cancun powdrAddress) = false)
  · exact (by decide : 0 < 2)
  · exact (by decide : 6 ≤ 1024)
  · exact (by decide : 0 < 1024)
  · exact (by decide +kernel : ({ Substate.empty with accessedAccounts := [callee] } : Substate).isWarmAccount callee = true)
  · exact (by decide +kernel : (EvmSemantics.EVM.Precompile.isPrecompileWithConfig
      (powdrEnv []).precompileConfig .Cancun callee) = false)
  · change (((powdrInit [0xfa, 0x00] 77867).accountMap.set callee
      { Account.empty with code := rawFor .geas }) callee).code = rawFor .geas
    rw [EvmSemantics.AccountMap.get_set_same]
  · apply byteArray_eq
    rw [len, readPadded_eq]
    change slice bs.toArray.toList 0 bs.length = bs
    rw [List.toList_toArray, full_slice]
  · change 0 + _ ≤ 32 * (UInt256.ofNat (capacity bs.length)).toNat
    rw [len, cap]; unfold capacity; omega
  · change 0 + 32 ≤ 32 * (UInt256.ofNat (capacity bs.length)).toNat
    rw [cap]; unfold capacity; omega

end Pw

namespace Ve
open EvmYul (Account AccountMap UInt256)

def capArgs (n : Nat) : CallArgs :=
  ⟨.ofNat 0x3000, liftW 0, .ofNat n, liftW 0, liftW 32, []⟩

private def target := EvmYul.AccountAddress.ofUInt256 (UInt256.ofNat 0x3000)
private def verifier : Account .EVM := { (default : Account .EVM) with code := raw .geas }

def callerAtCap (bs : Bytes) : Frame :=
  let accounts := (∅ : AccountMap .EVM).insert target verifier
  { (default : Frame) with
    accountMap := accounts
    σ₀ := accounts
    executionEnv := { (default : EvmYul.ExecutionEnv .EVM) with
      code := ⟨#[0xfa, 0x00]⟩, codeOwner := Fin.ofNat _ 0x1000, depth := 0 }
    substate := (default : EvmYul.Substate).addAccessedAccount target
    memory := ⟨bs.toArray⟩
    activeWords := .ofNat (capacity bs.length)
    gasAvailable := .ofNat 77867
    stack := (capArgs bs.length).stack (.ofNat 77867) }

theorem callerAtCap_ready (bs : Bytes) (size : bs.length < 2^32) :
    Ready ⟨bs, 0⟩ (callerAtCap bs) (capArgs bs.length) ∧ (callerAtCap bs).activeWords.toNat * 32 < 2^256 := by
  have len : (capArgs bs.length).inSize.toNat = bs.length := ofNat_toNat (by omega)
  have cap : (callerAtCap bs).activeWords.toNat = capacity bs.length :=
    ofNat_toNat (n := capacity bs.length) (by unfold capacity; omega)
  refine ⟨⟨rfl, rfl, ?_, ?_, le_rfl, ?_, ?_, ⟨verifier, ?_, rfl⟩, rfl, len, ?_, .inr ?_, .inr ?_⟩, ?_⟩
  · exact (by decide : 0 + 6 ≤ 1024)
  · exact (by decide : 0 < 1024)
  · change ((default : EvmYul.Substate).addAccessedAccount target).accessedAccounts.contains target = true
    simp [EvmYul.Substate.addAccessedAccount]
  · exact (by decide +kernel : target ∉ EvmYul.π)
  · change ((∅ : AccountMap .EVM).insert target verifier).get? target = some verifier
    simp
  · apply bytes_eq
    rw [len, read_eq _ _ _ size]
    change slice bs.toArray.toList 0 bs.length = bs
    rw [List.toList_toArray, full_slice]
  · rw [cap, len]
    change 0 + bs.length ≤ 32 * capacity bs.length
    unfold capacity; omega
  · rw [cap]
    change 0 + 32 ≤ 32 * capacity bs.length
    unfold capacity; omega
  · rw [cap]; unfold capacity; omega

end Ve
end Comparison
