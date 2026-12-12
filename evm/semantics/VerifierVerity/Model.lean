import Comparison.Simulation
import Comparison.Decode
import Proof.Evm.Bytes
import Proof.Evm.Concrete
import EvmYul.EVM.Proof.Interpreter

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256 Operation)
open EvmYul.EVM (X D_J Cₘ)

abbrev Frame := EvmYul.EVM.State
abbrev Opcode := Operation .EVM

def raw : ByteArray := ⟨runtime.toArray⟩
def jumps := D_J raw ⟨0⟩

def liftW (w : Wd) : UInt256 := ⟨w⟩
@[simp] theorem lift_nat (w : Wd) : (liftW w).toNat = w.toNat := rfl

def digest (b : ByteArray) : UInt256 := .ofNat (EvmYul.fromByteArrayBigEndian (ffi.KEC b))

def hashes : Hashes Id :=
  { concrete with keccak256 := fun b => Spec.be 32 (digest ⟨b.toArray⟩).toNat }

theorem hash_eq (b : ByteArray) : liftW (Evm.hash hashes b.data.toList) = digest b := by
  simp only [Evm.hash, hashes, word, toNat_be, Array.toArray_toList]
  generalize digest b = x
  apply congrArg UInt256.mk
  apply BitVec.eq_of_toNat_eq
  change (x.toNat % 256^32) % 2^256 = x.toNat
  have h : x.toNat < 2^256 := x.val.isLt
  rw [show 256^32 = (2:Nat)^256 by decide, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h]

structure Rep (c : Input) (cap pc : Nat) (xs : List Wd) (m : Mem) (credit : Nat) (e : Frame) : Prop where
  code : e.executionEnv.code = raw
  data : e.executionEnv.calldata = ⟨c.data.toArray⟩
  value : e.executionEnv.weiValue = liftW c.value
  perm : e.executionEnv.perm = true
  pos : e.pc.toNat = pc
  stack : e.stack = xs.map liftW
  reads : Reads m e.memory
  bound : e.activeWords.toNat ≤ words cap
  paid : credit + memCost cap ≤ e.gasAvailable.toNat + Cₘ e.activeWords
  depth : xs.length ≤ 1024
  small : cap < 2^32

def Move (e f : Frame) : Prop := ∀ k : Nat, X (k+2) jumps e = X (k+1) jumps f

def Finish (e : Frame) (out : Bytes) : Prop :=
  ∀ k : Nat, ∃ f, X (k+2) jumps e = .ok (.success f ⟨out.toArray⟩)

def model : Model Frame := ⟨hashes, Rep, Move, Finish⟩

def debit (e : Frame) (fee : Nat) : Frame :=
  { e with gasAvailable := e.gasAvailable - UInt256.ofNat fee }

end Comparison.Ve
