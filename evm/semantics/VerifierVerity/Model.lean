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

def raw (prog : Bridge.Program) : ByteArray := ⟨prog.code.toArray⟩
def jumps (prog : Bridge.Program) := D_J (raw prog) ⟨0⟩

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

/-- `lookupMemory` shortcuts reads past the active words to zero. -/
def Active (m : Mem) (aw : UInt256) : Prop :=
  ∀ i, aw.toNat * 32 ≤ i → m i 32 = List.replicate 32 0

structure Rep (prog : Bridge.Program) (c : Input) (cap pc : Nat) (xs : List Wd) (m : Mem) (credit : Nat) (e : Frame) : Prop where
  code : e.executionEnv.code = raw prog
  data : e.executionEnv.calldata = ⟨c.data.toArray⟩
  value : e.executionEnv.weiValue = liftW c.value
  pos : e.pc.toNat = pc
  stack : e.stack = xs.map liftW
  reads : Reads m e.memory
  active : Active m e.activeWords
  bound : e.activeWords.toNat ≤ words cap
  paid : credit + memCost cap ≤ e.gasAvailable.toNat + Cₘ e.activeWords
  depth : xs.length ≤ 1024
  small : cap < 2^32

/-- The simulated instructions change only the local machine and never mint gas. -/
structure Move (prog : Bridge.Program) (e f : Frame) : Prop where
  run : ∀ k : Nat, X (k+2) (jumps prog) e = X (k+1) (jumps prog) f
  world : f.toState = e.toState
  gas : f.gasAvailable.toNat ≤ e.gasAvailable.toNat

def Finish (prog : Bridge.Program) (e : Frame) (out : Bytes) : Prop :=
  ∀ k : Nat, ∃ f, X (k+2) (jumps prog) e = .ok (.success f ⟨out.toArray⟩)

def modelFor (prog : Bridge.Program) : Model Frame := ⟨hashes, Rep prog, Move prog, Finish prog⟩

abbrev model := modelFor .solidity

def debit (e : Frame) (fee : Nat) : Frame :=
  { e with gasAvailable := e.gasAvailable - UInt256.ofNat fee }

end Comparison.Ve
