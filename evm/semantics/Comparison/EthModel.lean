module

public import Comparison.Bridge
public import Comparison.Eth
public import Proof.Evm.Concrete

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (Evm validJumpDestinations)

abbrev Frame := Evm fork Nat

def raw : ByteArray := ⟨runtime.toArray⟩

def hashes : Hashes Id := { concrete with keccak256 := fun b =>
  (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨b.toArray⟩).toList }

structure Rep (c : Input) (cap pc : Nat) (xs : List Wd) (m : Mem) (credit : Nat) (e : Frame) : Prop where
  running : e.running = true
  error : e.error = none
  code : e.code = raw
  flags : e.validJumpDestinations = validJumpDestinations raw
  data : e.message.data = ⟨c.data.toArray⟩
  value : e.message.value = c.value
  pos : e.pc = pc
  stack : e.stack.val = xs
  reads : Reads m e.memory
  aligned : e.memory.size % 32 = 0
  bound : e.memory.size ≤ 32 * words cap
  paid : credit + memCost cap ≤ e.gas + memCost e.memory.size

def Move (e f : Frame) : Prop :=
  e.running = true ∧ EthLib.Execution.Evm.step fork e = .ok (.next f)

def Finish (e : Frame) (out : Bytes) : Prop :=
  ∃ f, Move e f ∧ f.running = false ∧ f.error = none ∧ f.output.data.toList = out

def model : Model Frame := ⟨hashes, Rep, Move, Finish⟩

end Comparison.Eth
