module

public import Comparison.Simulation
public import Powdr
public import Proof.Evm.Bytes
public import Proof.Evm.Concrete

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (UInt256 MachineState)
open EvmSemantics.EVM (Step)

abbrev Frame := EvmSemantics.EVM.State

def raw : ByteArray := ⟨runtime.toArray⟩

def liftW (w : Wd) : UInt256 := ⟨w.toFin⟩

@[simp] theorem lift_nat (w : Wd) : (liftW w).toNat = w.toNat := rfl

def hashes : Hashes Id :=
  { concrete with keccak256 := fun b => Spec.be 32 (EvmSemantics.keccak256 ⟨b.toArray⟩).toNat }

theorem hash_eq (b : ByteArray) : liftW (Evm.hash hashes b.data.toList) = EvmSemantics.keccak256 b := by
  simp only [Evm.hash, hashes, word, toNat_be, Array.toArray_toList]
  generalize EvmSemantics.keccak256 b = x
  apply congrArg UInt256.mk
  apply Fin.ext
  change (x.toNat % 256^32) % 2^256 = x.toNat
  have h : x.toNat < 2^256 := x.val.isLt
  rw [show 256^32 = (2:Nat)^256 by decide, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h]

structure Rep (c : Input) (cap pc : Nat) (xs : List Wd) (m : Mem) (credit : Nat) (e : Frame) : Prop where
  running : e.halt = .Running
  calls : e.callStack = []
  notPre : EvmSemantics.EVM.Precompile.isPrecompileWithConfig e.executionEnv.precompileConfig e.executionEnv.fork
    e.executionEnv.codeAddr = false
  fork : e.fork = .Cancun
  code : e.executionEnv.code = raw
  data : e.executionEnv.calldata = ⟨c.data.toArray⟩
  value : e.executionEnv.weiValue = liftW c.value
  pos : e.pc.toNat = pc
  stack : e.stack = xs.map liftW
  reads : Reads m e.memory
  bound : e.activeWords.toNat ≤ words cap
  paid : credit + memCost cap ≤ e.gasAvailable + MachineState.memCost e.activeWords.toNat
  depth : xs.length ≤ 1024

theorem Rep.credit {c cap pc xs m g e} (r : Rep c cap pc xs m g e) : g ≤ e.gasAvailable := by
  have w := r.bound
  have q := Nat.div_le_div_right (c := 512) (Nat.pow_le_pow_left w 2)
  have p := r.paid
  unfold memCost MachineState.memCost at p
  omega

def Finish (e : Frame) (out : Bytes) : Prop :=
  ∃ f, Step e f ∧ f.halt = .Returned ∧ f.callStack = [] ∧ f.hReturn = ⟨out.toArray⟩

def model : Model Frame := ⟨hashes, Rep, Step, Finish⟩

end Comparison.Pw
