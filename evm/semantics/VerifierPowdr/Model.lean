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

def rawFor (prog : Bridge.Program) : ByteArray := ⟨prog.code.toArray⟩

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

structure RepFor (prog : Bridge.Program) (c : Input) (cap pc : Nat) (xs : List Wd) (m : Mem) (credit : Nat) (e : Frame) : Prop where
  running : e.halt = .Running
  notPre : EvmSemantics.EVM.Precompile.isPrecompileWithConfig e.executionEnv.precompileConfig e.executionEnv.fork
    e.executionEnv.codeAddr = false
  fork : e.fork = .Cancun
  code : e.executionEnv.code = rawFor prog
  data : e.executionEnv.calldata = ⟨c.data.toArray⟩
  value : e.executionEnv.weiValue = liftW c.value
  pos : e.pc.toNat = pc
  stack : e.stack = xs.map liftW
  reads : Reads m e.memory
  bound : e.activeWords.toNat ≤ words cap
  paid : credit + memCost cap ≤ e.gasAvailable + MachineState.memCost e.activeWords.toNat
  depth : xs.length ≤ 1024

theorem RepFor.credit {prog : Bridge.Program} {c cap pc xs m g e} (r : RepFor prog c cap pc xs m g e) : g ≤ e.gasAvailable := by
  have w := r.bound
  have q := Nat.div_le_div_right (c := 512) (Nat.pow_le_pow_left w 2)
  have p := r.paid
  unfold memCost MachineState.memCost at p
  omega

/-- A verifier instruction never changes its environment, the suspended
callers or the world. In particular the same simulation runs at any depth. -/
structure Move (e f : Frame) : Prop where
  step : Step e f
  calls : f.callStack = e.callStack
  env : f.executionEnv = e.executionEnv
  accounts : f.accountMap = e.accountMap
  substate : f.substate = e.substate
  gas : f.gasAvailable ≤ e.gasAvailable

theorem Move.running {e f : Frame} (running : e.halt = .Running)
    (notPre : EvmSemantics.EVM.Precompile.isPrecompileWithConfig
      e.executionEnv.precompileConfig e.fork e.executionEnv.codeAddr = false)
    (step : EvmSemantics.EVM.StepRunning e f)
    (calls : f.callStack = e.callStack := by rfl)
    (env : f.executionEnv = e.executionEnv := by rfl)
    (accounts : f.accountMap = e.accountMap := by rfl)
    (substate : f.substate = e.substate := by rfl)
    (gas : f.gasAvailable ≤ e.gasAvailable := by exact Nat.sub_le _ _) : Move e f :=
  ⟨.running running notPre step, calls, env, accounts, substate, gas⟩

def Finish (e : Frame) (out : Bytes) : Prop :=
  ∃ f, Move e f ∧ f.halt = .Returned ∧ f.hReturn = ⟨out.toArray⟩

def modelFor (prog : Bridge.Program) : Model Frame := ⟨hashes, RepFor prog, Move, Finish⟩

abbrev model := modelFor .solidity

end Comparison.Pw
