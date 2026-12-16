module

public import Comparison.PwWorld

/-! Cancun STATICCALL in the powdr transition system. Both ranges are charged
before the EIP-150 cap, even on a depth failure. -/

@[expose] public section
namespace Comparison.Pw.Nested
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (AccountAddress UInt256 MachineState)
open EvmSemantics.EVM (Step Steps Gas.staticcallCommitted Gas.forwardGas Gas.accountColdSurcharge
  Gas.delegationAccessCost Precompile.isPrecompileWithConfig)

structure Site (gw aw io is oo os : UInt256) (rest : List UInt256) (e : Frame) : Prop where
  running : e.halt = .Running
  fork : e.fork = .Cancun
  caller : Precompile.isPrecompileWithConfig e.executionEnv.precompileConfig e.fork
    e.executionEnv.codeAddr = false
  pos : e.pc.toNat < e.executionEnv.code.size
  op : e.executionEnv.code[e.pc.toNat] = 0xfa
  stack : e.stack = gw :: aw :: io :: is :: oo :: os :: rest
  height : e.stack.length ≤ 1024

structure PoisedFor (pr : Bridge.Program) (c : Input) (gw aw io is oo os : UInt256)
    (rest : List UInt256) (e : Frame) : Prop extends Site gw aw io is oo os rest e where
  depth : e.executionEnv.depth < 1024
  target : Precompile.isPrecompileWithConfig e.executionEnv.precompileConfig e.fork
    (AccountAddress.ofUInt256 aw) = false
  code : (e.accountMap (AccountAddress.ofUInt256 aw)).code = rawFor pr
  value : c.value = 0
  input : MachineState.readPadded e.memory io.toNat is.toNat = ⟨c.data.toArray⟩

def cost (e : Frame) (aw io is oo os : UInt256) : Nat :=
  (if e.substate.isWarmAccount (AccountAddress.ofUInt256 aw) then 100 else 2600) +
    MachineState.memExpansionDelta2 e.activeWords.toNat io.toNat is.toNat oo.toNat os.toNat

def grant (e : Frame) (gw aw io is oo os : UInt256) : Nat :=
  let g := e.gasAvailable - cost e aw io is oo os
  Nat.min gw.toNat (g - g / 64)

def active (e : Frame) (io is oo os : UInt256) : UInt256 :=
  e.activeWordsAfterUInt256_2 io.toNat is.toNat oo.toNat os.toNat

def entry (pr : Bridge.Program) (c : Input) (e : Frame) (gw aw io is oo os : UInt256)
    (rest : List UInt256) : Frame :=
  ({ e with gasAvailable := e.gasAvailable - cost e aw io is oo os - grant e gw aw io is oo os
            activeWords := active e io is oo os }).enterCallFor .StaticCall rest
    (AccountAddress.ofUInt256 aw) ⟨0⟩ ⟨c.data.toArray⟩ (rawFor pr) (grant e gw aw io is oo os)
    oo.toNat os.toNat

def suspended (e : Frame) (gw aw io is oo os : UInt256) (rest : List UInt256) : EvmSemantics.EVM.Frame :=
  { pc := e.pc.succ, stack := rest
    gasAvailable := e.gasAvailable - cost e aw io is oo os - grant e gw aw io is oo os
    activeWords := active e io is oo os, memory := e.memory, returnData := e.returnData
    executionEnv := e.executionEnv, retOffset := oo.toNat, retSize := os.toNat
    snapAccountMap := e.accountMap
    snapSubstate := e.substate.addAccessedAccount (AccountAddress.ofUInt256 aw) }

variable {pr : Bridge.Program} {c : Input} {gw aw io is oo os : UInt256} {rest : List UInt256}
  {e : Frame}

private theorem Site.decode (p : Site gw aw io is oo os rest e) : e.decodedOp = some .STATICCALL := by
  have dec := simple_decode (op := .STATICCALL) p.pos (by rw [p.op]; rfl) rfl
  apply EvmSemantics.EVM.State.decoded_to_op (imm := none)
  rw [EvmSemantics.EVM.State.decoded, dec, p.fork]
  rfl

private theorem Site.delegate (p : Site gw aw io is oo os rest e) :
    e.delegateOf (AccountAddress.ofUInt256 aw) = none := by
  rw [EvmSemantics.EVM.State.delegateOf, show e.executionEnv.fork = .Cancun from p.fork]; rfl

theorem Site.committed (p : Site gw aw io is oo os rest e) :
    Gas.staticcallCommitted e io is oo os aw = cost e aw io is oo os := by
  rw [Gas.staticcallCommitted, Gas.accountColdSurcharge, Gas.delegationAccessCost, p.delegate,
    show e.executionEnv.fork = .Cancun from p.fork, cost]
  cases e.substate.isWarmAccount (AccountAddress.ofUInt256 aw)
  · change 100 + MachineState.memExpansionDelta2 _ _ _ _ _ + 2500 =
      2600 + MachineState.memExpansionDelta2 _ _ _ _ _
    rw [Nat.add_right_comm]
  · rfl

theorem Site.forward (p : Site gw aw io is oo os rest e) :
    grant e gw aw io is oo os = Gas.forwardGas e.executionEnv.fork
      (e.gasAvailable - Gas.staticcallCommitted e io is oo os aw) gw.toNat := by
  rw [p.committed, show e.executionEnv.fork = .Cancun from p.fork]; rfl

theorem grant_le : grant e gw aw io is oo os ≤ e.gasAvailable - cost e aw io is oo os :=
  (Nat.min_le_right _ _).trans (Nat.sub_le _ _)

theorem PoisedFor.enter (p : PoisedFor pr c gw aw io is oo os rest e)
    (paid : cost e aw io is oo os ≤ e.gasAvailable) :
    Step e (entry pr c e gw aw io is oo os rest) := by
  have code : e.callTargetCode (AccountAddress.ofUInt256 aw) = rawFor pr := by
    rw [EvmSemantics.EVM.State.callTargetCode, p.delegate]; exact p.code
  have st := EvmSemantics.EVM.StepRunning.staticcall e gw aw io is oo os rest
    (grant e gw aw io is oo os) p.decode p.stack (by rw [p.committed]; exact paid)
    (Nat.not_le.mpr p.depth) p.forward (by rw [p.committed]; exact grant_le)
    (by have := p.height; change e.stack.length + 1 ≤ 1024 + 6; omega)
  rw [p.committed, p.input, code] at st
  exact .running p.running p.caller st

theorem PoisedFor.start (p : PoisedFor pr c gw aw io is oo os rest e) :
    StartFor pr c (grant e gw aw io is oo os) (entry pr c e gw aw io is oo os rest) := by
  refine ⟨rfl, p.target, p.fork, rfl, rfl, ?_, rfl, rfl, rfl, rfl, le_rfl⟩
  rw [p.value]; rfl

private theorem Site.saved (p : Site gw aw io is oo os rest e) :
    (entry pr c e gw aw io is oo os rest).callStack = suspended e gw aw io is oo os rest :: e.callStack := by
  rw [entry, EvmSemantics.EVM.State.enterCallFor]
  simp only [EvmSemantics.EVM.State.delegateOf, show e.executionEnv.fork = .Cancun from p.fork]
  rfl

private theorem resume {x : Frame} {out : SmallStep.Halt} {s : EvmSemantics.EVM.Frame}
    (halt : x.halt = haltKind out) (data : x.hReturn = payload out)
    (calls : x.callStack = s :: e.callStack) (kind : s.createAddr = none)
    (accounts : x.accountMap = s.snapAccountMap) (substate : x.substate = s.snapSubstate) :
    Step x (x.resumeWith s e.callStack (flag out) (payload out) x.gasAvailable
      s.snapAccountMap s.snapSubstate) := by
  rw [← data]
  cases out with
  | ret _ =>
    rw [← accounts, ← substate]
    exact .returning (.callReturnSuccess x s _ (.inr halt) calls kind)
  | revert _ => exact .returning (.callReturnRevert x s _ halt calls kind)

/-- A linked invocation: the refunded gas, bytes and world are those of the
actual child. RETURN(false) pushes one, REVERT pushes zero. -/
structure Invocation (pr : Bridge.Program) (c : Input) (gw aw io is oo os : UInt256)
    (rest : List UInt256) (e child after : Frame) : Prop where
  step : Step e (entry pr c e gw aw io is oo os rest)
  run : Exit pr c (entry pr c e gw aw io is oo os rest) child
  saved : child.callStack = suspended e gw aw io is oo os rest :: e.callStack
  static : child.executionEnv.permitStateMutation = false
  resume : Step child after
  steps : Steps e after
  running : after.halt = .Running
  calls : after.callStack = e.callStack
  env : after.executionEnv = e.executionEnv
  pc : after.pc = e.pc.succ
  stack : after.stack = flag (outcome pr c) :: rest
  data : after.returnData = payload (outcome pr c)
  memory : after.memory = EvmSemantics.EVM.State.writeReturn e.memory (payload (outcome pr c)) oo.toNat os.toNat
  activeWords : after.activeWords = active e io is oo os
  accounts : after.accountMap = e.accountMap
  substate : after.substate = e.substate.addAccessedAccount (AccountAddress.ofUInt256 aw)
  refund : child.gasAvailable ≤ grant e gw aw io is oo os
  gas : e.gasAvailable = after.gasAvailable + cost e aw io is oo os +
    (grant e gw aw io is oo os - child.gasAvailable)
  spent : grant e gw aw io is oo os - child.gasAvailable ≤ budget pr

/-- Arbitrary gas request, buffer ranges and warmth. A sufficient grant itself
implies affordability of both the access and the two-range memory expansion. -/
theorem invoke (p : PoisedFor pr c gw aw io is oo os rest e)
    (enough : budget pr ≤ grant e gw aw io is oo os) :
    ∃ child after, Invocation pr c gw aw io is oo os rest e child after := by
  have afford : grant e gw aw io is oo os ≤ e.gasAvailable - cost e aw io is oo os := grant_le
  have positive : 0 < budget pr := by cases pr <;> decide
  have paid : cost e aw io is oo os ≤ e.gasAvailable := by omega
  have enter := p.enter paid
  obtain ⟨child, run⟩ := p.start.run enough
  have saved := run.calls.trans p.saved
  have world : child.substate = (suspended e gw aw io is oo os rest).snapSubstate := by
    rw [run.substate]
    change (e.substate.addAccessedAccount _).addAccessedAccountOpt (e.delegateOf _) = _
    rw [p.delegate]; rfl
  have resumed := resume run.halt run.output saved rfl run.accounts world
  have upper : child.gasAvailable ≤ grant e gw aw io is oo os := run.gas
  refine ⟨child, _, enter, run, saved, ?_, resumed, .trans enter (run.steps.snoc resumed),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, upper, ?_, run.spent⟩
  · rw [run.env]; rfl
  · change e.gasAvailable = (e.gasAvailable - cost e aw io is oo os - grant e gw aw io is oo os +
      child.gasAvailable) + cost e aw io is oo os + _
    omega

/-- No frame is pushed at the depth limit. The whole prospective grant is
retained, while target access and memory expansion are still paid. -/
theorem depth_failure (p : Site gw aw io is oo os rest e) (depth : 1024 ≤ e.executionEnv.depth)
    (paid : cost e aw io is oo os ≤ e.gasAvailable) :
    ∃ after : Frame, Step e after ∧ after.halt = .Running ∧ after.pc = e.pc.succ ∧
      after.stack = 0 :: rest ∧ after.returnData = .empty ∧ after.callStack = e.callStack ∧
      after.executionEnv = e.executionEnv ∧ after.memory = e.memory ∧
      after.activeWords = active e io is oo os ∧ after.accountMap = e.accountMap ∧
      after.substate = e.substate.addAccessedAccount (AccountAddress.ofUInt256 aw) ∧
      after.gasAvailable = e.gasAvailable - cost e aw io is oo os - grant e gw aw io is oo os +
        grant e gw aw io is oo os ∧ e.gasAvailable = after.gasAvailable + cost e aw io is oo os := by
  have afford : grant e gw aw io is oo os ≤ e.gasAvailable - cost e aw io is oo os := grant_le
  have fail := EvmSemantics.EVM.StepRunning.staticcallFail e gw aw io is oo os rest
    p.decode p.stack (by rw [p.committed]; exact paid)
    (by rw [← p.forward, p.committed]; exact afford) depth
    (by have := p.height; change e.stack.length + 1 ≤ 1024 + 6; omega)
  rw [p.committed, EvmSemantics.EVM.State.warmCallTarget, p.delegate] at fail
  exact ⟨_, .running p.running p.caller fail, p.running, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, (Nat.sub_add_cancel afford).symm, (Nat.sub_add_cancel paid).symm⟩

/-- An actual exceptional child exit rolls the world back and consumes the
entire grant. Unlike depth failure this is a return from a suspended call. -/
theorem exception_return {child : Frame} {s : EvmSemantics.EVM.Frame}
    {calls : List EvmSemantics.EVM.Frame} {err : EvmSemantics.ExecutionException}
    (halt : child.halt = .Exception err) (saved : child.callStack = s :: calls)
    (kind : s.createAddr = none) :
    ∃ after : Frame, Step child after ∧ after.halt = .Running ∧ after.pc = s.pc ∧
      after.stack = 0 :: s.stack ∧ after.returnData = .empty ∧ after.callStack = calls ∧
      after.executionEnv = s.executionEnv ∧ after.memory = s.memory ∧ after.activeWords = s.activeWords ∧
      after.accountMap = s.snapAccountMap ∧ after.substate = s.snapSubstate ∧
      after.gasAvailable = s.gasAvailable :=
  ⟨_, .returning (.callReturnException child s calls err halt saved kind),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Comparison.Pw.Nested
