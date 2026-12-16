module

public import Comparison.PwBoundary

/-!
# Nested Geas calls in powdr

The STATICCALL, all child instructions and the return to the suspended caller
are transitions of the same powdr `State`. The caller may itself be nested.
-/

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (AccountAddress UInt256 MachineState)
open EvmSemantics.EVM (Step Steps Precompile.isPrecompileWithConfig)

/-- Both ranges already fit in active memory. A zero-sized buffer may be at
any offset. The request covers all the gas left at STATICCALL. -/
structure Poised (c : Input) (gw aw io is oo os : UInt256) (rest : List UInt256) (e : Frame) : Prop where
  running : e.halt = .Running
  fork : e.fork = .Cancun
  caller : Precompile.isPrecompileWithConfig e.executionEnv.precompileConfig e.fork
    e.executionEnv.codeAddr = false
  pos : e.pc.toNat < e.executionEnv.code.size
  op : e.executionEnv.code[e.pc.toNat] = 0xfa
  stack : e.stack = gw :: aw :: io :: is :: oo :: os :: rest
  height : e.stack.length ≤ 1024
  depth : e.executionEnv.depth < 1024
  warm : e.substate.isWarmAccount (AccountAddress.ofUInt256 aw) = true
  target : Precompile.isPrecompileWithConfig e.executionEnv.precompileConfig e.fork
    (AccountAddress.ofUInt256 aw) = false
  code : (e.accountMap (AccountAddress.ofUInt256 aw)).code = rawFor .geas
  value : c.value = 0
  input : MachineState.readPadded e.memory io.toNat is.toNat = ⟨c.data.toArray⟩
  inputFits : is.toNat = 0 ∨ io.toNat + is.toNat ≤ 32 * e.activeWords.toNat
  outputFits : os.toNat = 0 ∨ oo.toNat + os.toNat ≤ 32 * e.activeWords.toNat
  gas : 77867 ≤ e.gasAvailable
  request : e.gasAvailable ≤ gw.toNat

/-- The EIP-150 grant after charging for the warm target. -/
def grant (e : Frame) : Nat := e.gasAvailable - 100 - (e.gasAvailable - 100) / 64

def entry (e : Frame) (c : Input) (aw oo os : UInt256) (rest : List UInt256) : Frame :=
  ({ e with gasAvailable := e.gasAvailable - 100 - grant e }).enterCallFor .StaticCall rest
    (AccountAddress.ofUInt256 aw) ⟨0⟩ ⟨c.data.toArray⟩ (rawFor .geas) (grant e) oo.toNat os.toNat

/-- Powdr records the target even if it was already warm, before snapshotting. -/
def suspended (e : Frame) (aw oo os : UInt256) (rest : List UInt256) : EvmSemantics.EVM.Frame :=
  { pc := e.pc.succ, stack := rest, gasAvailable := e.gasAvailable - 100 - grant e
    activeWords := e.activeWords, memory := e.memory, returnData := e.returnData
    executionEnv := e.executionEnv, retOffset := oo.toNat, retSize := os.toNat
    snapAccountMap := e.accountMap
    snapSubstate := e.substate.addAccessedAccount (AccountAddress.ofUInt256 aw) }

/-- One linked execution. A normal false answer is still a successful call;
only a revert pushes zero. Both exits refund the actual child's unused gas. -/
structure Invocation (c : Input) (gw aw io is oo os : UInt256) (rest : List UInt256)
    (e : Frame) (out : SmallStep.Halt) (child after : Frame) : Prop where
  poised : Poised c gw aw io is oo os rest e
  step : Step e (entry e c aw oo os rest)
  run : Steps (entry e c aw oo os rest) child
  saved : child.callStack = suspended e aw oo os rest :: e.callStack
  static : child.executionEnv.permitStateMutation = false
  halt : child.halt = haltKind out
  output : child.hReturn = payload out
  resume : Step child after
  steps : Steps e after
  running : after.halt = .Running
  calls : after.callStack = e.callStack
  env : after.executionEnv = e.executionEnv
  pc : after.pc = e.pc.succ
  stack : after.stack = flag out :: rest
  data : after.returnData = payload out
  memory : after.memory = EvmSemantics.EVM.State.writeReturn e.memory (payload out) oo.toNat os.toNat
  active : after.activeWords = e.activeWords
  accounts : after.accountMap = e.accountMap
  substate : after.substate = e.substate.addAccessedAccount (AccountAddress.ofUInt256 aw)
  refund : child.gasAvailable ≤ grant e
  gas : e.gasAvailable = after.gasAvailable + 100 + (grant e - child.gasAvailable)
  spent : grant e - child.gasAvailable ≤ 76552

variable {c : Input} {gw aw io is oo os : UInt256} {rest : List UInt256} {e : Frame}

private theorem unchanged {curr off n : Nat} (h : n = 0 ∨ off + n ≤ 32 * curr) :
    MachineState.activeWordsAfter curr off n = curr := by
  unfold MachineState.activeWordsAfter
  split
  · rfl
  · exact Nat.max_eq_left (by omega)

private theorem Poised.general (p : Poised c gw aw io is oo os rest e) :
    Nested.PoisedFor .geas c gw aw io is oo os rest e :=
  ⟨⟨p.running, p.fork, p.caller, p.pos, p.op, p.stack, p.height⟩,
    p.depth, p.target, p.code, p.value, p.input⟩

private theorem Poised.cost (p : Poised c gw aw io is oo os rest e) :
    Nested.cost e aw io is oo os = 100 := by
  rw [Nested.cost, p.warm, MachineState.memExpansionDelta2, unchanged p.inputFits,
    unchanged p.outputFits, Nat.sub_self]
  rfl

private theorem Poised.active (p : Poised c gw aw io is oo os rest e) :
    Nested.active e io is oo os = e.activeWords := by
  rw [Nested.active, EvmSemantics.EVM.State.activeWordsAfterUInt256_2,
    unchanged p.inputFits, unchanged p.outputFits]
  apply congrArg UInt256.mk
  exact Fin.ext (Nat.mod_eq_of_lt e.activeWords.val.isLt)

private theorem Poised.forward (p : Poised c gw aw io is oo os rest e) :
    Nested.grant e gw aw io is oo os = grant e := by
  rw [Nested.grant, p.cost]
  have afford : grant e ≤ e.gasAvailable - 100 := Nat.sub_le _ _
  exact Nat.min_eq_right (afford.trans ((Nat.sub_le _ _).trans p.request))

/-- The warm, preallocated gas-probe case of the general nested execution. -/
theorem geas_staticcall {out : SmallStep.Halt} (p : Poised c gw aw io is oo os rest e)
    (run : Geas.Done hashes c 0 [] zero out 76378) :
    ∃ child after, Invocation c gw aw io is oo os rest e out child after := by
  have result : out = outcome .geas c :=
    (Geas.runtime hashes c 76552 le_rfl out).mp (run.sound Geas.layout le_rfl)
  subst out
  have enough : 76552 ≤ Nested.grant e gw aw io is oo os := by
    rw [p.forward, grant]
    have := p.gas
    omega
  obtain ⟨child, after, inv⟩ := Nested.invoke p.general enough
  have init : Nested.entry .geas c e gw aw io is oo os rest = entry e c aw oo os rest := by
    rw [Nested.entry, p.forward, p.cost, p.active]; rfl
  have save : Nested.suspended e gw aw io is oo os rest = suspended e aw oo os rest := by
    rw [Nested.suspended, p.forward, p.cost, p.active]; rfl
  refine ⟨child, after, p, init ▸ inv.step, ?_, ?_, inv.static, inv.run.halt, inv.run.output,
    inv.resume, inv.steps, inv.running, inv.calls, inv.env, inv.pc, inv.stack, inv.data, inv.memory,
    inv.activeWords.trans p.active, inv.accounts, inv.substate, ?_, ?_, ?_⟩
  · rw [← init]; exact inv.run.steps
  · rw [← save]; exact inv.saved
  · rw [← p.forward]; exact inv.refund
  · rw [inv.gas, p.cost, p.forward]
  · rw [← p.forward]; exact inv.spent

end Comparison.Pw
