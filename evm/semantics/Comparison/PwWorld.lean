module

public import Comparison.GeasPw
public import Comparison.ResultFor
public import Statements.Geas

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (HaltKind)
open EvmSemantics.EVM (Steps Eval ExecutionResult Precompile.isPrecompileWithConfig)

/-- Only the code address must not dispatch to a precompile. Neither the world,
address, depth, suspended calls nor the permission to mutate state is fixed. -/
structure StartFor (pr : Bridge.Program) (c : Input) (g : Nat) (e : Frame) : Prop where
  running : e.halt = .Running
  notPre : Precompile.isPrecompileWithConfig e.executionEnv.precompileConfig e.fork
    e.executionEnv.codeAddr = false
  fork : e.fork = .Cancun
  code : e.executionEnv.code = rawFor pr
  data : e.executionEnv.calldata = ⟨c.data.toArray⟩
  value : e.executionEnv.weiValue = liftW c.value
  pc : e.pc = 0
  stack : e.stack = []
  memory : e.memory = .empty
  active : e.activeWords = 0
  gas : g ≤ e.gasAvailable

def budget : Bridge.Program → Nat
  | .geas => 76552
  | .solidity => 91194

/-- Each dispatcher evaluated with powdr's own Keccak, including on malformed calldata. -/
def outcome : Bridge.Program → Input → SmallStep.Halt
  | .geas => Geas.resultFor hashes
  | .solidity => fun c => (resultFor hashes c).elim (.revert []) (fun b => .ret (answer b))

def payload : SmallStep.Halt → ByteArray
  | .ret b | .revert b => ⟨b.toArray⟩

def flag : SmallStep.Halt → EvmSemantics.UInt256
  | .ret _ => 1
  | .revert _ => 0

def haltKind : SmallStep.Halt → HaltKind
  | .ret _ => .Returned
  | .revert _ => .Reverted

def executionResult : SmallStep.Halt → ExecutionResult
  | .ret b => .returned ⟨b.toArray⟩
  | .revert b => .reverted ⟨b.toArray⟩

structure Path (x y : Frame) : Prop where
  steps : Steps x y
  calls : y.callStack = x.callStack
  env : y.executionEnv = x.executionEnv
  accounts : y.accountMap = x.accountMap
  substate : y.substate = x.substate
  gas : y.gasAvailable ≤ x.gasAvailable

/-- The gas and world facts concern the same frame that actually halted. -/
structure Exit (pr : Bridge.Program) (c : Input) (x y : Frame) : Prop extends Path x y where
  halt : y.halt = haltKind (outcome pr c)
  output : y.hReturn = payload (outcome pr c)
  spent : x.gasAvailable - y.gasAvailable ≤ budget pr

variable {pr : Bridge.Program} {c : Input} {g : Nat} {e : Frame}

theorem StartFor.rep {cap credit : Nat} (s : StartFor pr c g e)
    (paid : credit + memCost cap ≤ e.gasAvailable) : RepFor pr c cap 0 [] zero credit e := by
  refine ⟨s.running, s.notPre, s.fork, s.code, s.data, s.value, ?_, s.stack, ?_, ?_,
    paid.trans (Nat.le_add_right _ _), Nat.zero_le _⟩
  · rw [s.pc]; rfl
  · intro i n
    rw [s.memory]
    change List.replicate n (0 : UInt8) = slice [] i n
    simp [slice]
  · rw [s.active]; exact Nat.zero_le _

private theorem Path.next {x y z : Frame} (mv : Move x y) (h : Path y z) : Path x z :=
  ⟨.trans mv.step h.steps, h.calls.trans mv.calls, h.env.trans mv.env, h.accounts.trans mv.accounts,
    h.substate.trans mv.substate, h.gas.trans mv.gas⟩

private def Reserved (reserve : Nat) (out : SmallStep.Halt) (x : Frame) : Prop :=
  ∃ y, Path x y ∧ y.halt = haltKind out ∧ y.hReturn = payload out ∧ reserve ≤ y.gasAvailable

namespace Reserved
variable {x y : Frame} {out : SmallStep.Halt} {reserve cap pc : Nat} {xs : List Wd} {m : Mem}

private theorem next (mv : Move x y) (h : Reserved reserve out y) : Reserved reserve out x := by
  obtain ⟨z, path, result⟩ := h
  exact ⟨z, Path.next mv path, result⟩

private theorem last (mv : Move x y) (halt : y.halt = haltKind out) (data : y.hReturn = payload out)
    (paid : reserve ≤ y.gasAvailable) : Reserved reserve out x :=
  ⟨y, Path.next mv ⟨.refl _, rfl, rfl, rfl, rfl, le_rfl⟩, halt, data, paid⟩

private theorem ret {a n : Wd} (loc : At pr.code pc [243])
    (fit : n = 0 ∨ a.toNat + n.toNat ≤ cap)
    (r : RepFor pr c cap pc (a :: n :: xs) m reserve x) :
    Reserved reserve (.ret (m a.toNat n.toNat)) x := by
  obtain ⟨_, mv, halt, data, paid⟩ := ret_paid loc fit r
  exact last mv halt data paid

private theorem rev (loc : At pr.code pc [253])
    (r : RepFor pr c cap pc (0 :: 0 :: xs) m reserve x) : Reserved reserve (.revert []) x := by
  obtain ⟨_, mv, halt, data, paid⟩ := revert_paid loc r
  exact last mv halt data paid

private theorem geas (run : Geas.Done hashes c 0 [] zero out 76378)
    (rep : RepFor .geas c Geas.limit 0 [] zero (76378 + reserve) e) : Reserved reserve out e :=
  GeasSim.doneWith geas_rules reserve (Reserved reserve) next
    (fun loc fit r => ret (pr := .geas) loc (.inr fit) r)
    (fun loc r => rev (pr := .geas) loc r) run Geas.full_zero rep

private theorem solidity {b : Bytes} (run : Runs program hashes c cap b pc xs m g)
    (rep : RepFor .solidity c cap pc xs m (g + reserve) e) : Reserved reserve (.ret b) e := by
  induction run generalizing e with
  | jump body exit dest paid _ ih =>
    refine block_run sound next body (by omega) rep ?_
    intro f pos loc _ hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := sound.jump loc dest (by omega) hf
    exact next mv (ih (sound.weaken (by omega) rep'))
  | branch body exit dest paid _ ih =>
    refine block_run sound next body (by omega) rep ?_
    intro f pos loc len hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := sound.branch loc dest (by omega) hf
    rw [len] at rep'
    exact next mv (ih (sound.weaken (by omega) rep'))
  | ret body exit fits paid res =>
    refine block_run sound next body (by omega) rep ?_
    intro f pos loc _ hf
    rw [exit] at loc
    rw [← res]
    exact ret (pr := .solidity) loc fits (sound.weaken (by omega) hf)

private theorem reject (run : Rejects hashes c pc xs m g)
    (rep : RepFor .solidity c 950 pc xs m (g + reserve) e) : Reserved reserve (.revert []) e := by
  induction run generalizing e with
  | branch body exit dest paid _ ih =>
    refine block_run sound next body (by omega) rep ?_
    intro f pos loc len hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := sound.branch loc dest (by omega) hf
    rw [len] at rep'
    exact next mv (ih (sound.weaken (by omega) rep'))
  | revert body exit paid =>
    refine block_run sound next body (by omega) rep ?_
    intro f pos loc _ hf
    rw [exit] at loc
    exact rev (pr := .solidity) loc (sound.weaken (by omega) hf)

end Reserved

private theorem StartFor.reserve (s : StartFor pr c g e) (enough : budget pr ≤ g) :
    Reserved (e.gasAvailable - budget pr) (outcome pr c) e := by
  have paid := enough.trans s.gas
  cases pr with
  | geas =>
    have cost : memCost Geas.limit = 174 := by decide
    change 76552 ≤ e.gasAvailable at paid
    exact Reserved.geas (Geas.run hashes c) (s.rep (by rw [budget, cost]; omega))
  | solidity =>
    change 91194 ≤ e.gasAvailable at paid
    simp only [outcome, resultFor]
    cases dec : decode c with
    | none =>
      have cost : memCost 950 = 91 := by decide
      exact Reserved.reject (dispatch_invalid hashes c dec) (s.rep (by rw [budget, cost]; omega))
    | some sig =>
      obtain ⟨cap, credit, cost, run⟩ := run_decoded hashes c sig dec 91194 le_rfl
      exact Reserved.solidity run (s.rep (by rw [budget]; omega))

/-- Run the deployed image, with no assumptions about the suspended frames. -/
theorem StartFor.run (s : StartFor pr c g e) (enough : budget pr ≤ g) : ∃ f, Exit pr c e f := by
  obtain ⟨f, path, halt, data, left⟩ := s.reserve enough
  exact ⟨f, path, halt, data, by omega⟩

/-- With no suspended caller this is a complete, deterministic big-step execution. -/
theorem StartFor.eval (s : StartFor pr c g e) (enough : budget pr ≤ g) (calls : e.callStack = [])
    (r : ExecutionResult) : Eval e r ↔ r = executionResult (outcome pr c) := by
  obtain ⟨f, path, halt, data, _⟩ := s.run enough
  have exec : Eval e (executionResult (outcome pr c)) := by
    refine Eval.iff_steps_halted.mpr ⟨f, path.steps, ?_, path.calls.trans calls, ?_⟩
    · rw [halt]; cases outcome pr c <;> simp [haltKind]
    · rw [EvmSemantics.EVM.State.toResult, halt, data]; cases outcome pr c <;> rfl
  exact ⟨fun h => deterministic h exec, fun h => h.symm ▸ exec⟩

end Comparison.Pw
