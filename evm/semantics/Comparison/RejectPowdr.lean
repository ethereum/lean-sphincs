module

public import VerifierPowdr

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (UInt256 MachineState)
open EvmSemantics.EVM (Step Eval ExecutionResult)

/-- The frame steps to an empty revert, preserving suspended callers. -/
def Reverted (e : Frame) : Prop :=
  ∃ f, Move e f ∧ f.halt = .Reverted ∧ f.hReturn = ⟨#[]⟩

theorem revert_paid {prog : Bridge.Program} {c : Input} {cap pc g : Nat} {xs : List Wd}
    {m : Mem} {e : Frame} (atpc : At prog.code pc [253])
    (hrep : RepFor prog c cap pc (0 :: 0 :: xs) m g e) :
    ∃ f, Move e f ∧ f.halt = .Reverted ∧ f.hReturn = ⟨#[]⟩ ∧ g ≤ f.gasAvailable := by
  have hc : e.activeWords.toNat < 2^256 := e.activeWords.val.isLt
  have hop := hrep.decode (op := .REVERT) atpc rfl rfl rfl
  have hst : e.stack = liftW 0 :: liftW 0 :: xs.map liftW := by rw [hrep.stack]; rfl
  obtain ⟨g1, -, -⟩ := expand (base := 0) hc (x := 0) (n := 0) (by decide) (by decide) hrep.bound
    hrep.paid (.inl rfl) (Nat.zero_le _)
  have tot : EvmSemantics.EVM.Gas.revertTotal e (liftW 0) (liftW 0) =
      0 + MachineState.memExpansionDelta e.activeWords.toNat 0 0 := rfl
  have depth := hrep.depth
  refine ⟨_, .running hrep.running hrep.notPre (.revert e (liftW 0) (liftW 0) (xs.map liftW)
    hop hst (by rw [tot]; exact g1) ?_), rfl, byteArray_eq ?_, ?_⟩
  · rw [hst]
    simp only [List.length_cons, List.length_map] at depth ⊢
    show _ + 0 ≤ 1024 + 2
    omega
  · rw [readPadded_eq]
    simp [slice]
  · change g ≤ e.gasAvailable - EvmSemantics.EVM.Gas.revertTotal e (liftW 0) (liftW 0)
    rw [tot, MachineState.memExpansionDelta, MachineState.activeWordsAfter, ite_eq_left rfl,
      Nat.sub_self, Nat.zero_add, Nat.sub_zero]
    exact hrep.credit

theorem revertFor (prog : Bridge.Program) : RevertAt prog (modelFor prog) Reverted := by
  intro c cap pc g xs m e atpc hrep
  obtain ⟨f, mv, halt, data, _⟩ := revert_paid (prog := prog) atpc hrep
  exact ⟨f, mv, halt, data⟩

theorem revert : Revert model Reverted := revertFor .solidity

/-- A simulated rejection is an empty revert in powdr's `Eval`. -/
theorem halts {prog : Bridge.Program} {e : Frame} (h : Halts (modelFor prog) Reverted e)
    (calls : e.callStack = []) : Eval e (.reverted ⟨#[]⟩) := by
  induction h with
  | last stop =>
    obtain ⟨f, mv, halt, output⟩ := stop
    refine .stepThen mv.step ?_
    rw [← output, ← EvmSemantics.EVM.State.toResult_reverted f halt]
    exact .halted (by simp [halt]) (mv.calls.trans calls)
  | next mv _ ih => exact .stepThen mv.step (ih (mv.calls.trans calls))

/-- The call reverts with empty output. -/
def RevertsIn (static : Bool) (c : Input) (g : Nat) : Prop :=
  Eval (initialIn static c g) (.reverted ⟨#[]⟩)

theorem rejects (static : Bool) {c : Input} {g credit : Nat} (run : Rejects hashes c 0 [] zero credit)
    (paid : credit + memCost 950 ≤ g) : RevertsIn static c g :=
  halts (reject sound revert run (init_rep static paid)) rfl

/-- The empty revert is the only result of the call in `Eval`. -/
theorem rejects_result (static : Bool) {c : Input} {g credit : Nat}
    (run : Rejects hashes c 0 [] zero credit) (paid : credit + memCost 950 ≤ g) (r : ExecutionResult) :
    Eval (initialIn static c g) r ↔ r = .reverted ⟨#[]⟩ :=
  ⟨fun h => deterministic h (rejects static run paid), fun h => h ▸ rejects static run paid⟩

theorem RevertsIn.not_returns {static : Bool} {c : Input} {g : Nat} (h : RevertsIn static c g)
    (out : Bytes) : ¬ ReturnsDataIn static c g out := fun r =>
  nomatch deterministic r h

theorem rejects_not_returns (static : Bool) {c : Input} {g credit : Nat}
    (run : Rejects hashes c 0 [] zero credit) (paid : credit + memCost 950 ≤ g) (out : Bytes) :
    ¬ ReturnsDataIn static c g out :=
  (rejects static run paid).not_returns out

end Comparison.Pw

/-- info: 'Comparison.Pw.rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Pw.rejects
