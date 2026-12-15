module

public import VerifierPowdr

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (UInt256 MachineState)
open EvmSemantics.EVM (Step Eval ExecutionResult)

/-- The frame steps to an empty revert at the outer call. -/
def Reverted (e : Frame) : Prop :=
  ∃ f, Step e f ∧ f.halt = .Reverted ∧ f.callStack = [] ∧ f.hReturn = ⟨#[]⟩

theorem revert : Revert model Reverted := by
  intro c cap pc g xs m e atpc hrep
  change Rep c cap pc (0 :: 0 :: xs) m g e at hrep
  have hc : e.activeWords.toNat < 2^256 := e.activeWords.val.isLt
  have hop := hrep.decode (op := .REVERT) atpc rfl rfl rfl
  have hst : e.stack = liftW 0 :: liftW 0 :: xs.map liftW := by rw [hrep.stack]; rfl
  obtain ⟨g1, -, -⟩ := expand (base := 0) hc (x := 0) (n := 0) (by decide) (by decide) hrep.bound
    hrep.paid (.inl rfl) (Nat.zero_le _)
  have tot : EvmSemantics.EVM.Gas.revertTotal e (liftW 0) (liftW 0) =
      0 + MachineState.memExpansionDelta e.activeWords.toNat 0 0 := rfl
  have depth := hrep.depth
  refine ⟨_, .running hrep.running hrep.notPre (.revert e (liftW 0) (liftW 0) (xs.map liftW)
    hop hst (by rw [tot]; exact g1) ?_), rfl, hrep.calls, byteArray_eq ?_⟩
  · rw [hst]
    simp only [List.length_cons, List.length_map] at depth ⊢
    show _ + 0 ≤ 1024 + 2
    omega
  · rw [readPadded_eq]
    simp [slice]

/-- A simulated rejection is an empty revert in powdr's `Eval`. -/
theorem halts {e : Frame} (h : Halts model Reverted e) : Eval e (.reverted ⟨#[]⟩) := by
  induction h with
  | last stop =>
    obtain ⟨f, st, halt, calls, output⟩ := stop
    refine .stepThen st ?_
    rw [← output, ← EvmSemantics.EVM.State.toResult_reverted f halt]
    exact .halted (by simp [halt]) calls
  | next mv _ ih => exact .stepThen mv ih

/-- The call reverts with empty output. -/
def RevertsIn (static : Bool) (c : Input) (g : Nat) : Prop :=
  Eval (initialIn static c g) (.reverted ⟨#[]⟩)

theorem rejects (static : Bool) {c : Input} {g credit : Nat} (run : Rejects hashes c 0 [] zero credit)
    (paid : credit + memCost 950 ≤ g) : RevertsIn static c g :=
  halts (reject sound revert run (init_rep static paid))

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
