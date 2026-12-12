module

public meta import Lean

public section

open Lean Elab Tactic Meta

/-- Ask the kernel directly to check definitional equality with the stated right-hand side.
This avoids executing the symbolic stack twice (in the elaborator and again in the kernel). -/
elab "block_rfl" : tactic => do
  let goal ← getMainGoal
  let some (_, _, rhs) := (← goal.getType).eq? | throwError "expected an equality"
  goal.assign (← mkEqRefl rhs)
  replaceMainGoal []
