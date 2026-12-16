module

public import Comparison.RejectEth
public import Comparison.EthRun

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (GasMeter MessageRunner runFrame step_decreases)

/-- From any frame at the start of the verifier's code, whatever its caller, depth, state and
static flag, a local rejection is an empty REVERT of EthLib's interpreter. -/
theorem rejects_from {c : Input} {g credit : Nat} {e : Frame} (run : Rejects hashes c 0 [] zero credit)
    (paid : credit + memCost 950 ≤ g) (s : Start c g e)
    {bound : Nat} (child : MessageRunner fork Nat bound) (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ f : Frame, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound child e b = .ok f ∧
      f.running = false ∧ f.error = some .revert ∧ f.output.data.toList = [] :=
  let ⟨f, hf, halted, err, out, _⟩ := refund_reject (reserve := 0) run (s.rep paid) child b
  ⟨f, hf, halted, err, out⟩

/-- The call reverts with empty output, whatever runs the messages of the frame. -/
def RevertsFor (bs : Bytes) (static : Bool) (c : Input) (g : Nat) : Prop :=
  ∀ child : MessageRunner fork Nat g, ∃ f : Frame,
    runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child
      (start bs static c g) (le_refl g) = .ok f ∧
    f.running = false ∧ f.error = some .revert ∧ f.output.data.toList = []

abbrev RevertsIn := RevertsFor runtime

theorem rejects (static : Bool) {c : Input} {g credit : Nat} (run : Rejects hashes c 0 [] zero credit)
    (paid : credit + memCost 950 ≤ g) : RevertsIn static c g :=
  fun child => rejects_from run paid (start_initial static c g) child (le_refl g)

/-- A reverted call has no normal return, with any output. -/
theorem RevertsFor.not_returns {bs : Bytes} {static : Bool} {c : Input} {g : Nat}
    (h : RevertsFor bs static c g) (out : Bytes) : ¬ ReturnsFor bs static c g out := by
  intro r
  let child : MessageRunner fork Nat g := fun _ _ _ => .error .outOfGas
  obtain ⟨f, hf, -, err, -⟩ := r child
  obtain ⟨f', hf', -, err', -⟩ := h child
  rw [hf] at hf'
  cases hf'
  rw [err] at err'
  contradiction

theorem RevertsIn.not_returns {static : Bool} {c : Input} {g : Nat} (h : RevertsIn static c g)
    (out : Bytes) : ¬ ReturnsDataIn static c g out :=
  RevertsFor.not_returns h out

theorem rejects_not_returns (static : Bool) {c : Input} {g credit : Nat}
    (run : Rejects hashes c 0 [] zero credit) (paid : credit + memCost 950 ≤ g) (out : Bytes) :
    ¬ ReturnsDataIn static c g out :=
  (rejects static run paid).not_returns out

end Comparison.Eth

/-- info: 'Comparison.Eth.rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.rejects
