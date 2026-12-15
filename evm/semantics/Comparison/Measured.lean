module

public import Comparison.Harness
public import Comparison.RejectEthRun
public import Comparison.Verifier

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec
open EthLib.Execution.Evm (GasMeter MessageRunner runFrame step_decreases messageCallGas callBaseCost)

def Verdict (result : Option Bool) (f : Frame) : Prop :=
  match result with
  | none => f.error = some .revert ∧ f.output.data.toList = []
  | some b => f.error = none ∧ f.output.data.toList = answer b

/-- All callees, not just accepting signatures, return the unused gas. -/
theorem bounded_run {c : Input} {grant : Nat} {e : Frame} (enough : 90938 ≤ grant)
    (init : Start c grant e) {g : Nat} (child : MessageRunner fork Nat g)
    (b : GasMeter.gasHeld e.gas ≤ g) :
    ∃ f : Frame, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child e b = .ok f ∧
      f.running = false ∧ Verdict (evmResult c) f ∧ grant - 90938 ≤ f.gas := by
  cases h : evmResult c with
  | none =>
    have run := (evm_calldata c 90938 le_rfl).2.1.mpr h
    rw [← hashes_eq] at run
    have cost : memCost 950 = 91 := by decide
    obtain ⟨f, hf, stopped, err, output, left⟩ := refund_reject (reserve := grant - 90938)
      run (init.rep (by omega)) child b
    exact ⟨f, hf, stopped, ⟨err, output⟩, left⟩
  | some v =>
    have run := (evm_calldata c 90938 le_rfl).2.2 (answer v) |>.mpr (by rw [h]; rfl)
    rw [← hashes_eq] at run
    obtain ⟨_, _, cost, exec⟩ := run
    obtain ⟨f, hf, stopped, err, output, left⟩ := refund (reserve := grant - 90938)
      exec (init.rep (by omega)) child b
    exact ⟨f, hf, stopped, ⟨err, output⟩, left⟩

namespace Harness

/-- The interval measured by `LeanSphincsTest.run` at Cancun. `left` is gas
at STATICCALL, so the first GAS read `left + 23`. The target is warm and
both buffers and the input length word are already in allocated memory. -/
theorem warm_call {c : Input} {left : Nat} {e : Frame} (enough : 92481 ≤ left)
    (init : Start c (messageCallGas fork 0 left left 0 (callBaseCost fork false)).subCall e)
    {g : Nat} (child : MessageRunner fork Nat g) (b : GasMeter.gasHeld e.gas ≤ g) :
    let call := messageCallGas fork 0 left left 0 (callBaseCost fork false)
    ∃ f : Frame, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child e b = .ok f ∧
      f.running = false ∧ Verdict (evmResult c) f ∧
      ∀ pre post, price beforeCall = some pre → price afterCall = some post →
        post ≤ left - call.cost + f.gas ∧ left + pre - (left - call.cost + f.gas - post) ≤ 91074 := by
  obtain ⟨grant, cost, afford⟩ := forwarding left enough
  obtain ⟨f, hf, stopped, result, unused⟩ := bounded_run grant init child b
  refine ⟨f, hf, stopped, result, ?_⟩
  rw [cost] at afford ⊢
  exact measured enough afford unused rfl

end Harness
end Comparison.Eth
