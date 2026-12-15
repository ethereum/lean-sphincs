import Comparison.FrameAgreement
import Comparison.CallerMeter
import Comparison.Local

open leanSphincs leanSphincs.Evm Spec Comparison

example (c : Input) (g : Nat) : (Eth.staticInitial c g).message.isStatic = true := rfl
example (c : Input) (g : Nat) : (Pw.staticInitial c g).executionEnv.permitStateMutation = false := rfl
example (c : Input) : (Ve.env true c).perm = false := rfl

example (s : Bool) (c : Input) (g : Nat) (hg : 90938 ≤ g) :
    (Eth.RevertsIn s c g ↔ evmResult c = none) ∧
    ∀ out, Eth.ReturnsDataIn s c g out ↔ (evmResult c).map answer = some out :=
  Eth.all_inputs s c g hg

example (s : Bool) (c : Input) (g : Nat) (hg : 90938 ≤ g) :
    (EvmSemantics.EVM.Eval (Pw.initialIn s c g) (.reverted ⟨#[]⟩) ↔ decode c = none) ∧
    ∀ out : Bytes, EvmSemantics.EVM.Eval (Pw.initialIn s c g) (.returned ⟨out.toArray⟩) ↔
      (resultFor Pw.hashes c).map answer = some out := by
  obtain ⟨bad, ok⟩ := Pw.all_inputs s c g hg
  exact ⟨bad.trans (by simp [resultFor]), ok⟩

example (s : Bool) (c : Input) (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) :
    (Ve.RevertsIn s c g ↔ decode c = none) ∧
    ∀ out : Bytes, (∃ fuel f, EvmYul.EVM.Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g)
      Inhabited.default (Ve.env s c) = .ok (.success f ⟨out.toArray⟩)) ↔
        (resultFor Ve.hashes c).map answer = some out := by
  obtain ⟨bad, ok⟩ := Ve.all_inputs s c g hg fits
  exact ⟨bad.trans (by simp [resultFor]), ok⟩

example (H : Hashes Id) (c : Input) : resultFor H c = (decode c).map fun sig =>
    Evm.verify H sig (load c.data 4) (load c.data 36) (load c.data 68) (load c.data 100) := rfl

example (H : Hashes Id) (c : Input) (bad : ∀ sig, decode c = some sig → sig.length ≠ 6732) :
    resultFor H c = evmResult c := resultFor_early H c bad

open EthLib.Execution.Evm (GasMeter MessageRunner runFrame step_decreases messageCallGas)
open Eth.Harness in
example (c : Input) (left : Nat) (e : Eth.Frame) (enough : 92481 ≤ left)
    (init : Eth.Start c (messageCallGas .dencun 0 left left 0 100).subCall e)
    (g : Nat) (child : MessageRunner .dencun Nat g) (b : GasMeter.gasHeld e.gas ≤ g) :
    let call := messageCallGas .dencun 0 left left 0 100
    ∃ f : Eth.Frame, runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun)
      g child e b = .ok f ∧ f.running = false ∧ Eth.Verdict (evmResult c) f ∧
      left + 23 - (left - call.cost + f.gas - 13) ≤ 91074 := by
  obtain ⟨f, hf, stopped, result, gas⟩ := warm_call enough init child b
  exact ⟨f, hf, stopped, result, (gas 23 13 window.2.1 window.2.2.1).2⟩

open Eth.Nested Eth.Harness in
example (c : Input) (gw aw io is : Wd) (rest : List Wd) (e : Eth.Frame)
    (p : Poised c gw aw io is 0 32 rest e) (output : 32 ≤ e.memory.size)
    (requested : gw.toNat = e.gas) (gas : 92481 ≤ e.gas)
    (bound : Nat) (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ after : Eth.Frame, after.pc = e.pc + 1 ∧
      after.stack.val.headD 0 &&& word (EthLib.Execution.Evm.memoryReadBytes after.memory 0 32).data.toList =
        (if evmResult c = some true then 1 else 0) ∧
      e.gas + 23 - (after.gas - 13) ≤ 91074 ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun) bound (nested bound) after b' := by
  obtain ⟨after, pc, ret, cost, loop⟩ := warm_runtime p output requested gas b
  exact ⟨after, pc, caller_bit ret, cost.2, loop⟩

/-- info: 'Comparison.Eth.Harness.warm_runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Harness.warm_runtime

/-- info: 'Comparison.frame_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.frame_agreement

/-- info: 'Comparison.Eth.Harness.warm_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Harness.warm_call

/-- info: 'Comparison.Depth.depth_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Depth.depth_exec
