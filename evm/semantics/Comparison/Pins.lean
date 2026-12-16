import Comparison.FrameAgreement
import Comparison.GeasAgreement
import Comparison.GeasMeters
import Comparison.Used
import Comparison.Local

open leanSphincs leanSphincs.Evm Spec Comparison

example (s : Bool) (c : Input) (g : Nat) :
    let code := Spec.be 15126 Geas.object
    let e := Eth.start code s c g
    e.code = ⟨code.toArray⟩ ∧ e.message.isStatic = s ∧
      e.message.value = c.value ∧ e.message.data = ⟨c.data.toArray⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

example (s : Bool) (c : Input) (g : Nat) :
    let code := Spec.be 15126 Geas.object
    Pw.initialFor .geas s c g = { powdrInit code g with executionEnv := { powdrEnv code with
      calldata := ⟨c.data.toArray⟩, weiValue := Pw.liftW c.value, permitStateMutation := !s } } := rfl

example (s : Bool) (c : Input) :
    Ve.envFor .geas s c = { (Inhabited.default : EvmYul.ExecutionEnv .EVM) with
      code := ⟨(Spec.be 15126 Geas.object).toArray⟩, calldata := ⟨c.data.toArray⟩,
      weiValue := Ve.liftW c.value, perm := !s } := rfl

example (s : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g) (fits : g < 2^256) :
    GeasAgreement (Eth.ReturnsFor (Spec.be 15126 Geas.object) s c g)
      (Eth.RevertsFor (Spec.be 15126 Geas.object) s c g) concrete c g ∧
    GeasAgreement (fun b => EvmSemantics.EVM.Eval (Pw.initialFor .geas s c g) (.returned ⟨b.toArray⟩))
      (EvmSemantics.EVM.Eval (Pw.initialFor .geas s c g) (.reverted ⟨#[]⟩)) Pw.hashes c g ∧
    GeasAgreement (fun b => ∃ fuel f, EvmYul.EVM.Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g)
      Inhabited.default (Ve.envFor .geas s c) = .ok (.success f ⟨b.toArray⟩))
      (Ve.RevertsFor .geas s c g) Ve.hashes c g :=
  geas_upstream s c g hg fits

-- Empty reverts never zero-fill the caller's output word. Exercise the two
-- real transitions with overlapping buffers, not an assumed callee result.
example (bs : Bytes) (size : bs.length < 2^32) (bad : Geas.dispatch ⟨bs, 0⟩ = none) :
    let p := Pw.callerAtCap bs
    let v := Ve.callerAtCap bs
    (∃ post, EvmSemantics.EVM.Steps p post ∧ post.pc = p.pc.succ ∧
      (post.stack.headD (Pw.liftW 0)).toNat = 0 ∧ post.returnData.data.toList = [] ∧ post.memory = p.memory) ∧
    ∃ bound, ∀ fuel, bound ≤ fuel → ∃ post,
      EvmYul.EVM.Proof.XStepAt (Ve.callerJumps v) fuel 76652 v post ∧ post.pc = v.pc + 1 ∧
      (post.stack.headD (Ve.liftW 0)).toNat = 0 ∧ post.returnData.data.toList = [] ∧ post.memory = v.memory := by
  have h := geas_nested_early ⟨bs, 0⟩ (by rw [bad]; decide)
  rw [bad] at h
  obtain ⟨⟨post, steps, pc, _, _, _, _, read⟩, bound, ve⟩ := h.atCap size
  refine ⟨⟨post, steps, pc, read.2⟩, bound, fun fuel hf => ?_⟩
  obtain ⟨f, step, _, next, _, _, _, result⟩ := ve fuel hf
  exact ⟨f, step, next, result.2⟩

/-- info: 'Comparison.Pw.geas_staticcall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Pw.geas_staticcall

example (c : Input) (g : Nat) : (Eth.staticInitial c g).message.isStatic = true := rfl
example (c : Input) (g : Nat) : (Pw.staticInitial c g).executionEnv.permitStateMutation = false := rfl
example (c : Input) : (Ve.env true c).perm = false := rfl

example (s : Bool) (c : Input) (g : Nat) (hg : 91194 ≤ g) :
    (Eth.RevertsIn s c g ↔ evmResult c = none) ∧
    ∀ out, Eth.ReturnsDataIn s c g out ↔ (evmResult c).map answer = some out :=
  Eth.all_inputs s c g hg

example (s : Bool) (c : Input) (g : Nat) (hg : 91194 ≤ g) :
    (EvmSemantics.EVM.Eval (Pw.initialIn s c g) (.reverted ⟨#[]⟩) ↔ decode c = none) ∧
    ∀ out : Bytes, EvmSemantics.EVM.Eval (Pw.initialIn s c g) (.returned ⟨out.toArray⟩) ↔
      (resultFor Pw.hashes c).map answer = some out := by
  obtain ⟨bad, ok⟩ := Pw.all_inputs s c g hg
  exact ⟨bad.trans (by simp [resultFor]), ok⟩

example (s : Bool) (c : Input) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) :
    (Ve.RevertsIn s c g ↔ decode c = none) ∧
    ∀ out : Bytes, (∃ fuel f, EvmYul.EVM.Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g)
      Inhabited.default (Ve.env s c) = .ok (.success f ⟨out.toArray⟩)) ↔
        (resultFor Ve.hashes c).map answer = some out := by
  obtain ⟨bad, ok⟩ := Ve.all_inputs s c g hg fits
  exact ⟨bad.trans (by simp [resultFor]), ok⟩

example (H : Hashes Id) (c : Input) : resultFor H c = (decode c).map fun sig =>
    Evm.verify H sig (load c.data 4) (load c.data 36) (load c.data 68) (load c.data 100) := rfl

example (H : Hashes Id) (c : Input) (bad : ∀ sig, decode c = some sig → sig.length ≠ 6772) :
    resultFor H c = evmResult c := resultFor_early H c bad

open EthLib.Execution.Evm (GasMeter MessageRunner runFrame step_decreases messageCallGas)
open Eth.Harness in
example (c : Input) (left : Nat) (e : Eth.Frame) (enough : 92741 ≤ left)
    (init : Eth.Start c (messageCallGas .dencun 0 left left 0 100).subCall e)
    (g : Nat) (child : MessageRunner .dencun Nat g) (b : GasMeter.gasHeld e.gas ≤ g) :
    let call := messageCallGas .dencun 0 left left 0 100
    ∃ f : Eth.Frame, runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun)
      g child e b = .ok f ∧ f.running = false ∧ Eth.Verdict (evmResult c) f ∧
      left + 23 - (left - call.cost + f.gas - 13) ≤ 91330 := by
  obtain ⟨f, hf, stopped, result, gas⟩ := warm_call enough init child b
  exact ⟨f, hf, stopped, result, (gas 23 13 window.2.1 window.2.2.1).2⟩

open Eth.Nested Eth.Harness in
example (c : Input) (gw aw io is : Wd) (rest : List Wd) (e : Eth.Frame)
    (p : Poised c gw aw io is 0 32 rest e) (output : 32 ≤ e.memory.size)
    (requested : gw.toNat = e.gas) (gas : 92741 ≤ e.gas)
    (bound : Nat) (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ after : Eth.Frame, after.pc = e.pc + 1 ∧
      after.stack.val.headD 0 &&& word (EthLib.Execution.Evm.memoryReadBytes after.memory 0 32).data.toList =
        (if evmResult c = some true then 1 else 0) ∧
      e.gas + 23 - (after.gas - 13) ≤ 91330 ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun) bound (nested bound) after b' := by
  obtain ⟨after, pc, ret, cost, loop⟩ := warm_runtime p output requested gas b
  exact ⟨after, pc, caller_bit ret, cost.2, loop⟩

example : gasWindowPC = 0x52bf1 ∧ gasWindow ++ gasDelta =
    [0x5a, 0x94, 0x83, 0x82, 0x51, 0x92, 0x01, 0x90, 0x5a, 0xfa,
     0x5f, 0x51, 0x16, 0x91, 0x5a, 0x81, 0x03] := by decide +kernel

open Eth.Nested Eth.Harness
open EthLib.Base (toAddressMasked)
open EthLib.Execution.Evm (accountCode memoryReadBytes)

-- Pin the pre-probe state independently: no call grant, post-state or result in the premises.
example (c : Input) (cd aw cont : Wd) (rest : List Wd) (e : Eth.Frame)
    (running : e.running = true) (pc : e.pc = 0x52bf1)
    (region : Probe.Region e.code 0x52bf1 (gasWindow ++ gasDelta))
    (stack : e.stack.val = cd :: 0 :: 32 :: cont :: aw :: rest) (space : rest.length + 8 ≤ 1024)
    (gas : 92766 ≤ e.gas) (fits : e.gas < 2^256)
    (warm : toAddressMasked aw ∈ e.substate.accessedAddresses)
    (code : accountCode e (toAddressMasked aw) = .ok Eth.raw) (depth : e.message.depth < 1024)
    (plain : ∀ p, e.message.txEnv.precompiles (toAddressMasked aw) = some p →
      EthLib.Execution.Evm.Precompiles.isPrecompile .dencun p.toU256.toNat = false)
    (allocated : cd.toNat + 32 + c.data.length ≤ e.memory.size)
    (noWrap : cd.toNat + 32 + c.data.length < 2^256)
    (length : (word (memoryReadBytes e.memory cd.toNat 32).data.toList).toNat = c.data.length)
    (data : memoryReadBytes e.memory (cd.toNat + 32) c.data.length = ⟨c.data.toArray⟩)
    (value : c.value = 0) (bound : Nat) (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ (last : Eth.Frame) (charge first : Wd),
      Probe.Trace e (gasWindow ++ gasDelta) last ∧ last.running = true ∧
      last.pc = 0x52c02 ∧
      last.stack.val = charge :: first :: cont :: (if evmResult c = some true then 1 else 0) :: rest ∧
      first.toNat = e.gas - 2 ∧ last.gas + 6 ≤ first.toNat ∧
      charge.toNat = first.toNat - (last.gas + 6) ∧ charge.toNat ≤ 91330 ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun) bound (nested bound) last b' :=
  used (c := c) (cd := cd) (aw := aw) ⟨running, pc, region.split.1, stack, space, gas, fits, warm,
    code, depth, plain, allocated, noWrap, length, data, value⟩ region.split.2 b

-- Pin the 17 opcodes and operands independently of the harness's link layout.
example (c : Input) (cd aw cont : Wd) (rest : List Wd) (e : Eth.Frame) (start : Nat)
    (running : e.running = true) (pc : e.pc = start)
    (region : Probe.Region e.code start
      [0x5a, 0x94, 0x83, 0x82, 0x51, 0x92, 0x01, 0x90, 0x5a, 0xfa, 0x5f, 0x51, 0x16, 0x91, 0x5a, 0x81, 0x03])
    (stack : e.stack.val = cd :: 0 :: 32 :: cont :: aw :: rest) (space : rest.length + 8 ≤ 1024)
    (gas : 77892 ≤ e.gas) (fits : e.gas < 2^256)
    (warm : toAddressMasked aw ∈ e.substate.accessedAddresses)
    (code : accountCode e (toAddressMasked aw) = .ok ⟨(Spec.be 15126 Geas.object).toArray⟩)
    (depth : e.message.depth < 1024)
    (plain : ∀ p, e.message.txEnv.precompiles (toAddressMasked aw) = some p →
      EthLib.Execution.Evm.Precompiles.isPrecompile .dencun p.toU256.toNat = false)
    (allocated : cd.toNat + 32 + c.data.length ≤ e.memory.size)
    (noWrap : cd.toNat + 32 + c.data.length < 2^256)
    (length : (word (memoryReadBytes e.memory cd.toNat 32).data.toList).toNat = c.data.length)
    (data : memoryReadBytes e.memory (cd.toNat + 32) c.data.length = ⟨c.data.toArray⟩)
    (value : c.value = 0) (bound : Nat) (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ (last : Eth.Frame) (charge first : Wd),
      Probe.Trace e (gasWindow ++ gasDelta) last ∧ last.running = true ∧ last.pc = start + 17 ∧
      last.stack.val = charge :: first :: cont :: (if Eth.geasDecision c = some true then 1 else 0) :: rest ∧
      first.toNat = e.gas - 2 ∧ charge.toNat = first.toNat - (last.gas + 6) ∧
      charge.toNat ≤ 76688 ∧ e.gas = last.gas + charge.toNat + 8 ∧
      (∃ (call child after : Eth.Frame) (gw is : Wd),
        Probe.Trace e (gasWindow.take 9) call ∧ call.gas = e.gas - 25 ∧
        76552 ≤ grant call gw (cd + 32) is 0 32 ∧
        Invocation .geas c gw aw (cd + 32) is 0 32 (cont :: first :: rest) call child after ∧
        Returned (Eth.geasDecision c) (cont :: first :: rest) call after ∧
        charge.toNat = 136 + (grant call gw (cd + 32) is 0 32 - child.gas)) ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun) bound (nested bound) last b' := by
  change Probe.Region e.code start (gasWindow ++ gasDelta) at region
  obtain ⟨last, charge, first, trace, live, finish, st, read, diff, cost, total,
    ⟨_, receipt, _⟩, loop⟩ := geas_used (start := start) (c := c) (cd := cd) (aw := aw)
      ⟨running, pc, region.split.1, stack, space, gas, fits, warm, code, depth, plain,
        allocated, noWrap, length, data, value⟩ region.split.2 b
  obtain ⟨call, child, after, gw, is, pre, left, _, _, enough, inv, ret, _, exactGas⟩ := receipt
  have eq : BitVec.ofNat 256 (e.gas - 2) = first := by
    rw [← read, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [eq] at inv ret
  exact ⟨last, charge, first, trace, live, finish, st, read, diff, cost, total,
    ⟨call, child, after, gw, is, pre, left, enough, inv, ret, exactGas⟩, loop⟩

/-- info: 'Comparison.Eth.Nested.geas_staticcall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Nested.geas_staticcall

/-- info: 'Comparison.Eth.Harness.geas_staticcall_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Harness.geas_staticcall_verify

/-- info: 'Comparison.Eth.Harness.geas_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Harness.geas_used

/-- info: 'Comparison.Eth.Harness.used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Harness.used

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
