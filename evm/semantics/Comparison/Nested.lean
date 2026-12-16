module

public import Comparison.NestedStep
public import Comparison.EthRun
public import Comparison.Refund
public import Comparison.RejectEth
public import Comparison.Verifier

/-!
# The verifier under a STATICCALL in EthLib

A caller frame at Cancun runs STATICCALL to an account that holds the verifier's code. The step
of the caller, `callStep .staticcall`, sends its message; `processMessage` runs the verifier's
frame; `resumeCall` gives the caller its flag, its return data and the copy of the output.

Nothing about the callee's result is assumed: it comes from the local machine's `Returns` or
`Rejects` and the simulation of the local machine in EthLib. The caller is any frame poised at
STATICCALL with the call data in memory, a warm target that is no precompile, a depth below the
limit and the gas for the access and the growth of memory; its own static flag is arbitrary.
-/

@[expose] public section
namespace Comparison.Eth.Nested
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Evm (accountCode memoryReadBytes memoryExtend memoryWrite processMessage
  resumeCall runFrame step_decreases LawfulGasMeter)

/-- A caller frame at STATICCALL to `toAddressMasked aw` with the operands `gw aw io is oo os`
on top of `rest`. The call data `c` is in memory at `io`, and the target holds the verifier. -/
structure PoisedFor (pr : Bridge.Program) (c : Input) (gw aw io is oo os : U256)
    (rest : List U256) (e : Frame) : Prop where
  running : e.running = true
  op : e.code[e.pc]? = some 0xfa
  stack : e.stack.val = gw :: aw :: io :: is :: oo :: os :: rest
  warm : toAddressMasked aw ∈ e.substate.accessedAddresses
  code : accountCode e (toAddressMasked aw) = .ok (rawFor pr)
  depth : e.message.depth < 1024
  plain : ∀ p, e.message.txEnv.precompiles (toAddressMasked aw) = some p →
    EthLib.Execution.Evm.Precompiles.isPrecompile .dencun p.toU256.toNat = false
  input : io.toNat + is.toNat ≤ e.memory.size
  data : memoryReadBytes e.memory io.toNat is.toNat = ⟨c.data.toArray⟩
  value : c.value = 0
  gas : 100 + (growth e io is oo os).cost ≤ e.gas

abbrev Poised := PoisedFor .solidity

section
variable {c : Input} {gw aw io is oo os : U256} {rest : List U256} {e : Frame}

/-- The frame of the verifier that `processMessage` starts, from any state and substate. -/
theorem callee_start {pr : Bridge.Program} (p : PoisedFor pr c gw aw io is oo os rest e) (st sub) :
    StartFor pr c (grant e gw io is oo os)
      (EthLib.Execution.Evm.startFrame (message e (toAddressMasked aw) (rawFor pr) gw io is oo os) st sub
        (EthLib.Execution.Evm.GasMeter.start (grant e gw io is oo os) 0)) :=
  start_frame (c := c) (message e (toAddressMasked aw) (rawFor pr) gw io is oo os) st sub 0 rfl
    ((read_extend p.input).trans p.data) p.value.symm

/-- The step of the caller, and the run of its message. -/
theorem callee {pr : Bridge.Program} (p : PoisedFor pr c gw aw io is oo os rest e) {P : Frame → Prop}
    (run : ∀ st sub {bound} (R : EthLib.Execution.Evm.MessageRunner fork Nat bound)
      (b : EthLib.Execution.Evm.GasMeter.gasHeld (grant e gw io is oo os) ≤ bound),
      ∃ f, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound R
        (EthLib.Execution.Evm.startFrame (message e (toAddressMasked aw) (rawFor pr) gw io is oo os) st sub
          (EthLib.Execution.Evm.GasMeter.start (grant e gw io is oo os) 0)) b = .ok f ∧ P f) :
    let x := caller e (toAddressMasked aw) gw io is oo os
    let m := message e (toAddressMasked aw) (rawFor pr) gw io is oo os
    EthLib.Execution.Evm.step fork e = .ok (.child x m (resumeCall fork x 0 oo os)) ∧
      ∃ f, P f ∧ ∃ h, processMessage fork m x.state x.substate.child =
        .ok ⟨EthLib.Execution.Evm.rollbackOnError x.state f, h⟩ :=
  ⟨step_child p.op p.stack p.warm p.code p.depth p.gas,
    process (no_precompile p.plain) rfl (run _ _)⟩

/-- STATICCALL to the verifier, on call data that the local machine returns `out` for with gas
`g` at most the gas that the call passes on.

The verifier's frame halts with no error, returns `out` and keeps at least `grant - g` of its gas.
The caller resumes with 1 on its stack, `out` as return data and in memory at `oo`, the next
program counter, and the gas it kept plus that of the verifier. -/
theorem staticcall_returns (p : Poised c gw aw io is oo os rest e) {g : Nat} {out : Bytes}
    (run : Returns image hashes c g out) (hg : g ≤ grant e gw io is oo os) :
    let x := caller e (toAddressMasked aw) gw io is oo os
    let m := message e (toAddressMasked aw) raw gw io is oo os
    EthLib.Execution.Evm.step fork e = .ok (.child x m (resumeCall fork x 0 oo os)) ∧
      ∃ child h, processMessage fork m x.state x.substate.child = .ok ⟨child, h⟩ ∧
        child.running = false ∧ child.error = none ∧ child.output.data.toList = out ∧
        grant e gw io is oo os - g ≤ child.gas ∧
        ∃ after, resumeCall fork x 0 oo os child = .ok after ∧
          Resumed e (toAddressMasked aw) gw io is oo os rest child after := by
  obtain ⟨cap, credit, paid, runs⟩ := run
  obtain ⟨hs, f, ⟨hr, he, ho, hgas⟩, h, hp⟩ := callee p (P := fun f => f.running = false ∧
      f.error = none ∧ f.output.data.toList = out ∧ grant e gw io is oo os - g ≤ f.gas)
    (fun st sub _ R b => by
      obtain ⟨f, eq, r, er, o, k, _⟩ := refund (reserve := grant e gw io is oo os - g) runs
        ((callee_start p st sub).rep (by omega)) R b
      exact ⟨f, eq, r, er, o, k⟩)
  refine ⟨hs, _, h, hp, ?_⟩
  rw [rollback_ok he]
  exact ⟨hr, he, ho, hgas, resume p.stack f⟩

/-- STATICCALL to the verifier, on call data that the local machine rejects with gas `credit`,
when the call passes on gas for it and the verifier's memory.

The verifier's frame reverts with no output and keeps at least the rest of its gas. The caller
resumes with 0 on its stack, empty return data, its memory as the call grew it, the next program
counter, and the gas it kept plus that of the verifier. -/
theorem staticcall_rejects (p : Poised c gw aw io is oo os rest e) {credit : Nat}
    (run : Rejects hashes c 0 [] zero credit) (hg : credit + memCost 950 ≤ grant e gw io is oo os) :
    let x := caller e (toAddressMasked aw) gw io is oo os
    let m := message e (toAddressMasked aw) raw gw io is oo os
    EthLib.Execution.Evm.step fork e = .ok (.child x m (resumeCall fork x 0 oo os)) ∧
      ∃ child h, processMessage fork m x.state x.substate.child = .ok ⟨child, h⟩ ∧
        child.running = false ∧ child.error = some .revert ∧ child.output.data.toList = [] ∧
        grant e gw io is oo os - (credit + memCost 950) ≤ child.gas ∧
        ∃ after, resumeCall fork x 0 oo os child = .ok after ∧
          Resumed e (toAddressMasked aw) gw io is oo os rest child after := by
  obtain ⟨hs, f, ⟨hr, he, ho, hgas⟩, h, hp⟩ := callee p (P := fun f => f.running = false ∧
      f.error = some .revert ∧ f.output.data.toList = [] ∧
      grant e gw io is oo os - (credit + memCost 950) ≤ f.gas)
    (fun st sub _ R b => by
      obtain ⟨f, eq, r, er, o, k, _⟩ :=
        refund_reject (reserve := grant e gw io is oo os - (credit + memCost 950)) run
          ((callee_start p st sub).rep (by omega)) R b
      exact ⟨f, eq, r, er, o, k⟩)
  refine ⟨hs, _, h, hp, ?_⟩
  rw [rollback_revert he]
  exact ⟨hr, he, ho, hgas, resume p.stack _⟩

end

/-! ## The caller's own loop

In `processMessage`, a frame runs its messages with `nested` (`process_nested`). So a caller
frame poised at STATICCALL goes on from the frame that `resumeCall` gives. -/

section
variable {c : Input} {gw aw io is oo os : U256} {rest : List U256} {e : Frame}

private theorem loop {child after : Frame} {bound : Nat}
    {b : EthLib.Execution.Evm.GasMeter.gasHeld e.gas ≤ bound}
    (running : e.running = true)
    (hs : EthLib.Execution.Evm.step fork e = .ok (.child (caller e (toAddressMasked aw) gw io is oo os)
      (message e (toAddressMasked aw) raw gw io is oo os)
      (resumeCall fork (caller e (toAddressMasked aw) gw io is oo os) 0 oo os)))
    {h} (hp : processMessage fork (message e (toAddressMasked aw) raw gw io is oo os)
      (caller e (toAddressMasked aw) gw io is oo os).state
      (caller e (toAddressMasked aw) gw io is oo os).substate.child = .ok ⟨child, h⟩)
    (hres : resumeCall fork (caller e (toAddressMasked aw) gw io is oo os) 0 oo os child = .ok after) :
    ∃ b', runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) e b =
      runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) after b' :=
  runFrame_child running hs (fun _ => ⟨h, hp⟩) hres

/-- In the loop of a caller frame in `processMessage`, STATICCALL to the verifier on call data
that the local machine returns `out` for goes on from the caller with flag 1 and data `out`. -/
theorem loop_returns (p : Poised c gw aw io is oo os rest e) {g : Nat} {out : Bytes}
    (run : Returns image hashes c g out) (hg : g ≤ grant e gw io is oo os) {bound : Nat}
    (b : EthLib.Execution.Evm.GasMeter.gasHeld e.gas ≤ bound) :
    ∃ child after, child.error = none ∧ child.output.data.toList = out ∧
      grant e gw io is oo os - g ≤ child.gas ∧
      Resumed e (toAddressMasked aw) gw io is oo os rest child after ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) after b' := by
  obtain ⟨hs, child, h, hp, -, he, ho, hgas, after, hres, res⟩ := staticcall_returns p run hg
  exact ⟨child, after, he, ho, hgas, res, loop p.running hs hp hres⟩

/-- In the loop of a caller frame in `processMessage`, STATICCALL to the verifier on call data
that the local machine rejects goes on from the caller with flag 0 and no data. -/
theorem loop_rejects (p : Poised c gw aw io is oo os rest e) {credit : Nat}
    (run : Rejects hashes c 0 [] zero credit) (hg : credit + memCost 950 ≤ grant e gw io is oo os)
    {bound : Nat} (b : EthLib.Execution.Evm.GasMeter.gasHeld e.gas ≤ bound) :
    ∃ child after, child.error = some .revert ∧ child.output.data.toList = [] ∧
      grant e gw io is oo os - (credit + memCost 950) ≤ child.gas ∧
      Resumed e (toAddressMasked aw) gw io is oo os rest child after ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) after b' := by
  obtain ⟨hs, child, h, hp, -, he, ho, hgas, after, hres, res⟩ := staticcall_rejects p run hg
  exact ⟨child, after, he, ho, hgas, res, loop p.running hs hp hres⟩

/-- STATICCALL to the verifier on canonical ABI call data with a signature below `2^64` bytes,
when the call passes on at least 91194 gas: the verifier returns the ABI encoding of the
normative verifier over Keccak-f[1600], and the caller resumes with flag 1 and those bytes. -/
theorem staticcall_verify {sig : Bytes} {pw rw mw nw : Wd} (hs : sig.length < 2^64)
    (p : Poised (abi sig pw rw mw nw) gw aw io is oo os rest e)
    (hg : 91194 ≤ grant e gw io is oo os) :
    let x := caller e (toAddressMasked aw) gw io is oo os
    let m := message e (toAddressMasked aw) raw gw io is oo os
    EthLib.Execution.Evm.step fork e = .ok (.child x m (resumeCall fork x 0 oo os)) ∧
      ∃ child h, processMessage fork m x.state x.substate.child = .ok ⟨child, h⟩ ∧
        child.running = false ∧ child.error = none ∧
        child.output.data.toList = answer (evmAnswer sig pw rw mw nw) ∧
        ∃ after, resumeCall fork x 0 oo os child = .ok after ∧
          Resumed e (toAddressMasked aw) gw io is oo os rest child after := by
  have run := run_verify hashes sig pw rw mw nw hs _ hg
  rw [hashes_eq, show Evm.verify concrete sig pw rw mw nw = evmAnswer sig pw rw mw nw by
    rw [evmAnswer, Evm.Concrete.verify, verify_eq concrete concrete_sized]] at run
  rw [← hashes_eq] at run
  obtain ⟨hs, child, h, hp, hr, he, ho, -, after, hres, res⟩ := staticcall_returns p run (le_refl _)
  exact ⟨hs, child, h, hp, hr, he, ho, after, hres, res⟩

end

end Comparison.Eth.Nested

/-- info: 'Comparison.Eth.Nested.staticcall_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Nested.staticcall_returns

/-- info: 'Comparison.Eth.Nested.staticcall_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Nested.staticcall_rejects

/-- info: 'Comparison.Eth.Nested.loop_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Nested.loop_returns

/-- info: 'Comparison.Eth.Nested.loop_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Nested.loop_rejects

/-- info: 'Comparison.Eth.Nested.staticcall_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.Nested.staticcall_verify
