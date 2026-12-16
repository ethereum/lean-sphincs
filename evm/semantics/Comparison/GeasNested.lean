module

public import Comparison.GeasEth
public import Comparison.Measured
public import Comparison.Nested
public import Comparison.ProbeTrace
public import Statements.Geas

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Bridge
open EthLib.Execution.Evm (GasMeter MessageRunner runFrame step_decreases processMessage resumeCall LawfulGasMeter)

/-- A normal false return and an empty revert have distinct success flags. -/
def geasDecision (c : Input) : Option Bool :=
  (Geas.dispatch c).map fun ok => ok && Geas.check concrete ((c.data.drop 324).take 6772)
    (load c.data 132) (load c.data 152) (load c.data 228) (load c.data 260)

theorem decision_eq (c : Input) :
    geasResult c = (geasDecision c).elim (.revert []) (fun ok => .ret (answer ok)) := by
  rw [← Geas.result_eq (H := concrete) (fun _ _ => rfl), Geas.resultFor, geasDecision]
  cases Geas.dispatch c <;> rfl

theorem decision_verify (pk msg sig extra : Bytes) (hp : pk.length = 40) (hm : msg.length = 40)
    (hs : sig.length = 6772) (size : 7096 + extra.length < 2^256) :
    geasDecision (Geas.callData pk msg sig extra) =
      some (Id.run (simulateQ keccakOracle (Spec.verify pk msg sig))) := by
  let c := Geas.callData pk msg sig extra
  have eq := (geas_verify pk msg sig extra hp hm hs size 76552 le_rfl _).mp
    ((geas_runtime c 76552 le_rfl _).mpr rfl)
  rw [decision_eq] at eq
  cases h : geasDecision c with
  | none => rw [h] at eq; contradiction
  | some b =>
    rw [h, Option.elim_some, SmallStep.Halt.ret.injEq] at eq
    have bits := congrArg word eq
    rw [answer, answer, word_bytes, word_bytes] at bits
    generalize Id.run _ = ok at bits ⊢
    cases b <;> cases ok <;> first | rfl | contradiction

private def Outcome (out : SmallStep.Halt) (f : Frame) : Prop :=
  match out with
  | .ret b => f.error = none ∧ f.output.data.toList = b
  | .revert b => f.error = some .revert ∧ f.output.data.toList = b

private def Reserved (reserve : Nat) (out : SmallStep.Halt) : Frame → Prop :=
  IsolatedRun (fun f => Outcome out f ∧ reserve ≤ f.gas)

private theorem reserve_run {c : Input} {reserve : Nat} {e : Frame} {out : SmallStep.Halt}
    (run : Geas.Done hashes c 0 [] zero out 76378)
    (rep : RepFor .geas c Geas.limit 0 [] zero (76378 + reserve) e) : Reserved reserve out e := by
  refine GeasSim.doneWith geas_rules reserve (Reserved reserve) ?_ ?_ ?_ run Geas.full_zero rep
  · intro x y o mv ih
    exact Move.prepend mv ih
  · intro pos a n st mem f loc fit r
    obtain ⟨_, mv, stopped, err, data, left⟩ := ret_paid (pr := .geas) loc (.inr fit) r
    exact mv.terminal stopped ⟨⟨err, data⟩, left⟩
  · intro pos st mem f loc r
    obtain ⟨_, mv, stopped, err, data, left⟩ := revert (pr := .geas) loc r
    exact mv.terminal stopped ⟨⟨err, data⟩, left⟩

/-- A Geas frame spends at most 76,552 gas and preserves the state, substate,
message and code for all calldata, including on REVERT. -/
theorem geas_bounded {c : Input} {grant : Nat} {e : Frame} (enough : 76552 ≤ grant)
    (init : StartFor .geas c grant e) {g : Nat} (child : MessageRunner fork Nat g)
    (b : GasMeter.gasHeld e.gas ≤ g) :
    ∃ f : Frame, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child e b = .ok f ∧
      f.running = false ∧ Verdict (geasDecision c) f ∧ grant - 76552 ≤ f.gas ∧ Isolated e f := by
  have run := Geas.run hashes c
  rw [Geas.result_eq (by rw [hashes_eq]; exact fun _ _ => rfl), decision_eq] at run
  have cost : memCost Geas.limit = 174 := by decide
  obtain ⟨f,exec,halt,iso,obs,left⟩ := reserve_run (reserve := grant - 76552) run
    (init.rep (by omega)) child b
  refine ⟨f,exec,halt,?_,left,iso⟩
  generalize geasDecision c = d at obs ⊢
  cases d <;> exact obs

namespace Nested
open EthLib.Base (U256 toAddressMasked)

/-- Bounds on the verifier frame, not the caller's gas meter. -/
def budget : Bridge.Program → Nat
  | .solidity => 91194
  | .geas => 76552

def decision : Bridge.Program → Input → Option Bool
  | .solidity => evmResult
  | .geas => geasDecision

/-- Both deployed programs preserve the entire world of their initial frame
and refund at least the surplus over the corresponding budget. -/
theorem run_paid {pr : Bridge.Program} {c : Input} {gas : Nat} {e : Frame}
    (hg : budget pr ≤ gas) (init : StartFor pr c gas e) {bound : Nat}
    (runner : MessageRunner fork Nat bound) (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ f, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound runner e b = .ok f ∧
      f.running = false ∧ Verdict (decision pr c) f ∧ gas - budget pr ≤ f.gas ∧ Isolated e f := by
  cases pr with
  | solidity => exact bounded_run hg init runner b
  | geas => exact geas_bounded hg init runner b

/-- A single linked witness for the STATICCALL, the child's execution and
rollback, and the caller's resumption. The gas inequalities concern the
very same child whose returned bytes are copied by `resumeCall`. For a cold
call `source` is the original caller and `e` deducts only the surcharge. -/
structure Invocation (pr : Bridge.Program) (c : Input) (gw aw io is oo os : U256)
    (rest : List U256) (e child after : Frame) (source : Frame := e) : Prop where
  step : EthLib.Execution.Evm.step fork source = .ok (.child (caller e (toAddressMasked aw) gw io is oo os)
    (message e (toAddressMasked aw) (rawFor pr) gw io is oo os)
    (resumeCall fork (caller e (toAddressMasked aw) gw io is oo os) 0 oo os))
  run : ∃ h, processMessage fork (message e (toAddressMasked aw) (rawFor pr) gw io is oo os)
    (caller e (toAddressMasked aw) gw io is oo os).state
    (caller e (toAddressMasked aw) gw io is oo os).substate.child = .ok ⟨child,h⟩
  stopped : child.running = false
  verdict : Verdict (decision pr c) child
  refund : grant e gw io is oo os - budget pr ≤ child.gas
  resume : resumeCall fork (caller e (toAddressMasked aw) gw io is oo os) 0 oo os child = .ok after
  resumed : Resumed e (toAddressMasked aw) gw io is oo os rest child after
  isolated : Isolated (EthLib.Execution.Evm.startFrame
    (message e (toAddressMasked aw) (rawFor pr) gw io is oo os)
    (caller e (toAddressMasked aw) gw io is oo os).state
    (caller e (toAddressMasked aw) gw io is oo os).substate.child (grant e gw io is oo os)) child
  state : after.state =
    (e.state.recordAccountRead (toAddressMasked aw)).recordAccountRead e.message.currentTarget
  substate : after.substate =
    { e.substate with accessedAddresses := e.substate.accessedAddresses.insert (toAddressMasked aw) }

variable {pr : Bridge.Program} {c : Input} {gw aw io is oo os : U256} {rest : List U256} {e : Frame}

/-- Even on REVERT, restoring the unchanged transaction state is the identity. -/
theorem rollback_unchanged {x f : Frame} {d : Option Bool} (result : Verdict d f)
    (same : f.state = x.state) : EthLib.Execution.Evm.rollbackOnError x.state f = f := by
  cases d with
  | some => exact rollback_ok result.1
  | none =>
    rw [rollback_revert result.1, ← same]
    rfl

theorem invoke_from {source : Frame}
    (step : EthLib.Execution.Evm.step fork source = .ok (.child (caller e (toAddressMasked aw) gw io is oo os)
      (message e (toAddressMasked aw) (rawFor pr) gw io is oo os)
      (resumeCall fork (caller e (toAddressMasked aw) gw io is oo os) 0 oo os)))
    (stack : e.stack.val = gw :: aw :: io :: is :: oo :: os :: rest)
    (plain : ∀ p, e.message.txEnv.precompiles (toAddressMasked aw) = some p →
      EthLib.Execution.Evm.Precompiles.isPrecompile .dencun p.toU256.toNat = false)
    (data : (message e (toAddressMasked aw) (rawFor pr) gw io is oo os).data = ⟨c.data.toArray⟩)
    (value : c.value = 0) (hg : budget pr ≤ grant e gw io is oo os) :
    ∃ child after, Invocation pr c gw aw io is oo os rest e child after source := by
  let x := caller e (toAddressMasked aw) gw io is oo os
  let m := message e (toAddressMasked aw) (rawFor pr) gw io is oo os
  let initial : Frame := EthLib.Execution.Evm.startFrame m x.state x.substate.child m.gas
  obtain ⟨f, ⟨halt, result, left, iso⟩, run⟩ := process (m := m) (st := x.state)
    (sub := x.substate.child) (P := fun f => f.running = false ∧ Verdict (decision pr c) f ∧
      grant e gw io is oo os - budget pr ≤ f.gas ∧ Isolated initial f)
    (no_precompile plain) rfl (run_paid hg
      (start_frame (c := c) m x.state x.substate.child 0 rfl data value.symm))
  rw [rollback_unchanged (x := x) result iso.state] at run
  obtain ⟨after, resume, resumed⟩ := Nested.resume stack (a := toAddressMasked aw) f
  exact ⟨f, after, step, run,
    halt, result, left, resume, resumed, iso, resumed.state.trans iso.state,
    resumed.incorporated.trans (incorporate_unchanged (x := x) iso.substate)⟩

/-- The target is warm, the input exists in caller memory, and the actual
EIP-150 grant suffices. No assumption is made on output size or alignment. -/
theorem invoke (p : PoisedFor pr c gw aw io is oo os rest e) (hg : budget pr ≤ grant e gw io is oo os) :
    ∃ child after, Invocation pr c gw aw io is oo os rest e child after :=
  invoke_from (e := e) (step_child p.op p.stack p.warm p.code p.depth p.gas)
    p.stack p.plain ((read_extend p.input).trans p.data) p.value hg

/-- A Geas call with arbitrary output range. The caller pays for warm access,
memory expansion, and exactly the gas not returned by this child. -/
theorem geas_staticcall (p : PoisedFor .geas c gw aw io is oo os rest e)
    (hg : 76552 ≤ grant e gw io is oo os) {bound : Nat} (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ child after, Invocation .geas c gw aw io is oo os rest e child after ∧
      Verdict (geasDecision c) child ∧
      e.gas = after.gas + 100 + (growth e io is oo os).cost + (grant e gw io is oo os - child.gas) ∧
      grant e gw io is oo os - child.gas ≤ 76552 ∧
      Harness.Probe.Trace e [0xfa] after ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) after b' := by
  obtain ⟨child, after, inv⟩ := invoke p hg
  obtain ⟨upper, run⟩ := inv.run
  have trace : Harness.Probe.Trace e [0xfa] after :=
    .call p.running p.op inv.step rfl run inv.resume .done
  have afford := grant_le (gw := gw) p.gas
  have gas := inv.resumed.gas
  have left : grant e gw io is oo os - 76552 ≤ child.gas := inv.refund
  change child.gas ≤ grant e gw io is oo os at upper
  exact ⟨child, after, inv, inv.verdict, by omega, by omega, trace, trace.loop b⟩

end Nested
end Comparison.Eth
