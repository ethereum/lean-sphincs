import Comparison.EthBoundary
import Comparison.PwBoundary
import Comparison.VeBoundary
import Comparison.FrameAgreement
import Comparison.GeasReadback

namespace Comparison
open leanSphincs leanSphincs.Evm Spec Bridge

/-- Status and full RETURNDATA are independent of the output buffer size.
The grant is capped *after* access and expansion. Each interpreter supplies
its own actual refund; no equality of gas consumption is assumed. -/
structure Receipt (d : Option Bool) (limit status : Nat) (data : ByteArray)
    (pre post overhead request grant refund : Nat) : Prop where
  flag : status = if d.isSome then 1 else 0
  output : data.data.toList = (d.map answer).getD []
  cap : grant = min request ((pre - overhead) - (pre - overhead) / 64)
  upper : refund ≤ grant
  charge : pre = post + overhead + (grant - refund)
  spent : grant - refund ≤ limit

namespace Eth.Nested

def Calls (pr : Bridge.Program) (c : Input) (d : Option Bool) : Prop :=
  ∀ {gw aw io is oo os rest e}, Ready pr c gw aw io is oo os rest e →
    budget pr ≤ forwarded e gw aw io is oo os →
    ∃ child post, Invocation pr c gw aw io is oo os rest (priced e (surcharge e aw)) child post e ∧
      Harness.Probe.Trace e [0xfa] post ∧
      Receipt d (budget pr) (post.stack.val.headD 0).toNat post.returnData e.gas post.gas
        (overhead e aw io is oo os) gw.toNat (forwarded e gw aw io is oo os) child.gas

theorem calls (pr : Bridge.Program) (c : Input) : Calls pr c (decision pr c) := by
  intro gw aw io is oo os rest e p hg
  obtain ⟨child, post, inv, trace, charge, spent⟩ := execute p hg
  obtain ⟨upper, _⟩ := inv.run
  refine ⟨child, post, inv, trace, ?_, ?_, ?_, upper, charge, spent⟩
  · rw [inv.resumed.stack, List.headD_cons]
    have v := inv.verdict
    cases hd : decision pr c <;> rw [hd] at v <;> rw [v.1] <;> rfl
  · rw [inv.resumed.returnData]
    have v := inv.verdict
    cases hd : decision pr c <;> rw [hd] at v <;> exact v.2
  · unfold forwarded grant priced overhead growth EthLib.Execution.Evm.maxMessageCallGas
    dsimp only [growth]
    omega

end Eth.Nested

namespace Pw.Nested

def Calls (pr : Bridge.Program) (c : Input) (d : Option Bool) : Prop :=
  ∀ {gw aw io is oo os rest e}, PoisedFor pr c gw aw io is oo os rest e →
    Eth.Nested.budget pr ≤ grant e gw aw io is oo os →
    ∃ child post, Invocation pr c gw aw io is oo os rest e child post ∧
      Receipt d (Eth.Nested.budget pr) (post.stack.headD 0).toNat post.returnData
        e.gasAvailable post.gasAvailable (cost e aw io is oo os) gw.toNat
        (grant e gw aw io is oo os) child.gasAvailable

theorem calls {pr : Bridge.Program} {c : Input} {d : Option Bool}
    (eq : outcome pr c = d.elim (.revert []) (fun b => .ret (answer b))) : Calls pr c d := by
  intro gw aw io is oo os rest e p hg
  have same : budget pr = Eth.Nested.budget pr := by cases pr <;> rfl
  obtain ⟨child, post, inv⟩ := invoke p (same.symm ▸ hg)
  refine ⟨child, post, inv, ?_, ?_, rfl, inv.refund, inv.gas, same ▸ inv.spent⟩
  · rw [inv.stack, eq]; cases d <;> rfl
  · rw [inv.data, eq]; cases d <;> simp [payload]

end Pw.Nested

namespace Ve.Nested

def Calls (pr : Bridge.Program) (c : Input) (d : Option Bool) : Prop :=
  ∀ {e a gw}, PoisedFor pr c e a gw → Eth.Nested.budget pr ≤ grant e a gw →
    ∃ bound, ∀ k, bound ≤ k → ∃ refund post, Invocation pr c e a gw k refund post ∧
      Receipt d (Eth.Nested.budget pr) (post.stack.headD 0).toNat post.returnData
        e.gasAvailable.toNat post.gasAvailable.toNat (growth e a + access e a) gw.toNat
        (grant e a gw) refund.toNat

theorem calls {pr : Bridge.Program} {c : Input} {d : Option Bool}
    (eq : outcome pr c = d.elim (.revert []) (fun b => .ret (answer b))) : Calls pr c d := by
  intro e a gw p hg
  have same : budget pr = Eth.Nested.budget pr := by cases pr <;> rfl
  obtain ⟨bound, run⟩ := invoke p (same.symm ▸ hg)
  refine ⟨bound, fun k hk => ?_⟩
  obtain ⟨refund, post, inv⟩ := run k hk
  refine ⟨refund, post, inv, ?_, ?_, ?_, inv.upper, ?_, ?_⟩
  · rw [inv.resumed.stack, eq]; cases d <;> rfl
  · rw [inv.resumed.output, eq]; cases d <;> simp [output]
  · rw [grant, Nat.sub_sub, min_comm]; rfl
  · rw [← Nat.add_assoc, inv.spent]
  · have := inv.left; omega

end Ve.Nested

/-- All sites, not just the GAS-probe caller. Each invocation includes the
interpreter's own copy into the requested output range and post-world. -/
def BoundaryAgreement (pr : Bridge.Program) (c : Input) (d : Option Bool) : Prop :=
  Eth.Nested.Calls pr c d ∧ Pw.Nested.Calls pr c d ∧ Ve.Nested.Calls pr c d

private theorem outcomes_eq (pw : VerifierHashes Pw.hashes concrete) (ve : VerifierHashes Ve.hashes concrete)
    (pr : Bridge.Program) (c : Input) :
    let out := (Eth.Nested.decision pr c).elim (.revert []) (fun b => SmallStep.Halt.ret (answer b))
    Pw.outcome pr c = out ∧ Ve.outcome pr c = out := by
  constructor
  · cases pr with
    | solidity => simp only [Pw.outcome, resultFor_concrete pw, Eth.Nested.decision]
    | geas => rw [Pw.outcome, Geas.result_eq pw, Eth.decision_eq]; rfl
  · cases pr with
    | solidity => rw [Ve.outcome, resultFor_concrete ve]; rfl
    | geas => rw [Ve.outcome, Geas.result_eq ve, Eth.decision_eq]; rfl

theorem boundary_upstream (pw : VerifierHashes Pw.hashes concrete) (ve : VerifierHashes Ve.hashes concrete)
    (pr : Bridge.Program) (c : Input) : BoundaryAgreement pr c (Eth.Nested.decision pr c) := by
  obtain ⟨p, v⟩ := outcomes_eq pw ve pr c
  exact ⟨Eth.Nested.calls pr c, Pw.Nested.calls p, Ve.Nested.calls v⟩

open EthLib.Execution.Evm (GasMeter MessageRunner runFrame step_decreases) in
/-- The frame whose output establishes agreement is also the frame whose
world and remaining gas are bounded. No default addresses or maps. On
REVERT, EVMYulLean's `X` yields gas and bytes; `Θ` handles rollback. -/
def WorldAgreement (pr : Bridge.Program) (c : Input) (d : Option Bool) : Prop :=
  let limit := Eth.Nested.budget pr
  let out := d.elim (.revert []) (fun b => SmallStep.Halt.ret (answer b))
  (∀ {e : Eth.Frame}, Eth.StartFor pr c limit e →
    ∀ {bound} (runner : MessageRunner Eth.fork Nat bound) (b : GasMeter.gasHeld e.gas ≤ bound),
    ∃ f, runFrame (EthLib.Execution.Evm.step Eth.fork) (step_decreases Eth.fork) bound runner e b = .ok f ∧
      f.running = false ∧ Eth.Verdict d f ∧ e.gas - limit ≤ f.gas ∧ Eth.Isolated e f) ∧
  (∀ {e : Pw.Frame}, Pw.StartFor pr c limit e → ∃ f, Pw.Path e f ∧
    f.halt = Pw.haltKind out ∧ f.hReturn = Pw.payload out ∧
    e.gasAvailable - limit ≤ f.gasAvailable) ∧
  (∀ {e : Ve.Frame}, Ve.StartFor pr c limit e →
    Ve.Exits pr (e.gasAvailable.toNat - limit) out e)

theorem world_upstream (pw : VerifierHashes Pw.hashes concrete) (ve : VerifierHashes Ve.hashes concrete)
    (pr : Bridge.Program) (c : Input) : WorldAgreement pr c (Eth.Nested.decision pr c) := by
  obtain ⟨p, v⟩ := outcomes_eq pw ve pr c
  refine ⟨fun {e} s => Eth.Nested.run_paid s.gas { s with gas := le_rfl }, ?_, ?_⟩
  · intro e s
    have same : Pw.budget pr = Eth.Nested.budget pr := by cases pr <;> rfl
    obtain ⟨f, path, halt, output, spent⟩ := s.run same.le
    rw [p] at halt output
    exact ⟨f, path, halt, output, by omega⟩
  · intro e s
    have same : Ve.budget pr = Eth.Nested.budget pr := by cases pr <;> rfl
    have run := s.run same.le
    rw [v, same] at run
    exact run

/-- Exceptional child exits leave stale memory. The flag actually pushed
by powdr still masks *any* caller word to zero, at any grant. -/
theorem Pw.Nested.exception_mask {child : Pw.Frame} {s : EvmSemantics.EVM.Frame}
    {calls : List EvmSemantics.EVM.Frame} {err : EvmSemantics.ExecutionException}
    (halt : child.halt = .Exception err) (saved : child.callStack = s :: calls)
    (kind : s.createAddr = none) :
    ∃ post, EvmSemantics.EVM.Step child post ∧ post.stack = 0 :: s.stack ∧ post.returnData = .empty ∧
      post.memory = s.memory ∧ post.gasAvailable = s.gasAvailable ∧
      ∀ word : Wd, (post.stack.headD 0).land (Pw.liftW word) = 0 := by
  obtain ⟨post, step, _, _, stack, data, _, _, mem, _, _, _, gas⟩ := Pw.Nested.exception_return halt saved kind
  refine ⟨post, step, stack, data, mem, gas, fun word => ?_⟩
  rw [stack, List.headD_cons, show (0 : EvmSemantics.UInt256) = Pw.liftW 0 from rfl, ← Pw.lift_and]
  simp

theorem Ve.Nested.exception_mask {pr : Bridge.Program} {c : Input} {e : Ve.Frame} {a : Ve.CallArgs}
    {gw : EvmYul.UInt256} {k : Nat} (p : Ve.Nested.PoisedFor pr c e a gw)
    {err : EvmYul.EVM.ExecutionException} (evm : err ≠ .OutOfFuel)
    (h : Ve.Nested.childRun pr k e a (Ve.Nested.grant e a gw) = .error err) :
    ∃ post, Ve.Nested.Resumption e a gw (k+3) e.accountMap ⟨0⟩ false .empty post ∧
      post.stack = 0 :: a.rest ∧ post.memory = e.memory ∧
      ∀ word : Wd, (post.stack.headD 0).land (Ve.liftW word) = 0 := by
  obtain ⟨_, post, r, stack, mem, _⟩ := Ve.Nested.exceptional p evm h
  refine ⟨post, r, stack, mem, fun word => ?_⟩
  rw [stack, List.headD_cons, show (⟨0⟩ : EvmYul.UInt256) = Ve.liftW 0 from rfl, Ve.lift_and]
  simp
  rfl

/-- The upstream byte-size comparison wraps at 2^251 active words. In
particular it reports zero even when memory holds a nonzero first word. -/
theorem Ve.lookup_wrap (m : EvmYul.MachineState) (h : m.activeWords.toNat = 2^251) :
    m.lookupMemory (Ve.liftW 0) = Ve.liftW 0 := by
  have wrapped : Ve.liftW 0 ≥ m.activeWords * (⟨32⟩ : EvmYul.UInt256) := by
    change (m.activeWords.toBitVec * (32 : Wd)).toNat ≤ 0
    rw [BitVec.toNat_mul]
    change m.activeWords.toNat * 32 % 2^256 ≤ 0
    rw [h]
    decide
  rw [EvmYul.MachineState.lookupMemory, ite_eq_left (Or.inr wrapped)]
  rfl

/-- Even below the upstream 64-bit panic guard the host-sized padding
count can wrap: 2^32 missing bytes become zero on a 32-bit host. -/
theorem Ve.padding_wrap (host : System.Platform.numBits = 32) :
    (ByteArray.empty.readWithPadding 0 (2^32)).data.toList = [] := by
  have read : ByteArray.empty.readWithoutPadding 0 (2^32) = .empty := by
    rw [ByteArray.readWithoutPadding, ite_eq_left (show 0 ≥ ByteArray.empty.size by decide)]
  simp only [ByteArray.readWithPadding, ite_eq_right (by decide : ¬ (2:Nat)^32 ≥ 2^64), read,
    ByteArray.data_append, Array.toList_append, ffi.ByteArray.zeroes, USize.toNat,
    BitVec.natCast_eq_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat, Array.toList_replicate, host]
  rfl

end Comparison
