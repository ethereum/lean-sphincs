import ConcreteVerity
import Comparison.FrameAgreement
import Comparison.GeasAgreement
import Comparison.GeasMeters
import Comparison.BoundaryAgreement

namespace Comparison
open leanSphincs leanSphincs.Evm Spec

/-- Concrete builds only. The kernel checks the two backend bindings in these
builds; `frame_agreement` states the weaker requirement on the original sources. -/
theorem concrete_frames (static : Bool) (c : Input) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) :
    Observes (Eth.ReturnsDataIn static c g) (Eth.RevertsIn static c g) (evmResult c) ∧
    Observes (Pw.ReturnsDataIn static c g) (Pw.RevertsIn static c g) (evmResult c) ∧
    Observes (Ve.ReturnsDataIn static c g) (Ve.RevertsIn static c g) (evmResult c) := by
  apply frame_agreement _ _ static c g hg fits
  · rw [Pw.hashes_eq_of_backend Pw.backend]; exact fun _ _ => rfl
  · rw [Ve.hashes_eq_of_backend Ve.backend]; exact fun _ _ => rfl

private theorem outcomes {ret : Bytes → Prop} {rev : Prop} {c : Input} {g : Nat}
    (hg : 91194 ≤ g) (h : Observes ret rev (evmResult c)) :
    (rev ↔ SmallStep.Exec deployed concrete c (SmallStep.start g) (.revert [])) ∧
    ∀ out, ret out ↔ SmallStep.Exec deployed concrete c (SmallStep.start g) (.ret out) := by
  constructor
  · rw [h.1, evm_runtime c g hg]
    cases evmResult c <;> simp
  · intro out
    rw [h.2, evm_runtime c g hg]
    cases evmResult c <;> simp [eq_comm]

/-- The outcomes of all three static interpreters compared to instruction-level
execution of the raw 11,918 bytes, for arbitrary calldata and unsigned 256-bit gas. -/
theorem static_runtime (c : Input) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) :
    let localRun := SmallStep.Exec deployed concrete c (SmallStep.start g)
    (Eth.RevertsIn true c g ↔ localRun (.revert [])) ∧
    (Pw.RevertsIn true c g ↔ localRun (.revert [])) ∧
    (Ve.RevertsIn true c g ↔ localRun (.revert [])) ∧
    ∀ out, (Eth.StaticReturnsData c g out ↔ localRun (.ret out)) ∧
      (Pw.StaticReturnsData c g out ↔ localRun (.ret out)) ∧
      (Ve.StaticReturnsData c g out ↔ localRun (.ret out)) := by
  obtain ⟨a, b, d⟩ := concrete_frames true c g hg fits
  obtain ⟨ar, at'⟩ := outcomes hg a
  obtain ⟨br, bt⟩ := outcomes hg b
  obtain ⟨dr, dt⟩ := outcomes hg d
  exact ⟨ar, br, dr, fun out => ⟨at' out, bt out, dt out⟩⟩

/-- In the concrete builds both foreign hash operations are definitions.
All three runtimes agree with local execution at the Geas frame bound. -/
theorem geas_equivalence (s : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g) (fits : g < 2^256) :
    let run := Geas.Exec Geas.deployed concrete c (SmallStep.start g)
    (Eth.GeasReverts s c g ↔ run (.revert [])) ∧
    (Pw.GeasReverts s c g ↔ run (.revert [])) ∧
    (Ve.GeasReverts s c g ↔ run (.revert [])) ∧
    (∀ b, (Eth.GeasReturns s c g b ↔ run (.ret b)) ∧
      (Pw.GeasReturns s c g b ↔ run (.ret b)) ∧
      (Ve.GeasReturns s c g b ↔ run (.ret b))) ∧
    ∃ bound, ∀ fuel, bound ≤ fuel → Ve.GeasAt s c g fuel (geasResult c) := by
  obtain ⟨eth, pw, ve, fuel⟩ := geas_frames
    (by rw [Pw.hashes_eq_of_backend Pw.backend]; exact fun _ _ => rfl)
    (by rw [Ve.hashes_eq_of_backend Ve.backend]; exact fun _ _ => rfl) s c g hg fits
  have obs (h : SmallStep.Halt) := (geas_runtime c g hg h).trans eq_comm
  exact ⟨eth.1.trans (obs _).symm, pw.1.trans (obs _).symm, ve.1.trans (obs _).symm,
    fun b => ⟨(eth.2 b).trans (obs _).symm, (pw.2 b).trans (obs _).symm, (ve.2 b).trans (obs _).symm⟩,
    fuel⟩

/-- For canonical inputs all three interpreters return exactly the normative
ABI word, including when the signature is invalid. -/
theorem geas_spec (s : Bool) (pk msg sig extra : Bytes) (hp : pk.length = 40) (hm : msg.length = 40)
    (hs : sig.length = 6772) (size : 7096 + extra.length < 2^256)
    (g : Nat) (hg : 76552 ≤ g) (fits : g < 2^256) (b : Bytes) :
    let c := Geas.callData pk msg sig extra
    let expected := answer (Id.run (simulateQ keccakOracle (Spec.verify pk msg sig)))
    (Eth.GeasReturns s c g b ↔ b = expected) ∧
    (Pw.GeasReturns s c g b ↔ b = expected) ∧
    (Ve.GeasReturns s c g b ↔ b = expected) := by
  have spec := geas_verify pk msg sig extra hp hm hs size g hg (.ret b)
  rw [SmallStep.Halt.ret.injEq] at spec
  obtain ⟨a, d, e⟩ := (geas_equivalence s (Geas.callData pk msg sig extra) g hg fits).2.2.2.1 b
  exact ⟨a.trans spec, d.trans spec, e.trans spec⟩

theorem concrete_world (pr : Bridge.Program) (c : Input) :
    WorldAgreement pr c (Eth.Nested.decision pr c) :=
  world_upstream
    (by rw [Pw.hashes_eq_of_backend Pw.backend]; exact fun _ _ => rfl)
    (by rw [Ve.hashes_eq_of_backend Ve.backend]; exact fun _ _ => rfl) pr c

/-- Warm or cold targets, arbitrary gas request and both buffer ranges,
including memory growth. The conclusion includes status, full returndata,
the actual output copy, account preservation and the child gas refund. -/
theorem concrete_boundary (pr : Bridge.Program) (c : Input) :
    BoundaryAgreement pr c (Eth.Nested.decision pr c) :=
  boundary_upstream
    (by rw [Pw.hashes_eq_of_backend Pw.backend]; exact fun _ _ => rfl)
    (by rw [Ve.hashes_eq_of_backend Ve.backend]; exact fun _ _ => rfl) pr c

theorem geas_boundary_spec (pk msg sig extra : Bytes) (hp : pk.length = 40) (hm : msg.length = 40)
    (hs : sig.length = 6772) (size : 7096 + extra.length < 2^256) :
    BoundaryAgreement .geas (Geas.callData pk msg sig extra)
      (some (Id.run (simulateQ keccakOracle (Spec.verify pk msg sig)))) := by
  rw [← Eth.decision_verify pk msg sig extra hp hm hs size]
  exact concrete_boundary .geas _

theorem solidity_boundary (c : Input) : BoundaryAgreement .solidity c (evmResult c) :=
  concrete_boundary .solidity c

theorem solidity_boundary_spec (pk msg sig : Bytes) (hp : pk.length = 40) (hm : msg.length = 40)
    (hs : sig.length < 2^64) :
    BoundaryAgreement .solidity (Evm.call pk msg sig)
      (some (Id.run (simulateQ keccakOracle (Spec.verify pk msg sig)))) := by
  let c := Evm.call pk msg sig
  have eq := (evm_call_runtime pk msg sig hp hm hs 91194 le_rfl _).mp
    ((evm_runtime c 91194 le_rfl _).mpr rfl)
  have h := solidity_boundary c
  cases hd : evmResult c with
  | none => rw [hd] at eq; contradiction
  | some b =>
    rw [hd, Option.elim_some, SmallStep.Halt.ret.injEq] at eq
    have bits := congrArg word eq
    rw [answer, answer, word_bytes, word_bytes] at bits
    rw [hd] at h
    generalize Id.run _ = ok at bits ⊢
    cases b <;> cases ok <;> first | exact h | contradiction

/-- The concrete hash bindings remove the two upstream hash premises.
This is a theorem about actual caller states before and after STATICCALL. -/
theorem geas_nested (c : Input) : NestedAgreement c (Eth.geasDecision c) :=
  geas_nested_upstream
    (by rw [Pw.hashes_eq_of_backend Pw.backend]; exact fun _ _ => rfl)
    (by rw [Ve.hashes_eq_of_backend Ve.backend]; exact fun _ _ => rfl) c

/-- All three caller models see success and a word equal to `Spec.verify`,
including success with a zero word for an invalid fixed-length signature. -/
theorem geas_nested_spec (pk msg sig extra : Bytes) (hp : pk.length = 40) (hm : msg.length = 40)
    (hs : sig.length = 6772) (size : 7096 + extra.length < 2^256) :
    NestedAgreement (Geas.callData pk msg sig extra)
      (some (Id.run (simulateQ keccakOracle (Spec.verify pk msg sig)))) := by
  rw [← Eth.decision_verify pk msg sig extra hp hm hs size]
  exact geas_nested _

theorem geas_meters (c : Input) : GeasMeters c (Eth.geasDecision c) :=
  (geas_nested c).meters

theorem geas_meters_spec (pk msg sig extra : Bytes) (hp : pk.length = 40) (hm : msg.length = 40)
    (hs : sig.length = 6772) (size : 7096 + extra.length < 2^256) :
    GeasMeters (Geas.callData pk msg sig extra)
      (some (Id.run (simulateQ keccakOracle (Spec.verify pk msg sig)))) :=
  (geas_nested_spec pk msg sig extra hp hm hs size).meters

/-- Execute both nested interpreters on raw bytes at the exact threshold. -/
theorem geas_nested_at_cap (bs : Bytes) (size : bs.length < 2^32) :
    let d := Eth.geasDecision ⟨bs, 0⟩
    let p := Pw.callerAtCap bs
    let v := Ve.callerAtCap bs
    (∃ post, EvmSemantics.EVM.Steps p post ∧ post.pc = p.pc.succ ∧
      post.callStack = [] ∧ post.accountMap = p.accountMap ∧
      1215 ≤ post.gasAvailable ∧ post.gasAvailable ≤ 77767 ∧ Pw.Read d p post) ∧
    ∃ bound, ∀ fuel, bound ≤ fuel → ∃ post,
      EvmYul.EVM.Proof.XStepAt (Ve.callerJumps v) fuel 76652 v post ∧
      EvmYul.EVM.X (fuel+1) (Ve.callerJumps v) v = EvmYul.EVM.X fuel (Ve.callerJumps v) post ∧
      post.pc = v.pc + 1 ∧ (∀ addr, post.accountMap.get? addr = v.accountMap.get? addr) ∧
      1215 ≤ post.gasAvailable.toNat ∧ post.gasAvailable.toNat ≤ 77767 ∧ Ve.Read d v post :=
  (geas_nested ⟨bs, 0⟩).atCap size

section Pins

example (c : Input) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) :
    let exec := SmallStep.Exec (Spec.be 11918 deployedObject) concrete c (SmallStep.start g)
    (Eth.RevertsIn true c g ↔ exec (.revert [])) ∧
    (Pw.RevertsIn true c g ↔ exec (.revert [])) ∧
    (Ve.RevertsIn true c g ↔ exec (.revert [])) ∧
    ∀ out, (Eth.ReturnsDataIn true c g out ↔ exec (.ret out)) ∧
      (Pw.ReturnsDataIn true c g out ↔ exec (.ret out)) ∧
      (Ve.ReturnsDataIn true c g out ↔ exec (.ret out)) :=
  static_runtime c g hg fits

example (pk m sig : Bytes) (hp : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) :
    let b := Id.run (simulateQ keccakOracle (Spec.verify pk m sig))
    (∃ bound : Nat, ∀ fuel, bound ≤ fuel → ∃ f o,
      EvmYul.EVM.Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default
        (Ve.env true (Evm.call pk m sig)) = .ok (.success f o) ∧
      o.size = 32 ∧ word o.data.toList = (if b then 1 else 0)) ∧
    ∀ fuel f o, EvmYul.EVM.Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default
      (Ve.env true (Evm.call pk m sig)) = .ok (.success f o) → o.data.toList = answer b :=
  Ve.callee_spec pk m sig hp hm hs g hg fits

open EthLib.Execution.Evm (MessageRunner runFrame step_decreases) in
example (s : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g) (fits : g < 2^256) :
    let code := Spec.be 15126 Geas.object
    let run := Geas.Exec code concrete c (SmallStep.start g)
    let eth := Eth.start code s c g
    let pw := Pw.initialFor .geas s c g
    let ve := Ve.envFor .geas s c
    (Eth.RevertsFor code s c g ↔ run (.revert [])) ∧
    (EvmSemantics.EVM.Eval pw (.reverted ⟨#[]⟩) ↔ run (.revert [])) ∧
    (Ve.RevertsFor .geas s c g ↔ run (.revert [])) ∧
    (∀ b : Bytes, ((∀ child : MessageRunner .dencun Nat g, ∃ f : Eth.Frame,
      runFrame (EthLib.Execution.Evm.step .dencun) (step_decreases .dencun) g child eth (le_refl g) =
        .ok f ∧ f.running = false ∧ f.error = none ∧ f.output.data.toList = b) ↔ run (.ret b)) ∧
      (EvmSemantics.EVM.Eval pw (.returned ⟨b.toArray⟩) ↔ run (.ret b)) ∧
      ((∃ fuel f, EvmYul.EVM.Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default ve =
        .ok (.success f ⟨b.toArray⟩)) ↔ run (.ret b))) ∧
    ∃ bound, ∀ fuel, bound ≤ fuel → Ve.GeasAt s c g fuel (geasResult c) :=
  geas_equivalence s c g hg fits

-- Pin success, the full return buffer and a native MLOAD in each resumed
-- interpreter. In particular a zero signature verdict is not a failed call.
example (pk msg sig extra : Bytes) (hp : pk.length = 40) (hm : msg.length = 40)
    (hs : sig.length = 6772) (size : 7096 + extra.length < 2^256)
    (p : Pw.Frame) (gw aw io is : EvmSemantics.UInt256) (rest : List EvmSemantics.UInt256)
    (pw : Pw.Poised (Geas.callData pk msg sig extra) gw aw io is (Pw.liftW 0) (Pw.liftW 32) rest p)
    (v : Ve.Frame) (a : Ve.CallArgs) (ve : Ve.Ready (Geas.callData pk msg sig extra) v a)
    (oo : a.outOffset = Ve.liftW 0) (os : a.outSize = Ve.liftW 32) (fits : v.activeWords.toNat * 32 < 2^256) :
    let ok := Id.run (simulateQ keccakOracle (Spec.verify pk msg sig))
    (∃ post, EvmSemantics.EVM.Steps p post ∧ post.stack = Pw.liftW 1 :: rest ∧
      post.returnData.data.toList = answer ok ∧
      (EvmSemantics.MachineState.readWord post.memory 0).toNat = (if ok then 1 else 0) ∧
      post.gasAvailable + 100 ≤ p.gasAvailable ∧ p.gasAvailable ≤ post.gasAvailable + 76652) ∧
    ∃ bound, ∀ fuel, bound ≤ fuel → ∃ post,
      EvmYul.EVM.Proof.XStepAt (Ve.callerJumps v) fuel (Ve.forwarded v + 100) v post ∧
      post.stack = Ve.liftW 1 :: a.rest ∧ post.returnData.data.toList = answer ok ∧
      (post.toMachineState.lookupMemory (Ve.liftW 0)).toNat = (if ok then 1 else 0) ∧
      post.gasAvailable.toNat + 100 ≤ v.gasAvailable.toNat ∧ v.gasAvailable.toNat ≤ post.gasAvailable.toNat + 76652 := by
  obtain ⟨_, powdr, verity⟩ := geas_nested_spec pk msg sig extra hp hm hs size
  obtain ⟨_, post, inv, steps, charge, obs⟩ := powdr pw
  obtain ⟨bound, exec⟩ := verity ve oo os fits
  refine ⟨⟨post, steps, inv.stack, obs.2.2.1, obs.2.2.2, charge⟩, bound, fun fuel hf => ?_⟩
  obtain ⟨f, r, _, gas, result⟩ := exec fuel hf
  exact ⟨f, r.step, r.stack, result.2.2.1, result.2.2.2, gas⟩

end Pins

end Comparison

/-- info: 'Comparison.static_runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.static_runtime

/-- info: 'Comparison.geas_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_equivalence

/-- info: 'Comparison.geas_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_spec

/-- info: 'Comparison.geas_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_nested

/-- info: 'Comparison.geas_nested_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_nested_spec

/-- info: 'Comparison.geas_nested_at_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_nested_at_cap

/-- info: 'Comparison.geas_meters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_meters

/-- info: 'Comparison.geas_meters_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_meters_spec
