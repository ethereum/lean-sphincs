import Comparison.GeasCallers
import Comparison.GeasVeNested
import Comparison.GeasReadback

namespace Comparison
open leanSphincs leanSphincs.Evm Spec

/-- Net debit of the warm STATICCALL alone, after unused gas is returned. -/
def WarmDebit (pre post : Nat) : Prop := post + 100 ≤ pre ∧ pre ≤ post + 76652

def geasHalt (d : Option Bool) : SmallStep.Halt :=
  d.elim (.revert []) (fun b => .ret (answer b))

namespace Eth.Harness
open Nested

def NestedRead (c : Input) (d : Option Bool) : Prop :=
  ∀ {gw aw io is : Wd} {rest : List Wd} {e : Frame},
    PoisedFor .geas c gw aw io is 0 32 rest e → 32 ≤ e.memory.size →
    gw.toNat = e.gas → 77867 ≤ e.gas →
    ∃ child post, Invocation .geas c gw aw io is 0 32 rest e child post ∧
      Probe.Trace e [0xfa] post ∧ post.pc = e.pc + 1 ∧ WarmDebit e.gas post.gas ∧ Read d e post

theorem nested_read (c : Input) : NestedRead c (geasDecision c) := by
  intro gw aw io is rest e ready allocated requested gas
  obtain ⟨child, post, inv, trace, _, _, pc, result, left, exactGas, upper⟩ :=
    warm_trace ready allocated requested gas
  change e.gas + 23 - (post.gas - 13) ≤ 76688 at upper
  exact ⟨child, post, inv, trace, pc, ⟨by omega, by omega⟩, readback result⟩

end Eth.Harness

namespace Pw
open EvmSemantics (UInt256)

def NestedRead (c : Input) (d : Option Bool) : Prop :=
  ∀ {gw aw io is : UInt256} {rest : List UInt256} {e : Frame},
    Poised c gw aw io is (liftW 0) (liftW 32) rest e →
    ∃ child post, Invocation c gw aw io is (liftW 0) (liftW 32) rest e (geasHalt d) child post ∧
      EvmSemantics.EVM.Steps e post ∧ WarmDebit e.gasAvailable post.gasAvailable ∧ Read d e post

theorem nested_read {c : Input} {d : Option Bool} (run : Geas.Done hashes c 0 [] zero (geasHalt d) 76378) :
    NestedRead c d := by
  intro gw aw io is rest e ready
  obtain ⟨child, post, inv⟩ := geas_staticcall ready run
  have gas := inv.gas
  have spent := inv.spent
  refine ⟨child, post, inv, inv.steps, ⟨by omega, by omega⟩, readback (rest := rest) ?_ ?_ ?_⟩
  · rw [inv.stack]; cases d <;> rfl
  · rw [inv.data]; cases d <;> simp [payload, geasHalt]
  · rw [inv.data]; exact inv.memory

end Pw

namespace Ve

def NestedRead (c : Input) (d : Option Bool) : Prop :=
  ∀ {e : Frame} {a : CallArgs}, Ready c e a → a.outOffset = liftW 0 → a.outSize = liftW 32 →
    e.activeWords.toNat * 32 < 2^256 →
    ∃ bound, ∀ fuel, bound ≤ fuel → ∃ post, Resumed e a (geasHalt d) fuel post ∧
      Nested.Accounting e a (geasHalt d) fuel post ∧
      WarmDebit e.gasAvailable.toNat post.gasAvailable.toNat ∧ Read d e post

theorem nested_read {c : Input} {d : Option Bool} (run : Geas.Done hashes c 0 [] zero (geasHalt d) 76378) :
    NestedRead c d := by
  intro e a ready oo os fits
  obtain ⟨bound, exec⟩ := Nested.execute run ready
  refine ⟨bound, fun fuel hf => ?_⟩
  obtain ⟨post, r, accounting⟩ := exec fuel hf
  have gas := ready.gas
  obtain ⟨lo, hi⟩ := r.gas
  refine ⟨post, r, accounting, ⟨by omega, by omega⟩, readback (rest := a.rest) ?_ ?_ ?_ ?_ ?_⟩
  · rw [r.stack]; cases d <;> rfl
  · rw [r.data]; cases d <;> simp [output, geasHalt]
  · rw [r.memory, oo, os]; rfl
  · have allocated := ready.allocatedOut
    rw [Allocated, oo, os] at allocated
    change 32 = 0 ∨ 0 + 32 ≤ 32 * e.activeWords.toNat at allocated
    rw [r.active]; omega
  · rw [r.active]; exact fits

end Ve

/-- The same `d` specifies all three caller states. Each model executes its own
call and receives its own refund; no cross-model equality of state is assumed. -/
def NestedAgreement (c : Input) (d : Option Bool) : Prop :=
  Eth.Harness.NestedRead c d ∧ Pw.NestedRead c d ∧ Ve.NestedRead c d

private theorem nested_of_result (c : Input) (pw : Geas.resultFor Pw.hashes c = geasResult c)
    (ve : Geas.resultFor Ve.hashes c = geasResult c) : NestedAgreement c (Eth.geasDecision c) := by
  have run {H : Hashes Id} (eq : Geas.resultFor H c = geasResult c) :
      Geas.Done H c 0 [] zero (geasHalt (Eth.geasDecision c)) 76378 := by
    rw [geasHalt, ← Eth.decision_eq, ← eq]
    exact Geas.run _ _
  exact ⟨Eth.Harness.nested_read c, Pw.nested_read (run pw), Ve.nested_read (run ve)⟩

/-- For an early false return or empty revert the caller agreement does not
require even a partial specification of powdr's or Verity's Keccak. -/
theorem geas_nested_early (c : Input) (early : Geas.dispatch c ≠ some true) :
    NestedAgreement c (Geas.dispatch c) := by
  have h := nested_of_result c (Geas.result_early _ _ early) (Geas.result_early _ _ early)
  have eq : Eth.geasDecision c = Geas.dispatch c := by
    unfold Eth.geasDecision
    rcases hd : Geas.dispatch c with _ | (_ | _) <;> first | rfl | exact (early hd).elim
  rw [eq] at h
  exact h

theorem geas_nested_upstream (pw : VerifierHashes Pw.hashes concrete) (ve : VerifierHashes Ve.hashes concrete)
    (c : Input) : NestedAgreement c (Eth.geasDecision c) :=
  nested_of_result c (Geas.result_eq pw c) (Geas.result_eq ve c)

/-- Concrete caller states, including their stack, memory, account maps, code
and 77,867 gas. No assumption about any interpreter's initial state remains.
The 32-bit shape bound is for EvmYul's host-sized byte-array padding. -/
theorem NestedAgreement.atCap {bs : Bytes} {d : Option Bool} (h : NestedAgreement ⟨bs, 0⟩ d)
    (size : bs.length < 2^32) :
    let p := Pw.callerAtCap bs
    let v := Ve.callerAtCap bs
    (∃ post, EvmSemantics.EVM.Steps p post ∧ post.pc = p.pc.succ ∧
      post.callStack = [] ∧ post.accountMap = p.accountMap ∧
      1215 ≤ post.gasAvailable ∧ post.gasAvailable ≤ 77767 ∧ Pw.Read d p post) ∧
    ∃ bound, ∀ fuel, bound ≤ fuel → ∃ post,
      EvmYul.EVM.Proof.XStepAt (Ve.callerJumps v) fuel 76652 v post ∧
      EvmYul.EVM.X (fuel+1) (Ve.callerJumps v) v = EvmYul.EVM.X fuel (Ve.callerJumps v) post ∧
      post.pc = v.pc + 1 ∧ (∀ addr, post.accountMap.get? addr = v.accountMap.get? addr) ∧
      1215 ≤ post.gasAvailable.toNat ∧ post.gasAvailable.toNat ≤ 77767 ∧ Ve.Read d v post := by
  obtain ⟨_, pw, ve⟩ := h
  obtain ⟨_, post, inv, steps, debit, read⟩ := pw (Pw.callerAtCap_ready bs size)
  have paid : post.gasAvailable + 100 ≤ 77867 ∧ 77867 ≤ post.gasAvailable + 76652 := debit
  refine ⟨⟨post, steps, inv.pc, inv.calls, inv.accounts, by omega, by omega, read⟩, ?_⟩
  obtain ⟨ready, fits⟩ := Ve.callerAtCap_ready bs size
  obtain ⟨bound, exec⟩ := ve ready rfl rfl fits
  refine ⟨bound, fun fuel hf => ?_⟩
  obtain ⟨f, r, _, _, obs⟩ := exec fuel hf
  have g : (Ve.callerAtCap bs).gasAvailable.toNat = 77867 := rfl
  have step := r.step
  have gas := r.gas
  rw [Ve.forwarded, g, show EvmYul.EVM.L (77867 - 100) + 100 = 76652 by decide] at step
  rw [g] at gas
  exact ⟨f, step, r.continuation, r.pc, r.accounts, gas.1, gas.2, obs⟩

end Comparison

/-- info: 'Comparison.geas_nested_upstream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_nested_upstream

/-- info: 'Comparison.geas_nested_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_nested_early
