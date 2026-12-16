import Comparison.GeasPwMeter
import Comparison.GeasVeMeter

namespace Comparison
open leanSphincs leanSphincs.Evm Spec

/-- Both claims start at the first GAS, not a preconfigured STATICCALL.
The measurements retain the actual frames at the call, resumption, second
reading and subtraction. The recursion bound is independent of EVM gas. -/
def GeasMeters (c : Input) (d : Option Bool) : Prop :=
  (∀ {cd aw cont rest e}, Pw.Probe.Entry c cd aw cont rest e →
    ∃ call child resumed sample last, Pw.Probe.Measurement c d cd aw cont rest e call child resumed sample last) ∧
  (∀ {cd aw cont rest e}, Ve.Probe.Entry c cd aw cont rest e →
    ∃ bound, ∀ rem, bound ≤ rem → ∃ call resumed sample last refund,
      Ve.Probe.Measurement d cd aw cont rest rem e call resumed sample last refund)

theorem NestedAgreement.meters {c : Input} {d : Option Bool} (h : NestedAgreement c d) : GeasMeters c d :=
  ⟨fun p => Pw.Probe.used h.2.1 p, fun p => Ve.Probe.used h.2.2 p⟩

theorem geas_meters_upstream (pw : VerifierHashes Pw.hashes concrete) (ve : VerifierHashes Ve.hashes concrete)
    (c : Input) : GeasMeters c (Eth.geasDecision c) :=
  (geas_nested_upstream pw ve c).meters

theorem geas_meters_early (c : Input) (early : Geas.dispatch c ≠ some true) :
    GeasMeters c (Geas.dispatch c) := (geas_nested_early c early).meters

-- Check the exact final stack and the gross and net debits independently of
-- the summary fields, at arbitrary caller PCs and with arbitrary stack tails.
example {c : Input} {d : Option Bool} (h : GeasMeters c d) (cd aw cont : Wd) (rest : List Wd)
    (e : Pw.Frame) (p : Pw.Probe.Entry c cd aw cont rest e) :
    ∃ (call child last : Pw.Frame) (used first : Wd), EvmSemantics.EVM.Steps e last ∧ last.pc.toNat = e.pc.toNat + 17 ∧
      last.stack = (used :: first :: cont :: (if d = some true then 1 else 0) :: rest).map Pw.liftW ∧
      first.toNat = e.gasAvailable - 2 ∧ used.toNat = first.toNat - (last.gasAvailable + 6) ∧
      used.toNat ≤ 76688 ∧ e.gasAvailable = last.gasAvailable + used.toNat + 8 ∧
      EvmSemantics.EVM.Steps e call ∧ EvmSemantics.EVM.Steps call child ∧
      used.toNat = 136 + (Pw.grant call - child.gasAvailable) := by
  obtain ⟨call, child, resumed, sample, last, m⟩ := h.1 p
  have paid := m.meter
  refine ⟨call, child, last, _, _, m.steps, m.pc, m.stack, paid.first_eq, ?_, paid.bound,
    paid.total, m.prefixRun, .trans m.invocation.step m.invocation.run, paid.exactCost⟩
  rw [paid.sub, paid.second_eq]

example {c : Input} {d : Option Bool} (h : GeasMeters c d) (cd aw cont : Wd) (rest : List Wd)
    (e : Ve.Frame) (p : Ve.Probe.Entry c cd aw cont rest e) :
    ∃ bound, ∀ rem, bound ≤ rem → ∃ last tr, ∃ used first : Wd,
      EvmYul.EVM.Proof.XRuns (Ve.callerJumps e) (rem+17) e tr rem last ∧ tr.length = 17 ∧
      last.pc.toNat = e.pc.toNat + 17 ∧
      last.stack = (used :: first :: cont :: (if d = some true then 1 else 0) :: rest).map Ve.liftW ∧
      first.toNat = e.gasAvailable.toNat - 2 ∧ used.toNat = first.toNat - (last.gasAvailable.toNat + 6) ∧
      used.toNat ≤ 76688 ∧ e.gasAvailable.toNat = last.gasAvailable.toNat + used.toNat + 8 ∧
      ∃ call after sample refund, Ve.Probe.Measurement d cd aw cont rest rem e call after sample last refund ∧
        used.toNat = 136 + (Ve.forwarded call - refund.toNat) := by
  obtain ⟨bound, run⟩ := h.2 p
  refine ⟨bound, fun rem hr => ?_⟩
  obtain ⟨call, resumed, sample, last, refund, m⟩ := run rem hr
  obtain ⟨tr, steps, length⟩ := m.steps
  have paid := m.meter
  refine ⟨last, tr, _, _, steps, length, m.pc, m.stack, paid.first_eq, ?_, paid.bound, paid.total,
    call, resumed, sample, refund, m, paid.exactCost⟩
  rw [paid.sub, paid.second_eq]

end Comparison

/-- info: 'Comparison.geas_meters_upstream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_meters_upstream

/-- info: 'Comparison.geas_meters_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_meters_early
