import Comparison.VeBoundary

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256)

namespace Nested

variable {c : Input} {out : SmallStep.Halt} {e : Frame} {a : CallArgs}

/-- The message result and exact refund for the same caller iteration. `fuel` is
passed to `step`; `step` calls `call`, which calls `Θ` with two fewer units. -/
def Accounting (e : Frame) (a : CallArgs) (out : SmallStep.Halt) (fuel : Nat) (post : Frame) : Prop :=
  ∃ gas : UInt256, message (fuel-2) e a = .ok (e.createdAccounts, returnedMap e a out, gas,
      e.substate.addAccessedAccount a.addr, succeeded out, ⟨(output out).toArray⟩) ∧
    forwarded e - 76552 ≤ gas.toNat ∧ gas.toNat ≤ forwarded e ∧
    post.gasAvailable.toNat = e.gasAvailable.toNat - (forwarded e + 100) + gas.toNat

/-- The warm, preallocated all-gas probe is the corresponding instance of the
general STATICCALL transition. -/
theorem execute (run : Geas.Done hashes c 0 [] zero out 76378) (r : Ready c e a) :
    ∃ bound, ∀ fuel, bound ≤ fuel → ∃ post,
      Resumed e a out fuel post ∧ Accounting e a out fuel post := by
  obtain ⟨n, hn⟩ := message_exec run r
  refine ⟨n+2, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ fuel by omega)
  obtain ⟨gas, h, lo, hi⟩ := hn k (by omega)
  have msg : reply k e a e.gasAvailable = .ok (e.createdAccounts, returnedMap e a out, gas,
      e.substate.addAccessedAccount a.addr, succeeded out, ⟨(output out).toArray⟩) := by
    rw [reply, ite_eq_left r.depth, r.grant]; exact h
  obtain ⟨post, s⟩ := resume r.poised msg (hi.trans r.grant.ge)
  have step := s.step
  have refund := s.gas
  rw [r.fee] at step
  rw [r.growth, Nat.sub_zero, r.fee] at refund
  refine ⟨post, ⟨step, s.continuation, s.stack, s.pc, s.env, s.active.trans r.active, s.output,
    ?_, ?_, ?_, ?_, s.created, s.substate⟩, gas, h, lo, hi, refund⟩
  · rw [s.output]; exact s.memory
  · have := r.forward
    omega
  · intro addr; rw [s.accounts, returnedMap_lookup]
  · intro rev; rw [s.accounts, returnedMap, rev]; rfl

end Nested

/-- EvmYul fetches STATICCALL, checks and charges it, executes the pinned child, then
resumes the caller with the child's status, output copy and remaining gas. -/
theorem geas_staticcall {c : Input} {out : SmallStep.Halt}
    (run : Geas.Done hashes c 0 [] zero out 76378) : Staticcall c out := by
  intro e a r
  obtain ⟨n, hn⟩ := Nested.execute run r
  refine ⟨n, fun fuel hf => ?_⟩
  obtain ⟨post, h, _⟩ := hn fuel hf
  exact ⟨post, h⟩

end Comparison.Ve

/-- info: 'Comparison.Ve.geas_staticcall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.geas_staticcall
