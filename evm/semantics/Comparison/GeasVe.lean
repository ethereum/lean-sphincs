import Comparison.Geas
import Comparison.RejectVerity
import VerifierVerity.Extra

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul.EVM (Ξ)

/-- A successful Geas call at some recursion bound. -/
def GeasReturns (static : Bool) (c : Input) (g : Nat) (out : Bytes) : Prop :=
  ReturnsDataFor .geas static c g out

/-- Every sufficiently large bound gives an empty revert, and none gives success. -/
def GeasReverts (static : Bool) (c : Input) (g : Nat) : Prop :=
  RevertsFor .geas static c g

/-- The observation at one particular recursion bound, separate from EVM gas. -/
def GeasAt (static : Bool) (c : Input) (g fuel : Nat) (out : SmallStep.Halt) : Prop :=
  let result := Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default (envFor .geas static c)
  match out with
  | .ret b => ∃ f, result = .ok (.success f ⟨b.toArray⟩)
  | .revert b => ∃ g', result = .ok (.revert g' ⟨b.toArray⟩)

private theorem geas_results (static : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g)
    (fits : g < 2^256) (out : SmallStep.Halt) (run : Geas.Done hashes c 0 [] zero out 76378) :
    Matches (GeasReturns static c g) (GeasReverts static c g) out ∧
      ∃ bound, ∀ fuel, bound ≤ fuel → GeasAt static c g fuel out := by
  have rules : GeasRules (modelFor .geas) (Reverted .geas) := ⟨soundFor .geas, extra, revert⟩
  have init := init_rep (prog := .geas) (c := c) (cap := Geas.limit) (credit := 76378)
    static (by decide) fits hg
  cases out with
  | ret b =>
    obtain ⟨eventual, unique⟩ := of_execution (geas_simulate rules run init)
    refine ⟨⟨iff_of_false (fun r => RevertsFor.not_returns r b ((unique b).mpr rfl))
      (by simp), ?_⟩, eventual⟩
    intro other
    exact (unique other).trans (by simp [eq_comm])
  | revert b =>
    obtain ⟨rfl, halt⟩ := geas_simulate rules run init
    have r := of_rejection halt
    exact ⟨⟨iff_of_true r rfl, fun other => iff_of_false (r.not_returns other) (by simp)⟩, r.1⟩

theorem geas_observes (static : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g)
    (fits : g < 2^256) (out : SmallStep.Halt) (run : Geas.Done hashes c 0 [] zero out 76378) :
    Matches (GeasReturns static c g) (GeasReverts static c g) out :=
  (geas_results static c g hg fits out run).1

theorem geas_eventual (static : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g)
    (fits : g < 2^256) (out : SmallStep.Halt) (run : Geas.Done hashes c 0 [] zero out 76378) :
    ∃ bound, ∀ fuel, bound ≤ fuel → GeasAt static c g fuel out :=
  (geas_results static c g hg fits out run).2

end Comparison.Ve

/-- info: 'Comparison.Ve.geas_observes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.geas_observes

/-- info: 'Comparison.Ve.geas_eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.geas_eventual
