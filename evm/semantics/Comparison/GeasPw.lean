module

public import Comparison.Geas
public import Comparison.RejectPowdr
public import VerifierPowdr.Extra

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics.EVM (Eval)

def GeasReturns (static : Bool) (c : Input) (g : Nat) (out : Bytes) : Prop :=
  Eval (initialFor .geas static c g) (.returned ⟨out.toArray⟩)

def GeasReverts (static : Bool) (c : Input) (g : Nat) : Prop :=
  Eval (initialFor .geas static c g) (.reverted ⟨#[]⟩)

theorem geas_rules : GeasRules (modelFor .geas) Reverted :=
  ⟨soundFor .geas, extra_normal, revertFor .geas⟩

/-- In both call modes powdr evaluates the deployed Geas code to exactly the
bytes of the local return, or to an empty revert. -/
theorem geas_observes (static : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g)
    (out : SmallStep.Halt) (run : Geas.Done hashes c 0 [] zero out 76378) :
    Matches (GeasReturns static c g) (GeasReverts static c g) out := by
  have paid : 76378 + memCost Geas.limit ≤ g := hg
  have result := geas_simulate geas_rules run (init_rep static paid)
  cases out with
  | ret b =>
    have ret : GeasReturns static c g b := complete result rfl
    refine ⟨iff_of_false (fun rev => nomatch deterministic ret rev) (by simp), fun d => ?_⟩
    rw [SmallStep.Halt.ret.injEq]
    exact ⟨fun h => returned_unique ret h, fun h => h ▸ ret⟩
  | revert b =>
    obtain ⟨rfl, h⟩ := result
    have rev : GeasReverts static c g := halts h rfl
    exact ⟨iff_of_true rev rfl, fun _ => iff_of_false (fun ret => nomatch deterministic ret rev) (by simp)⟩

end Comparison.Pw

/-- info: 'Comparison.Pw.geas_observes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Pw.geas_observes
