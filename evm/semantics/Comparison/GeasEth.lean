module

public import Comparison.Geas
public import Comparison.GeasEthStep
public import Comparison.RejectEthRun

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge

/-- The actual Dencun frame returns `out` without error, for every child runner. -/
def GeasReturns (static : Bool) (c : Input) (g : Nat) (out : Bytes) : Prop :=
  ReturnsFor Geas.deployed static c g out

/-- The actual Dencun frame halts with the revert error and empty output. -/
def GeasReverts (static : Bool) (c : Input) (g : Nat) : Prop :=
  RevertsFor Geas.deployed static c g

theorem geas_rules : GeasRules (modelFor .geas) (Reverted 0) where
  base := soundFor .geas
  extra := geas_extra
  revert := by
    intro c cap pc g xs m e loc rep
    exact revert (pr := .geas) loc ((soundFor .geas).weaken (Nat.zero_le g) rep)

/-- At the Geas gas bound, `runFrame` has exactly the return or empty revert of the
local execution with EthLib's Keccak, in ordinary or static mode. -/
theorem geas_observes (static : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g)
    (out : SmallStep.Halt) (run : Geas.Done hashes c 0 [] zero out 76378) :
    Matches (GeasReturns static c g) (GeasReverts static c g) out := by
  have paid : 76378 + memCost Geas.limit ≤ g := hg
  have sim := geas_simulate geas_rules run ((start_for .geas static c g).rep paid)
  cases out with
  | ret bytes =>
    change Executes (modelFor .geas) bytes _ at sim
    have ok : GeasReturns static c g bytes := fun child => complete sim child (le_refl g)
    refine ⟨iff_of_false (fun h => RevertsFor.not_returns h _ ok) (by simp), fun b => ?_⟩
    exact ⟨fun h => congrArg SmallStep.Halt.ret (unique ok h), fun h => by cases h; exact ok⟩
  | revert bytes =>
    change bytes = [] ∧ Halts (modelFor .geas) (Reverted 0) _ at sim
    obtain ⟨rfl, halted⟩ := sim
    have rev : GeasReverts static c g := by
      intro child
      obtain ⟨f, h, stop, err, empty, _⟩ := complete_revert halted child (le_refl g)
      exact ⟨f, h, stop, err, empty⟩
    exact ⟨iff_of_true rev rfl, fun b => iff_of_false (RevertsFor.not_returns rev b) (by simp)⟩

end Comparison.Eth

/-- info: 'Comparison.Eth.geas_observes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.geas_observes
