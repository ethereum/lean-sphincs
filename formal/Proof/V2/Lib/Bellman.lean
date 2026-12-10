module

public import Proof.V2.Lib.Expect

@[expose] public section

/-!
# The budget-indexed Bellman bound (BLUEPRINT §6.2, L1; hop H6 of §5.1)

An adaptive game with a step kernel (`Mdp`): at each state the adversary picks an action, which costs
`cost` paid steps and `signs` signatures and moves the state by the kernel `step`. A strategy is a decision
tree over the states it observes (`Strategy`). An adversary that sees only its own view is a special case,
so a bound over all strategies is a bound for it. `Strategy.badProb` is the probability that the run reaches
a bad state.

`badProb_le` is L1: a potential `V s n k` that is at least one on bad states and satisfies the one-step
inequality `E[V(s', n, k)] ≤ V(s, n + cost, k + signs)` at every non-bad state bounds the probability of
reaching a bad state within `n` paid steps and `k` signatures. The second proof takes `V` to be its risk-to-go
(`Proof/V2/Core/Risk.lean`) through the front end's projection (`FrontEnd.badProb_le`, `Proof/V2/Core/Closing.lean`).
-/

open ENNReal

namespace leanSphincs.V2

/-- An adaptive game: states, actions, a step kernel, the paid steps and signatures of each action, and the bad
states. -/
structure Mdp where
  St : Type
  Act : Type
  step : St → Act → PMF St
  cost : Act → ℕ
  signs : Act → ℕ
  bad : St → Prop

namespace Mdp

variable (M : Mdp)

/-- An adaptive strategy: stop, or take an action and continue as a function of the new state. -/
inductive Strategy : Type
  | stop : Strategy
  | move (a : M.Act) (next : M.St → Strategy) : Strategy

variable {M}

/-- A strategy within `n` paid steps and `k` signatures, on every path. -/
def Strategy.Within : M.Strategy → ℕ → ℕ → Prop
  | .stop, _, _ => True
  | .move a next, n, k => M.cost a ≤ n ∧ M.signs a ≤ k ∧ ∀ s, (next s).Within (n - M.cost a) (k - M.signs a)

open Classical in
/-- The probability that the run of a strategy from a state reaches a bad state (bad states absorb). -/
noncomputable def Strategy.badProb : M.Strategy → M.St → ℝ≥0∞
  | .stop, s => if M.bad s then 1 else 0
  | .move a next, s => if M.bad s then 1 else expect (M.step s a) fun s' => (next s').badProb s'

/-- **L1** (BLUEPRINT §6.2; H6 of §5.1). A supersolution of the one-step inequality bounds the probability of
reaching a bad state. -/
theorem badProb_le (V : M.St → ℕ → ℕ → ℝ≥0∞) (hbad : ∀ s n k, M.bad s → 1 ≤ V s n k)
    (hstep : ∀ s a n k, ¬ M.bad s →
      expect (M.step s a) (fun s' => V s' n k) ≤ V s (n + M.cost a) (k + M.signs a)) :
    ∀ (σ : M.Strategy) (s : M.St) (n k : ℕ), σ.Within n k → σ.badProb s ≤ V s n k := by
  intro σ
  induction σ with
  | stop =>
      intro s n k _
      unfold Strategy.badProb
      split_ifs with h
      · exact hbad s n k h
      · exact zero_le
  | move a next ih =>
      intro s n k hw
      obtain ⟨hc, hs, hnext⟩ := hw
      unfold Strategy.badProb
      split_ifs with h
      · exact hbad s n k h
      · calc expect (M.step s a) (fun s' => (next s').badProb s')
            ≤ expect (M.step s a) (fun s' => V s' (n - M.cost a) (k - M.signs a)) :=
              expect_mono _ fun s' => ih s' s' _ _ (hnext s')
          _ ≤ V s (n - M.cost a + M.cost a) (k - M.signs a + M.signs a) := hstep s a _ _ h
          _ = V s n k := by rw [Nat.sub_add_cancel hc, Nat.sub_add_cancel hs]

end Mdp

end leanSphincs.V2
