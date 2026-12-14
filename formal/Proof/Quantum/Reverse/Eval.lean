module

public import Proof.Quantum.Reverse.Strategy
public import Proof.Quantum.Games.Compare

@[expose] public section

/-!
# The statement's one-user game on a compiled strategy family

The statement's one-user adversary `adversary t` compiled from a family of deterministic trees
`t : PK → Tree` drops to the one-key adversary `oneKeyOf t` (`oneKeyAdversary_adversary`), whose
fixed run at `(σ, s)` is the tree's run with its counts (`joint_oneKeyOf`). So every event of the
winning bit and of the counts `direct` and `sign` of the statement's `Model.forgeryGame` against
the lazily sampled random permutation has the probability of the average over `PermWorld` of its
indicator at the tree's run (`prEvent_forgeryGame_adversary`). When every tree fits `q` direct
calls and `s` signing requests, the in-budget winning probability is exactly the average winning
indicator of the trees' runs (`avg_eq_forgeryGame`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.Reverse

open Model Spec Transfer RpmClassical

/-! ## The compiled adversary with its user dropped -/

/-- The one-user computation of a tree with its user dropped is its one-key computation. -/
theorem Tree.map_simulateQ_adv (t : Tree) :
    (fun r : Fin 1 × Req × Bytes ↦ (r.2.1, r.2.2)) <$> simulateQ toOneKey t.adv = t.oneKey := by
  induction t with
  | done f => simp [Tree.adv, Tree.oneKey]
  | direct i x k ih =>
    simp only [Tree.adv, Tree.oneKey, simulateQ_bind, simulateQ_spec_query, map_bind, ih]
    rfl
  | sign m k ih =>
    simp only [Tree.adv, Tree.oneKey, simulateQ_bind, simulateQ_spec_query, map_bind, ih]
    rfl

/-- The one-key adversary of the compiled one-user adversary is the compiled one-key adversary. -/
theorem oneKeyAdversary_adversary (t : PK → Tree) :
    oneKeyAdversary (adversary t) = oneKeyOf t :=
  funext fun pk ↦ (t pk).map_simulateQ_adv

/-- The fixed run of the compiled adversary: deterministic, the tree's run with its counts. -/
theorem joint_adversary (p : Profile) (σ : Equiv.Perm KeccakState) (s : Seed) (t : PK → Tree) :
    joint p σ s (oneKeyAdversary (adversary t)) =
      pure ((t (permHonest p (σ, s)).pk).run p (σ, s) [],
        (t (permHonest p (σ, s)).pk).directs p (σ, s),
        (t (permHonest p (σ, s)).pk).signs p (σ, s)) := by
  rw [oneKeyAdversary_adversary, joint_oneKeyOf]

/-! ## The statement's one-user game on a compiled tree -/

/-- **Every event of the winning bit and the counts.** The statement's one-user game on the
compiled adversary of `t` returns a winning bit and counts `direct` and `sign` satisfying `P` with
the probability of the average over the world of the indicator of `P` at the tree's fixed run. -/
theorem prEvent_forgeryGame_adversary (p : Profile) (t : PK → Tree) (P : Bool → ℕ → ℕ → Prop) :
    Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) (adversary t))}[
        P r.won (r.counts .direct) (r.counts .sign)] =
      avg fun w : PermWorld ↦ flag (P
        (won (permHonest p w) ((t (permHonest p w).pk).run p w []))
        ((t (permHonest p w).pk).directs p w) ((t (permHonest p w).pk).signs p w)) := by
  classical
  rw [prEvent_forgeryGame, avg_prod]
  refine avg_congr fun σ ↦ avg_congr fun s ↦ ?_
  rw [joint_adversary, prEvent_pure, ← schemeAt_eq]
  by_cases h : P (won (permHonest p (σ,s)) ((t (permHonest p (σ,s)).pk).run p (σ,s) []))
      ((t (permHonest p (σ,s)).pk).directs p (σ,s)) ((t (permHonest p (σ,s)).pk).signs p (σ,s))
  · rw [flag_true h]; simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]; exact h
  · rw [flag_false h]; simp only [ite_eq_right_iff, one_ne_zero, imp_false]; exact h

/-- **The winning probability of the compiled adversary** is the average over the world of the
indicator that the tree's fixed run wins. -/
theorem forgeryGame_won_adversary (p : Profile) (t : PK → Tree) :
    Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) (adversary t))}[r.won = true] =
      avg fun w : PermWorld ↦ flag (wins (permHonest p w) ((t (permHonest p w).pk).run p w [])) := by
  rw [prEvent_forgeryGame_adversary p t fun b _ _ ↦ b = true]
  simp only [won_eq_true]

/-- **Exact in-budget win of a fitting tree.** When every tree fits `q` direct calls and `s`
signing requests, the statement's one-user game on the compiled adversary is won within `q` calls
of `π`/`π⁻¹` and `s` signing requests with exactly the average winning indicator of the trees'
fixed runs. -/
theorem avg_eq_forgeryGame (p : Profile) (t : PK → Tree) {q s : ℕ}
    (hfit : ∀ pk, (t pk).Fits q s) :
    (avg fun w : PermWorld ↦ flag (wins (permHonest p w) ((t (permHonest p w).pk).run p w []))) =
      Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) (adversary t))}[
        r.won = true ∧ r.counts .direct ≤ q ∧ r.counts .sign ≤ s] := by
  rw [prEvent_forgeryGame_adversary p t fun b d c ↦ b = true ∧ d ≤ q ∧ c ≤ s]
  refine avg_congr fun w ↦ congrArg flag (propext ?_)
  rw [won_eq_true]
  exact ⟨fun h ↦ ⟨h, (hfit _).directs_le p w, (hfit _).signs_le p w⟩, fun h ↦ h.1⟩

theorem avg_le_forgeryGame (p : Profile) (t : PK → Tree) {q s : ℕ}
    (hfit : ∀ pk, (t pk).Fits q s) :
    (avg fun w : PermWorld ↦ flag (wins (permHonest p w) ((t (permHonest p w).pk).run p w []))) ≤
      Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) (adversary t))}[
        r.won = true ∧ r.counts .direct ≤ q ∧ r.counts .sign ≤ s] :=
  (avg_eq_forgeryGame p t hfit).le

end leanSphincs.QuantumGame.Reverse

end
