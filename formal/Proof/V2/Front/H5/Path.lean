module

public import Proof.V2.Front.Strategy

@[expose] public section

/-!
# H5, the pathwise reduction (P1A Theorem 5.1, step 0)

`eagerReach E ω σ s` is an expectation over the answer laws of the eager world at the sample `ω`; on both sides of
H5 the laws are the same. So H5 follows from a statement about single paths: every path of the run that reaches a
won state passes a state whose ghost is bad.

- `Reached ω σ0 s0 σ s`: the run of `σ0` from `s0` at `ω` reaches the continuation `σ` at the state `s`, every
  answer lying in the support of its law (moves that do not take effect leave the state unchanged, as in
  `eagerReach`).
- `PathGood s`: no ghost of the path to `s` is bad: neither the ghosts before its steps (`World.trail`) nor the
  current one.
- `eagerReach_le_of_path`: if no reached state is won along a good path, the probability of a win is at most the
  probability of a bad ghost.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## Reached states -/

/-- The run of the strategy `σ0` from `s0` at the sample `ω` reaches the continuation `σ` at the state `s`: every
live move extends the state by an answer in the support of its law (P1A Theorem 5.1, step 0: the paths of
`eagerReach`). -/
inductive Reached (ω : Sample) (σ0 : game.Strategy) (s0 : World) : game.Strategy → World → Prop
  | start : Reached ω σ0 s0 σ0 s0
  | live {a : Act} {next : World → game.Strategy} {s : World} :
      Reached ω σ0 s0 (.move a next) s → s.Live a → ∀ ans ∈ (s.ansAt ω a).support,
        Reached ω σ0 s0 (next (s.extend a ω ans)) (s.extend a ω ans)
  | dead {a : Act} {next : World → game.Strategy} {s : World} :
      Reached ω σ0 s0 (.move a next) s → ¬ s.Live a → Reached ω σ0 s0 (next s) s

/-- A state reached from the initial state is the replay of its history at the sample, and the history has
nonzero likelihood (every step took effect, with an answer in the support of its law). -/
theorem Reached.run {ω : Sample} {σ0 : game.Strategy} {σ : game.Strategy} {s : World}
    (h : Reached ω σ0 World.init σ s) : replay ω s.hist = s ∧ lik ω s.hist ≠ 0 := by
  induction h with
  | start => exact ⟨rfl, by simp [lik, runFrom, World.init]⟩
  | @live a next s _ hL ans hans ih =>
      obtain ⟨h1, h2⟩ := ih
      have e := runFrom_append_single ω World.init s.hist ⟨a, ans⟩
      have hh : (s.extend a ω ans).hist = s.hist ++ [⟨a, ans⟩] := rfl
      refine ⟨?_, ?_⟩
      · rw [hh, replay, e]
        change (replay ω s.hist).extend a ω ans = _
        rw [h1]
      · rw [hh, lik, e]
        change lik ω s.hist * (if (replay ω s.hist).Live a then (replay ω s.hist).ansAt ω a ans else 0) ≠ 0
        rw [h1]
        simp only [hL, ↓reduceIte]
        exact mul_ne_zero h2 ((PMF.mem_support_iff _ _).1 hans)
  | dead _ _ ih => exact ih

/-- No ghost on the path to `s` is bad: the ghosts before its steps and the current ghost. -/
def PathGood (s : World) : Prop := (∀ g ∈ s.trail, ¬ g.IsBad) ∧ ¬ s.ghost.IsBad

/-! ## The reduction to paths -/

/-- The pathwise reduction, from any reached state with a good trail. -/
theorem eagerReach_le_of_path_aux (E : World → Prop) (ω : Sample) (σ0 : game.Strategy) (s0 : World)
    (hpath : ∀ σ s, Reached ω σ0 s0 σ s → E s → ¬ PathGood s) :
    ∀ (σ : game.Strategy) (s : World), Reached ω σ0 s0 σ s → (∀ g ∈ s.trail, ¬ g.IsBad) →
      eagerReach E ω σ s ≤ eagerReach (fun s => s.ghost.IsBad) ω σ s := by
  intro σ
  induction σ with
  | stop =>
      intro s hr ht
      unfold eagerReach
      by_cases hE : E s
      · have hb : s.ghost.IsBad := by
          by_contra hb
          exact hpath _ s hr hE ⟨ht, hb⟩
        simp [hE, hb]
      · simp [hE]
  | move a next ih =>
      intro s hr ht
      by_cases hb : s.ghost.IsBad
      · have h1 : eagerReach (fun s => s.ghost.IsBad) ω (.move a next) s = 1 := by
          unfold eagerReach; simp [hb]
        rw [h1]
        exact eagerReach_le_one _ _ _ _
      by_cases hE : E s
      · exact absurd ⟨ht, hb⟩ (hpath _ s hr hE)
      unfold eagerReach
      simp only [hE, hb, ite_false]
      by_cases hL : s.Live a
      · simp only [hL, ite_true]
        refine expect_mono_support _ fun ans hans => ih _ _ (Reached.live hr hL ans hans) ?_
        intro g hg
        simp only [World.extend, List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact ht g hg
        · exact hb
      · simp only [hL, ite_false]
        exact ih _ _ (Reached.dead hr hL) ht

/-- **The pathwise reduction** (P1A Theorem 5.1, step 0): if every reached state in `E` ends a path with a bad
ghost, the eager probability of reaching `E` is at most that of reaching a bad ghost. -/
theorem eagerReach_le_of_path (E : World → Prop) (ω : Sample) (σ0 : game.Strategy) (s0 : World)
    (h0 : ∀ g ∈ s0.trail, ¬ g.IsBad) (hpath : ∀ σ s, Reached ω σ0 s0 σ s → E s → ¬ PathGood s) :
    eagerReach E ω σ0 s0 ≤ eagerReach (fun s => s.ghost.IsBad) ω σ0 s0 :=
  eagerReach_le_of_path_aux E ω σ0 s0 hpath σ0 s0 Reached.start h0

end H5

end leanSphincs.V2
