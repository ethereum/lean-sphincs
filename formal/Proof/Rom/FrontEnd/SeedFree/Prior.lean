module

public import Proof.Rom.FrontEnd.SeedFree.Sim

@[expose] public section

/-!
# The seed-free game averages its hidden-row run over the prior

`seedFree_eq_expect`: the seed-free game's win probability is the average over `prior` of the capped hidden-row
run's (`HiddenBridge.evalDist_seedFree_completion`, an equality in distribution; the completion of the known
coordinates is `tableExtending` of a uniform table). With the per-sample bound `hiddenRun_win_le` this gives
`seedFree_le_eagerWin_of_noRepeat`.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.Rom

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

namespace SeedFree

omit [Params] in
/-- A uniform sample has the uniform law, whatever the sampler and the `Fintype` instance of `unif`. -/
theorem prEvent_uniformSample_unif_of (α : Type) (samp : SampleableType α) (inst : Fintype α) [Nonempty α]
    (a : α) : Pr{let x ← (@uniformSample α samp : ProbComp α)}[x = a] = @unif α inst _ a := by
  rw [@SampleableType.prEvent_uniformSample_eq_singleton α samp inst a]
  rfl

/-- The completion of the known coordinates, as a weighted sum over uniform fresh tables. -/
theorem tsum_completion (known : HiddenReveal.Knowledge Coordinate) (inst : Fintype HiddenGraph.Table)
    (F : HiddenGraph.Table → ℝ≥0∞) :
    ∑' t, Pr{let x ← HiddenReveal.completion known}[x = t] * F t =
      ∑' fresh, @unif HiddenGraph.Table inst _ fresh * F (tableExtending known fresh) := by
  unfold HiddenReveal.completion
  rw [map_eq_bind_pure_comp, OracleComp.tsum_prEvent_bind_mul]
  refine tsum_congr fun fresh => ?_
  rw [Function.comp_apply, OracleComp.tsum_prEvent_pure_mul]
  exact congrArg (· * F (tableExtending known fresh)) (prEvent_uniformSample_unif_of _ _ _ _)

/-- **The seed-free game as an average over the prior** (`HiddenBridge.evalDist_seedFree_completion`): the seed-free
game's win probability is the average over `prior` of the hidden-row run's at the sample. -/
theorem seedFree_eq_expect (adversary : Adversary) (q : ℕ) :
    Pr{let x ← Reduce.seedFreeExperiment adversary q}[Reduce.Win x] =
      expect prior fun ω =>
        Pr{let x ← hiddenRun adversary q ω.keyOutput ω.fixed ω.highs ω.remaining ω.outside ω.table}[Reduce.Win x] := by
  rw [(evalDist_seedFree_completion adversary q).prEvent_eq]
  simp only [OracleComp.prEvent_bind_eq_tsum]
  simp only [prior, expect_bind, expect_map]
  unfold expect
  refine tsum_congr fun keyOutput => congrArg₂ (· * ·) (prEvent_uniformSample_unif_of _ _ _ _) ?_
  refine tsum_congr fun fixed => congrArg₂ (· * ·) (prEvent_uniformSample_unif_of _ _ _ _) ?_
  refine tsum_congr fun highs => congrArg₂ (· * ·) (prEvent_uniformSample_unif_of _ _ _ _) ?_
  refine tsum_congr fun remaining => congrArg₂ (· * ·) (prEvent_uniformSample_unif_of _ _ _ _) ?_
  refine tsum_congr fun outside => congrArg₂ (· * ·) (prEvent_uniformSample_unif_of _ _ _ _) ?_
  exact tsum_completion _ _ _

/-- **The seed-free game is bounded by the eager world's run of the adversary's strategy**, for an adversary that
never repeats a signing query. -/
theorem seedFree_le_eagerWin_of_noRepeat (adversary : Adversary) (q : ℕ) (hnr : adversary.NoRepeat) :
    Pr{let x ← Reduce.seedFreeExperiment adversary q}[Reduce.Win x] ≤
      expect prior fun ω => eagerReach Won ω (toStrat adversary) World.init := by
  rw [seedFree_eq_expect]
  exact expect_mono _ fun ω => hiddenRun_win_le adversary hnr q ω

end SeedFree

end leanSphincs.Rom
