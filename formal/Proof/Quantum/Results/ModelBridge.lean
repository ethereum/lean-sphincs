module

public import Proof.Quantum.Results.Translate
public import Proof.Quantum.Results.Transcript
public import Proof.Qrpm.Multi.One
import Proof.Quantum.Results.HonestCalls
import Proof.Quantum.Results.SeedVector

/-!
# From the scheme's forgery game to the coherent permutation estimates

First compare the two tests on each run at a fixed permutation and seed vector. Then average
with the actual seed law of `Spec.scheme`. The tests read only the adversary's work, so the honest
parties' calls of `π` are set to zero first (`forget`). This gives the exact mass of the wide game
(`Chunk.wideLaw`), which `Chunk.wideWin_le` bounds by the coherent game of width `W / d + 1` at
`2 * d` rounds. For one key, erasing the unique user index loses nothing in rounds or signing
requests.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open MeasureTheory _root_.Quantum
open scoped ENNReal

variable {n : ℕ}

/-- Relabelling recorded runs by the verification test preserves the accepting event. -/
private theorem fixed_win (p : Spec.Profile) (w : Multi.PermWorld n)
    (a : Model.Quantum.Adversary n PK Req Spec.Bytes) (E : Set Model.Quantum.GameResult)
    (F : Multi.Honest n → Set (Multi.GameResult n))
    (hE : ∀ h (r : Run n), judge h r ∈ E ↔ pack r ∈ F h) :
    letI : MeasurableSpace Model.Quantum.GameResult := ⊤
    let h := Multi.permHonest p w
    let sk := fun u ↦ (deterministic w.1 ((Spec.scheme p).generateKeys (w.2 u))).2
    let x := Model.Quantum.runAdversary (Spec.scheme p) sk (a (fun u ↦ (h u).pk))
    (Model.Quantum.permutationRuntime w.1).evalDist₂ .instruments
        (x.map (judge h)) (SubState.basis ()) E =
      Chunk.wideLaw (Chunk.wideOracle w.1) h (translate a) (F h) := by
  let : MeasurableSpace Model.Quantum.GameResult := ⊤
  let : MeasurableSpace (Run n) := ⊤
  intro h sk x
  refine Eq.trans ?_ (run_eq p w h sk
    (fun u m ↦ (deterministic w.1
      (Model.withQueryCost Model.permutationCallCost ((Spec.scheme p).sign (sk u) m))).2)
    (fun A u m ↦ run_sign_cost w.1 p (sk u) m (B := A)) a (F h))
  have tests : judge h ⁻¹' E = pack ⁻¹' F h := Set.ext (hE h)
  rw [QuantumRuntime.evalDist₂, QuantumRuntime.run₂_map, SubInstrument.outcomeMeasure_map_eq_map
    (f := judge h) measurable_from_top, Measure.map_apply measurable_from_top
    MeasurableSpace.measurableSet_top, tests]
  rfl

/-- An event that does not read the honest parties' calls of `π` has the same probability after
they are set to zero. -/
private theorem evalDist_forget (σ : Equiv.Perm Model.KeccakState)
    (x : Model.Quantum.QuantumOracleComp Model.Quantum.QuantumRandomPermutationOracles
      Model.Quantum.GameResult)
    (E : Set Model.Quantum.GameResult) (hinv : forget ⁻¹' E = E) :
    letI : MeasurableSpace Model.Quantum.GameResult := ⊤
    (Model.Quantum.permutationRuntime σ).evalDist₂ .instruments x (SubState.basis ()) E =
      (Model.Quantum.permutationRuntime σ).evalDist₂ .instruments (x.map forget)
        (SubState.basis ()) E := by
  let : MeasurableSpace Model.Quantum.GameResult := ⊤
  rw [QuantumRuntime.evalDist₂, QuantumRuntime.evalDist₂, QuantumRuntime.run₂_map,
    SubInstrument.outcomeMeasure_map_eq_map (f := forget) measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top, hinv]

/-- A test agreeing on every recorded run has exactly the wide game's mass, averaged over the
permutation and the seeds. -/
theorem event_eq (p : Spec.Profile) (a : Model.Quantum.Adversary n PK Req Spec.Bytes)
    (E : Set Model.Quantum.GameResult) (hinv : forget ⁻¹' E = E)
    (F : Multi.Honest n → Set (Multi.GameResult n))
    (hE : ∀ h (r : Run n), judge h r ∈ E ↔ pack r ∈ F h) :
    Model.Quantum.runWithRandomPermutation (Model.Quantum.forgeryGame (Spec.scheme p) a) E =
      avg fun w : Multi.PermWorld n ↦ Chunk.wideLaw (Chunk.wideOracle w.1) (Multi.permHonest p w)
        (translate a) (F (Multi.permHonest p w)) := by
  rw [avg_prod]
  let : MeasurableSpace Model.Quantum.GameResult := ⊤
  change avg (fun σ : Equiv.Perm Model.KeccakState ↦
    (Model.Quantum.permutationRuntime σ).evalDist₂ .instruments
      (Model.Quantum.forgeryGame (Spec.scheme p) a) (SubState.basis ()) E) = _
  refine avg_congr fun σ ↦ ?_
  rw [evalDist_forget σ _ E hinv, Model.Quantum.forgeryGame, QuantumComp₂.bind_eq,
    QuantumComp₂.map_eq_bind_pure, QuantumComp₂.bind_assoc]
  rw [seed_vector (n := n) σ p
    (fun z ↦ Model.Quantum.runClassical
      (Model.withQueryCost Model.permutationCallCost ((Spec.scheme p).generateKeys z)))
    (fun z ↦ (deterministic σ ((Spec.scheme p).generateKeys z),
      (deterministic σ (Model.withQueryCost Model.permutationCallCost
        ((Spec.scheme p).generateKeys z))).2))
    (fun z ↦ run_generate_cost σ p z)]
  refine avg_congr fun z ↦ Eq.trans ?_ (fixed_win p (σ, z) a E F hE)
  simp only [QuantumRuntime.evalDist₂, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc,
    QuantumRuntime.run₂_bind, run_verify_cost, SubInstrument.pure_bind, QuantumComp₂.pure_eq,
    QuantumRuntime.run₂_pure, QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure]
  -- the same run, read by `judge`: the honest parties' calls of `π` are set to zero
  congr 3
  funext r
  congr 1
  unfold forget judge
  congr 1
  funext kind
  cases kind <;> rfl

private theorem runWithRandomPermutation_mono {α : Type}
    (game : Model.Quantum.QuantumOracleComp Model.Quantum.QuantumRandomPermutationOracles α)
    {E F : Set α} (h : E ⊆ F) :
    Model.Quantum.runWithRandomPermutation game E ≤
      Model.Quantum.runWithRandomPermutation game F := by
  let : MeasurableSpace α := ⊤
  exact mul_le_mul_right (Finset.sum_le_sum fun σ _ ↦ measure_mono h) _

/-- The winning outputs within the signing caps. -/
def capped (B s : ℕ) (h : Multi.Honest n) : Set (Multi.Output n) :=
  {o | Multi.wins h o ∧ o.2.length ≤ B ∧ Multi.logCount o.1.1 o.2 ≤ s}

/-- **The multi-user bridge.** With at most `d` rounds, `W` slots (the work in the mode
`{direct}`), `B` signing requests overall and `s` for the forged user, the model's advantage is at
most the coherent game's winning mass of the compiled adversary of width `W / d + 1` within `2 * d`
rounds and the same signing caps. -/
theorem advantage_le (p : Spec.Profile) (d W B s : ℕ)
    (a : Model.Quantum.Adversary n PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) d s B {.direct} W a ≤
      Multi.rpmChoiceWinWithin p (2 * d) B s (Chunk.compileWide d W (translate a)) := by
  unfold Model.Quantum.advantage
  rw [event_eq p a _ (Set.ext fun _ ↦ Iff.rfl)
    (fun h ↦ {z | z.1 ∈ capped B s h ∧ z.2.1 ≤ d ∧ z.2.2 ≤ W}) fun h r ↦ by
      obtain ⟨hw, hd, hdir, hsr, ht⟩ := judge_iff h r
      simp only [capped, Set.mem_ofPred_eq, Model.Quantum.QueryCounts.work, Finset.sum_singleton,
        hw, hd, hdir, hsr, ht]
      tauto]
  exact Chunk.wideWin_le p d W B s (translate a) (capped B s) fun _ _ ho ↦ ho

/-- **The single-user bridge.** At one user every signing request is for the forged user, so only
the target cap `s` is needed, and the user index is erased. -/
theorem advantage_le_one (p : Spec.Profile) (d W s B : ℕ)
    (a : Model.Quantum.Adversary 1 PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) d s B {.direct} W a ≤
      Parallel.rpmChoiceWinWithin p (2 * d) s
        (Multi.toParallel (Chunk.compileWide d W (translate a))) := by
  let E : Set Model.Quantum.GameResult := {r | r.won = true ∧ r.depth ≤ d ∧
    r.counts .direct ≤ W ∧ r.counts .targetSigningRequests ≤ s}
  have hsub : {r : Model.Quantum.GameResult | r.won = true ∧ r.depth ≤ d ∧
      r.counts.work {.direct} ≤ W ∧ r.counts .targetSigningRequests ≤ s ∧
      r.counts .signingRequests ≤ B} ⊆ E := fun r ⟨hw, hd, hk, ht, _⟩ ↦
    ⟨hw, hd, by simpa [Model.Quantum.QueryCounts.work] using hk, ht⟩
  refine (runWithRandomPermutation_mono _ hsub).trans ?_
  let G : Multi.Honest 1 → Set (Multi.Output 1) := fun h ↦
    {o | Multi.wins h o ∧ Multi.logCount o.1.1 o.2 ≤ s}
  rw [event_eq p a E (Set.ext fun _ ↦ Iff.rfl)
    (fun h ↦ {z | z.1 ∈ G h ∧ z.2.1 ≤ d ∧ z.2.2 ≤ W}) fun h r ↦ by
      obtain ⟨hw, hd, hdir, -, ht⟩ := judge_iff h r
      simp only [E, G, Set.mem_ofPred_eq, hw, hd, hdir, ht]
      tauto]
  refine (Chunk.wideWin_le p d W s s (translate a) G fun _ o ho ↦
    ⟨ho.1, (logCount_one o).symm.le.trans ho.2, ho.2⟩).trans ?_
  rw [Multi.rpmChoiceWinWithin_one, min_self]

end leanSphincs.QuantumGame.ModelBridge
