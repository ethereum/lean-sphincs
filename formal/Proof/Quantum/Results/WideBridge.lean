module

public import Proof.Quantum.Results.ModelBridge
public import Proof.Quantum.Wide.Widen
public import Proof.Quantum.Multi.Wide.Widen
public import Proof.Quantum.Multi.Padding
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Compat.Security

/-!
# From the scheme's forgery game to the direct wide game

The single-user bridge without chunking. The model's advantage with at most `d` rounds, `W` slots
and `s` signing requests is the mass of the wide game within these budgets; erasing the unique
user, stopping the wide adversary at `d` rounds and `W` slots and then at `d` rounds and `s`
signing requests loses nothing; and each coherent round of `w` slots is one direct round of `2 w`
slots (`Wide.wwiden`). The result (`advantage_le_wide`) is the direct wide game's winning mass of
an adversary with at most `d` rounds, `2 W` slots and `s` signing requests on every path
(`bounded_wideOf`).

The multi-user bridge (`advantage_le_wide_many`) runs the same steps on the tagged adversary,
after padding the `n` users to `N ≥ n` (`permWinWithin_pad`): the advantage is the direct wide
game's winning mass of an `N`-user adversary with `d` rounds, `2 W` slots and `B` signing
requests in total.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open MeasureTheory _root_.Quantum IPFunctor QuantumBridge
open scoped ENNReal

/-! ## Charges through erasing the user and stopping -/

section charges

variable {n : ℕ} {T : ℕ → QReg}

theorem isChargeBound_forget {κ : Multi.TaggedPort n ℕ → ℕ} {κ' : QuantumGame.Port ℕ → ℕ}
    (hd : ∀ w, κ' (.direct w) = κ (.direct w)) (hs : ∀ u m, κ' (.sign m) = κ (.sign u m))
    {X : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (Multi.taggedSpec n T) X A} {b : ℕ}
    (h : IFreeM.IsChargeBound x (Multi.charge κ) b) :
    IFreeM.IsChargeBound (Multi.OneUser.forget x) (QuantumGame.charge κ') b := by
  induction x using QuantumComp.inductionOn generalizing b with
  | pure _ _ => trivial
  | primBind _ o k ih =>
    rw [Multi.OneUser.forget_primBind]
    erw [IFreeM.isChargeBound_liftBind_iff] at h ⊢
    exact ⟨Nat.zero_le _, fun c ↦ ih c.down (h.2 c)⟩
  | queryBind _ i E ℓ k ih =>
    cases i with
    | direct w =>
      rw [Multi.OneUser.forget_queryBind_direct]
      erw [IFreeM.isChargeBound_liftBind_iff] at h ⊢
      refine ⟨?_, fun r ↦ ?_⟩
      · show κ' (.direct w) ≤ b
        rw [hd]
        exact h.1
      · show IFreeM.IsChargeBound (Multi.OneUser.forget (k r.down)) (QuantumGame.charge κ')
          (b - κ' (.direct w))
        rw [hd]
        exact ih r.down (h.2 r)
    | sign u m =>
      rw [Multi.OneUser.forget_queryBind_sign]
      erw [IFreeM.isChargeBound_liftBind_iff] at h ⊢
      refine ⟨?_, fun r ↦ ?_⟩
      · show κ' (.sign m) ≤ b
        rw [hs u]
        exact h.1
      · show IFreeM.IsChargeBound (Multi.OneUser.forget (k r.down)) (QuantumGame.charge κ')
          (b - κ' (.sign m))
        rw [hs u]
        exact ih r.down (h.2 r)

theorem isChargeBound_toParallel_slots (a : Multi.TaggedAdversary 1 T) (W : ℕ)
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge Chunk.work) W) (pk : PK) :
    IFreeM.IsChargeBound (Multi.toParallel a pk) (QuantumGame.charge Wide.cslots) W := by
  refine isChargeBound_forget (κ := Chunk.work) (fun _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  erw [QuantumComp₂.map_eq_bind_pure]
  exact (FreeM₂.isChargeBound_bind (n₂ := 0) (ha _) fun _ ↦
    IFreeM.isChargeBound_pure _ _).mono (by simp)

theorem isChargeBound_stopFrom_of {spec : QuantumOracleSpec.{0, 0}} {c d e : Charge spec}
    (he : e.OnQueries) {X : QReg → Type} {A : QReg} {x : IFreeM (Cmds spec) X A} {b : ℕ}
    (h : IFreeM.IsChargeBound x e b) (q s : ℕ) :
    IFreeM.IsChargeBound (stopFrom c d q s x) e b := by
  induction x using IFreeM.inductionOn generalizing q s b with
  | pure _ _ => trivial
  | liftBind _ a k ih =>
    rw [IFreeM.isChargeBound_liftBind_iff] at h
    rw [stopFrom]
    split_ifs
    · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h.1, fun r ↦ ih r (h.2 r) _ _⟩
    · exact isChargeBound_abort he b

end charges

/-! ## The wide adversary of a model adversary -/

/-- **The direct wide adversary of a single-user model adversary**: erase the user, stop at `d`
rounds and `W` slots, then at `d` rounds and `s` signing requests, and widen each coherent round. -/
noncomputable def wideOf (d W s : ℕ) (a : Model.Quantum.Adversary 1 PK Req Spec.Bytes) :
    Wide.Adversary Parallel.Rpm :=
  Wide.wwiden (Choice.rpmSplit (X × Z)) (Choice.rpmDummies 0)
    (QuantumGame.stop d s (Multi.toParallel (Chunk.stopWide d W (translate a))))

theorem bounded_wideOf (d W s : ℕ) (a : Model.Quantum.Adversary 1 PK Req Spec.Bytes) :
    Wide.Bounded (wideOf d W s a) d (2 * W) s := by
  refine Wide.bounded_wwiden _ _ (QuantumGame.bounded_stop d s _) fun pk ↦ ?_
  exact isChargeBound_stopFrom_of (QuantumGame.charge_onQueries _)
    (isChargeBound_toParallel_slots _ W (Chunk.isChargeBound_stopWide_work d W _) pk) d s

/-! ## The chain -/

/-- The wide game within `d` rounds and `W` slots, by the coherent game of the stopped adversary
within `d` rounds and the signing caps. -/
theorem wideLaw_le_stop {n : ℕ} (σ : Equiv.Perm Model.KeccakState) (h : Multi.Honest n)
    (d W B s : ℕ) (a : Multi.TaggedAdversary n (Chunk.wideReg Chunk.Slot))
    (G : Set (Multi.Output n))
    (hG : ∀ o ∈ G, Multi.wins h o ∧ o.2.length ≤ B ∧ Multi.logCount o.1.1 o.2 ≤ s) :
    Chunk.wideLaw (Chunk.wideOracle σ) h a {z | z.1 ∈ G ∧ z.2.1 ≤ d ∧ z.2.2 ≤ W} ≤
      Multi.winWithin (Chunk.wideOracle σ) h d B s (Chunk.stopWide d W a) := by
  let : MeasurableSpace (Multi.Output n) := ⊤
  let : MeasurableSpace (Multi.GameResult n) := ⊤
  let O := Chunk.wideOracle σ
  rw [← Chunk.lawOf_stopWide, Multi.lawOf_eq_map,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  have hd := Multi.countLawOf_directCount_gt O h (Chunk.stopWide d W a)
    (Chunk.isChargeBound_stopWide_direct d W a _)
  have hs := Multi.countLawOf_signCount_ne_length O h (Chunk.stopWide d W a)
  refine (measure_mono (t := {z | Multi.winsWithin h d B s z} ∪
      ({z | d < Multi.directCount z} ∪ {z | Multi.signCount z ≠ z.1.2.length}))
    fun z hz ↦ ?_).trans ((measure_union_le _ _).trans ?_)
  · obtain ⟨hw, hB, hu⟩ := hG _ hz
    by_cases h1 : d < Multi.directCount z
    · exact Or.inr (Or.inl h1)
    by_cases h2 : Multi.signCount z = z.1.2.length
    · exact Or.inl ⟨hw, Nat.le_of_not_lt h1, h2 ▸ hB, hu⟩
    · exact Or.inr (Or.inr h2)
  · rw [measure_union_null hd hs, add_zero]
    rfl

private theorem runWithRandomPermutation_mono' {α : Type}
    (game : Model.Quantum.QuantumOracleComp Model.Quantum.QuantumRandomPermutationOracles α)
    {E F : Set α} (h : E ⊆ F) :
    Model.Quantum.runWithRandomPermutation game E ≤
      Model.Quantum.runWithRandomPermutation game F := by
  let : MeasurableSpace α := ⊤
  exact mul_le_mul_right (Finset.sum_le_sum fun σ _ ↦ measure_mono h) _

/-- **The single-user bridge to the direct wide game.** -/
theorem advantage_le_wide (p : Spec.Profile) (d W s B : ℕ)
    (a : Model.Quantum.Adversary 1 PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) d s B {.direct} W a ≤
      QuantumGame.sampledWin (uniform QuantumGame.PermWorld)
        (fun w ↦ Wide.oracle (rpmAction w.1)) (QuantumGame.permHonest p) (wideOf d W s a) := by
  let E : Set Model.Quantum.GameResult := {r | r.won = true ∧ r.depth ≤ d ∧
    r.counts .direct ≤ W ∧ r.counts .targetSigningRequests ≤ s}
  have hsub : {r : Model.Quantum.GameResult | r.won = true ∧ r.depth ≤ d ∧
      r.counts.work {.direct} ≤ W ∧ r.counts .targetSigningRequests ≤ s ∧
      r.counts .signingRequests ≤ B} ⊆ E := fun r ⟨hw, hd, hk, ht, _⟩ ↦
    ⟨hw, hd, by simpa [Model.Quantum.QueryCounts.work] using hk, ht⟩
  refine (runWithRandomPermutation_mono' _ hsub).trans ?_
  let G : Multi.Honest 1 → Set (Multi.Output 1) := fun h ↦
    {o | Multi.wins h o ∧ Multi.logCount o.1.1 o.2 ≤ s}
  rw [event_eq p a E (Set.ext fun _ ↦ Iff.rfl)
    (fun h ↦ {z | z.1 ∈ G h ∧ z.2.1 ≤ d ∧ z.2.2 ≤ W}) fun h r ↦ by
      obtain ⟨hw, hd, hdir, -, ht⟩ := judge_iff h r
      simp only [E, G, Set.mem_ofPred_eq, hw, hd, hdir, ht]
      tauto]
  have hstep : ∀ w : Multi.PermWorld 1,
      Chunk.wideLaw (Chunk.wideOracle w.1) (Multi.permHonest p w) (translate a)
          {z | z.1 ∈ G (Multi.permHonest p w) ∧ z.2.1 ≤ d ∧ z.2.2 ≤ W} ≤
        Multi.winWithin (Chunk.wideOracle w.1) (Multi.permHonest p w) d s s
          (Chunk.stopWide d W (translate a)) := fun w ↦
    wideLaw_le_stop w.1 _ d W s s (translate a) (G (Multi.permHonest p w)) fun o ho ↦
      ⟨ho.1, (logCount_one o).symm.le.trans ho.2, ho.2⟩
  refine (avg_mono hstep).trans (le_of_eq ?_)
  rw [QuantumGame.sampledWin_uniform]
  refine (avg_equiv Multi.OneUser.permWorld _).symm.trans (avg_congr fun w ↦ ?_)
  rw [Multi.OneUser.permHonest_permWorld]
  refine (Multi.winWithin_toParallel _ _ d s s _).symm.trans ?_
  rw [min_self, QuantumGame.winWithin_eq_stop]
  exact (Wide.win_wwiden (Choice.rpmSplit (X × Z)) (Choice.rpmDummies 0)
    (Choice.rpmDummies_fixed 0 (keccakStateEquiv.symm.trans (w.1.trans keccakStateEquiv)))
    _ _).symm

/-! ## Many users -/

/-- **The multi-user bridge to the coherent wide game**: within `d` rounds, `W` slots, `B` signing
requests overall and `s` for the forged user, the model's advantage is the in-budget winning mass
of the wide adversary stopped at `d` rounds and `W` slots. -/
theorem advantage_le_stopWide {n : ℕ} (p : Spec.Profile) (d W B s : ℕ)
    (a : Model.Quantum.Adversary n PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) d s B {.direct} W a ≤
      avg fun w : Multi.PermWorld n ↦ Multi.winWithin (Chunk.wideOracle w.1)
        (Multi.permHonest p w) d B s (Chunk.stopWide d W (translate a)) := by
  unfold Model.Quantum.advantage
  rw [event_eq p a _ (Set.ext fun _ ↦ Iff.rfl)
    (fun h ↦ {z | z.1 ∈ capped B s h ∧ z.2.1 ≤ d ∧ z.2.2 ≤ W}) fun h r ↦ by
      obtain ⟨hw, hd, hdir, hsr, ht⟩ := judge_iff h r
      simp only [capped, Set.mem_ofPred_eq, Model.Quantum.QueryCounts.work, Finset.sum_singleton,
        hw, hd, hdir, hsr, ht]
      tauto]
  exact avg_mono fun w ↦ wideLaw_le_stop w.1 _ d W B s (translate a) _ fun _ ho ↦ ho

/-- **The multi-user bridge to the direct wide game** at `N ≥ n` users: an adversary with at most
`d` rounds, `2 W` slots, `B` signing requests overall and `s` for the forged user on every path,
whose direct wide winning mass is at least the model's advantage. -/
theorem advantage_le_wide_many {n : ℕ} (p : Spec.Profile) (d W B s : ℕ) {N : ℕ} (hN : n ≤ N)
    (a : Model.Quantum.Adversary n PK Req Spec.Bytes) :
    ∃ b : Multi.Wide.Adversary N Parallel.Rpm, Multi.Wide.Bounded b d (2 * W) B s ∧
      Model.Quantum.advantage (Spec.scheme p) d s B {.direct} W a ≤
        avg fun w : Multi.PermWorld N ↦
          Multi.winOf (QuantumGame.Wide.oracle (rpmAction w.1)) (Multi.permHonest p w) b := by
  obtain ⟨y, hy, hch⟩ := Multi.permWinWithin_pad p d B s hN (fun σ ↦ Chunk.wideOracle σ)
    (Chunk.stopWide d W (translate a))
  have hwork := hch Chunk.work Chunk.work (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) W
    (Chunk.isChargeBound_stopWide_work d W _)
  refine ⟨Multi.Wide.wwiden (Choice.rpmSplit (X × Z)) (Choice.rpmDummies 0) (Multi.stop d B s y),
    Multi.Wide.bounded_wwiden _ _ fun pk ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := Multi.bounded_stopFrom d B s 0 (y pk)
    exact ⟨h1, Multi.isChargeBound_stopFrom_of (Multi.charge_onQueries _) (hwork pk) d B s 0,
      h2, h3⟩
  refine (advantage_le_stopWide p d W B s a).trans (hy.trans_le (le_of_eq ?_))
  refine avg_congr fun w ↦ ?_
  rw [Multi.winWithin_eq_stop]
  exact (Multi.Wide.winOf_wwiden (Choice.rpmSplit (X × Z)) (Choice.rpmDummies 0)
    (Choice.rpmDummies_fixed 0 (keccakStateEquiv.symm.trans (w.1.trans keccakStateEquiv)))
    _ _).symm

end leanSphincs.QuantumGame.ModelBridge

end
