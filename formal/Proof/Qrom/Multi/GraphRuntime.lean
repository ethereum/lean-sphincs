module

public import Proof.Qrom.Multi.ReadSigns
public import Proof.Qrom.Multi.Ranked
public import Proof.Qrom.Multi.Outcome
public import Proof.Qrom.Assembly.GraphRuntime

@[expose] public section

/-! # The ranked game of `n` keys in runtime 1

The multi-user analogue of `Qrom/Assembly/GraphRuntime`. `Ranked.rankedWin` against the unitary
oracle of the shared digest table is bounded, for every adversary, memory type and initial memory,
by the average over the private tables `T`, bases `R` and the global graph assignment `v` of the
winning mass of one read-port program `graphQ` in runtime 1 started with the cells of `v` hardwired
(`rankedWin_le_runtime1`).

The program has no key generation: the adversary is shown, for every user `u`, the key
`A u ‖ rootV (restrict v u)` (`pkₙ`) followed by its surrogate nodes; a signing request `(u, m)`
runs the graph signer of `u` on the labels of its restriction (`Ranked.labelsₙ`), every call a
classical read of `H` at the address of its input (`Assembly.gcall`); the verdict is the
hash-parametric verifier of the selected user with every Keccak call a read. The only loss is
dropping the static flags (`≤ 1`).

Against fixed functions the program is exactly the game of the graph honest parties
(`evalDist₂_graphQ`); runtime 1 is their average (`cappedGraphWin_eq`). -/

namespace leanSphincs.QuantumGame.Multi.Shared

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom QuantumBridge MeasureTheory Stopped
  Spec Private StaticWave QuantumGame.Qrom Security.Graph
open QuantumGame.Qrom.Assembly (Rd gcall hcall progHashes graphHonest hashLifts readsFrom_request
  readsFrom_compile_lifts isTP_blockAt blockAt_init evalDist₂_eq_of_intertwines avg_triple
  detached_pk detached_verify)
open Qrpm.Core (compile)
open scoped ENNReal

variable {n : ℕ} {M : Type} [Fintype M] [DecidableEq M]

/-- **The ranked game of `n` keys as one read-port program.** The keys `pk` are given; the
adversary sees each with its user's surrogate nodes appended; a signing request of user `u` runs
the graph signer of `u` on the labels `Y u` by reads; the selected user's verifier decides. -/
noncomputable def graphQ (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
    (R : Fin n → Bases) (b : TaggedAdversary n OnlyH) (pk : Fin n → Bytes)
    (Y : Fin n → @CanonicalGraphLabels p.params) : QComp (Rd M) U U (Output n × Bool) :=
  QuantumComp₂.bind
    (readSigns (fun u m B ↦ compile (gcall B) (GraphSigner.request p (A u) (T u) (R u) (Y u) m))
      (logged (b fun u ↦ pk u ++ (Surrogates.nodes p (T u)).flatten)) :
        QComp (Rd M) U U (Output n)) fun o ↦
    QuantumComp₂.map (fun v ↦ (o, v))
      (compile (hcall U) (Spec.Gen.verify (progHashes (A o.1.1) (T o.1.1) (R o.1.1)) (pk o.1.1)
        o.1.2.1.toList o.1.2.2))

/-- The honest parties of the graph game at the byte hash `G`. -/
noncomputable def graphHonestₙ (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
    (R : Fin n → Bases) (G : Hash) (pk : Fin n → Bytes)
    (Y : Fin n → @CanonicalGraphLabels p.params) : Honest n :=
  fun u ↦ graphHonest p (A u) (T u) (R u) G (pk u) (Y u)

variable (t : (Address → DigestResponse) × (DigestResponse → Address) × (DigestResponse → Address))
  (W₀ : Hw DigestResponse Address) (m₀ : M)

/-- **The graph program intertwines with the graph game against fixed functions.** -/
theorem intertwines_graphQ (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
    (R : Fin n → Bases) (b : TaggedAdversary n OnlyH) (pk : Fin n → Bytes)
    (Y : Fin n → @CanonicalGraphLabels p.params) :
    DSubInstrument.Intertwines ((blockAt (M := M) W₀ m₀).amplifyLeft U)
      (fun _ ↦ (blockAt (M := M) W₀ m₀).amplifyLeft U)
      ((runtimeOf (unitaryOracle (hAct (overwrite W₀ t).1))
          (fun u ↦ (graphHonestₙ p A T R (publicH (overwrite W₀ t).1) pk Y u).sign)).run₂
        .instruments
        (QuantumComp₂.map
          (fun o ↦ (o, (graphHonestₙ p A T R (publicH (overwrite W₀ t).1) pk Y o.1.1).verify
            o.1.2))
          (logged (b fun u ↦ (graphHonestₙ p A T R (publicH (overwrite W₀ t).1) pk Y u).pk))))
      ((spongeFnReadRuntime DigestResponse Address t W₀ m₀).run₂ .instruments
        (graphQ (M := M) p A T R b pk Y)) := by
  rw [QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure, graphQ]
  erw [QuantumRuntime.run₂_bind]
  refine (intertwines_readSigns t W₀ m₀ _ _
    (fun u m B ↦ readsFrom_request t W₀ m₀ p (A u) (T u) (R u) (Y u) m B)
    (logged (b fun u ↦ pk u ++ (Surrogates.nodes p (T u)).flatten))).bind fun o ↦ ?_
  have hl := hashLifts (overwrite W₀ t).1 (A o.1.1) (T o.1.1) (R o.1.1)
  exact QuantumGame.Qrom.Assembly.ReadsFrom.intertwines t W₀ m₀ ((readsFrom_compile_lifts t W₀ m₀ U
    (Qrpm.Core.Gen.lifts_verify hl (pk o.1.1) o.1.2.1.toList o.1.2.2)).map fun v ↦ (o, v))

/-- **The graph program against fixed functions is the graph game of `n` keys.** -/
theorem evalDist₂_graphQ (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
    (R : Fin n → Bases) (b : TaggedAdversary n OnlyH) (pk : Fin n → Bytes)
    (Y : Fin n → @CanonicalGraphLabels p.params) :
    letI : MeasurableSpace (Output n × Bool) := ⊤
    (spongeFnReadRuntime DigestResponse Address t W₀ m₀).evalDist₂ .instruments
        (graphQ (M := M) p A T R b pk Y) (SubState.basis ()) Won =
      winOf (unitaryOracle (hAct (overwrite W₀ t).1))
        (graphHonestₙ p A T R (publicH (overwrite W₀ t).1) pk Y) b := by
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  let _ : MeasurableSpace (Output n) := ⊤
  let h := graphHonestₙ p A T R (publicH (overwrite W₀ t).1) pk Y
  refine (congrArg (fun μ : Measure (Output n × Bool) ↦ μ Won)
    (evalDist₂_eq_of_intertwines
      (R₁ := runtimeOf (unitaryOracle (hAct (overwrite W₀ t).1)) fun u ↦ (h u).sign)
      (R₂ := spongeFnReadRuntime DigestResponse Address t W₀ m₀)
      (blockAt (M := M) W₀ m₀) (isTP_blockAt W₀ m₀)
      (blockAt_init W₀ m₀) _ _ (intertwines_graphQ t W₀ m₀ p A T R b pk Y)
      (SubState.basis ()))).trans ?_
  unfold winOf lawOf
  unfold QuantumRuntime.evalDist₂
  rw [QuantumRuntime.run₂_map, SubInstrument.outcomeMeasure_map_eq_map measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  rfl

/-- The winning mass of the graph program in runtime 1 started at `(∅, W₀, m₀)`. -/
noncomputable def cappedGraphWin (W₀ : Hw DigestResponse Address) (m₀ : M) (p : Profile)
    (A : Fin n → Word) (T : Fin n → Table) (R : Fin n → Bases) (b : TaggedAdversary n OnlyH)
    (pk : Fin n → Bytes) (Y : Fin n → @CanonicalGraphLabels p.params) : ℝ≥0∞ :=
  letI : MeasurableSpace (Output n × Bool) := ⊤
  (spongeHardwiredReadRuntime DigestResponse Address W₀ m₀).evalDist₂ .instruments
    (graphQ (M := M) p A T R b pk Y) (SubState.basis ()) Won

/-- **Runtime 1 is the average of the graph game over the overwritten functions.** -/
theorem cappedGraphWin_eq (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
    (R : Fin n → Bases) (b : TaggedAdversary n OnlyH) (pk : Fin n → Bytes)
    (Y : Fin n → @CanonicalGraphLabels p.params) :
    cappedGraphWin W₀ m₀ p A T R b pk Y =
      avg fun t : (Address → DigestResponse) × (DigestResponse → Address) ×
          (DigestResponse → Address) ↦
        winOf (unitaryOracle (hAct (overwrite W₀ t).1))
          (graphHonestₙ p A T R (publicH (overwrite W₀ t).1) pk Y) b := by
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  unfold cappedGraphWin
  rw [QuantumRuntime.evalDist₂_eq_evalDistMap]
  erw [read_port_eq_classical_read]
  rw [avg, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ← QuantumRuntime.evalDist₂_eq_evalDistMap]
  exact congrArg _ (evalDist₂_graphQ t W₀ m₀ p A T R b pk Y)

/-! ## From the ranked game -/

variable (p : Profile) {A : Fin n → Word} (hA : Function.Injective A)

variable (A) in
/-- The public keys of the global assignment: `A u ‖ rootV (restrict v u)`. -/
noncomputable def pkₙ (v : Fin n × @Graph.Act p.params → DigestResponse) (u : Fin n) : Bytes :=
  (A u).toList ++ Graph.rootV p (Tagged.restrict v u)

/-- The honest parties of `rankedWin` are the graph honest parties at the table keys. -/
theorem revealₙ_eq_graphHonestₙ (T : Fin n → Table) (R : Fin n → Bases)
    (v : Fin n × @Graph.Act p.params → DigestResponse) (H : Digests) :
    Ranked.revealₙ p T (Ranked.labeledₙ p A T (publicH (Ranked.wiredₙ p hA T v H)) R v) =
      graphHonestₙ p A T R (publicH (Ranked.wiredₙ p hA T v H)) (pkₙ p A v)
        (Ranked.labelsₙ p A T v) := by
  funext u
  have hpk := Ranked.pk_wiredₙ p hA T v H u (R u)
  change Surrogates.reveal p (T u)
      { detached p (publicH (Ranked.wiredₙ p hA T v H)) (A u) (T u) (R u) with
        sign := GraphSigner.fromLabels p (A u) (T u) (R u) (publicH (Ranked.wiredₙ p hA T v H))
          (Ranked.labelsₙ p A T v u) } =
    graphHonest p (A u) (T u) (R u) (publicH (Ranked.wiredₙ p hA T v H)) (pkₙ p A v u)
      (Ranked.labelsₙ p A T v u)
  unfold Surrogates.reveal graphHonest
  rw [hpk, detached_verify, ← detached_pk, hpk]
  rfl

/-- **The ranked game of `n` keys is bounded by the graph program in runtime 1**, for every
profile, adversary, memory type and initial memory: runtime 1 started with the cells of the global
graph assignment `v` hardwired, the adversary shown `pkₙ p A v` and the surrogate nodes. -/
theorem rankedWin_le_runtime1 (m₀ : M) (b : TaggedAdversary n OnlyH) :
    Ranked.rankedWin p hA (fun H ↦ unitaryOracle (hAct H)) b ≤
      letI := p.params
      avg fun T : Fin n → Table ↦ avg fun R : Fin n → Bases ↦
        avg fun v : Fin n × Graph.Act → DigestResponse ↦
          cappedGraphWin ((tableₙ p hA T).toLazy.hwOf v) m₀ p A T R b (pkₙ p A v)
            (Ranked.labelsₙ p A T v) := by
  let _ := p.params
  unfold Ranked.rankedWin
  refine avg_mono fun T ↦ ?_
  let g := fun (v : Fin n × Graph.Act → DigestResponse) (R : Fin n → Bases) (H : Digests) ↦
    winOf (unitaryOracle (hAct (Ranked.wiredₙ p hA T v H)))
      (graphHonestₙ p A T R (publicH (Ranked.wiredₙ p hA T v H)) (pkₙ p A v)
        (Ranked.labelsₙ p A T v)) b
  have hf : ∀ v H, flag (Ranked.GoodAll p (publicH (Ranked.wiredₙ p hA T v H)) A T) *
      avg (fun R : Fin n → Bases ↦ winOf (unitaryOracle (hAct (Ranked.wiredₙ p hA T v H)))
        (Ranked.revealₙ p T (Ranked.labeledₙ p A T (publicH (Ranked.wiredₙ p hA T v H)) R v)) b) ≤
      avg fun R ↦ g v R H := fun v H ↦ by
    refine (mul_le_of_le_one_left zero_le ?_).trans (le_of_eq (avg_congr fun R ↦ congrArg
      (fun h ↦ winOf (unitaryOracle (hAct (Ranked.wiredₙ p hA T v H))) h b)
      (revealₙ_eq_graphHonestₙ p hA T R v H)))
    by_cases h : Ranked.GoodAll p (publicH (Ranked.wiredₙ p hA T v H)) A T
    · rw [flag_true h]
    · rw [flag_false h]; exact zero_le
  refine (avg_mono fun v ↦ avg_mono fun H ↦ hf v H).trans (le_of_eq ?_)
  rw [show (avg fun v ↦ avg fun H ↦ avg fun R ↦ g v R H) =
      avg fun v ↦ avg fun R ↦ avg fun H ↦ g v R H from avg_congr fun v ↦ avg_comm _, avg_comm]
  refine avg_congr fun R ↦ avg_congr fun v ↦ ?_
  rw [cappedGraphWin_eq]
  exact (avg_triple (g v R)).symm

end leanSphincs.QuantumGame.Multi.Shared

end
