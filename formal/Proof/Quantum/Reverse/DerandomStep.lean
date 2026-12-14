module

public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Games.Compare
public import Proof.Quantum.Games.Direct

@[expose] public section

/-! The winning mass of a quantum adversary against the measured permutation oracle, at one
world, unfolded one command at a time. `value p w x log ρ` is the mass of winning leaves when the
program `x` runs from `ρ` with the signing log `log` already recorded. -/

namespace leanSphincs.QuantumGame.Reverse

open QuantumBridge _root_.Quantum Spec IPFunctor MeasureTheory
open scoped ENNReal

/-! ### Choosing a branch -/

/-- A branch whose score dominates the trace-weighted average of the scores, when the scores take
finitely many values. -/
theorem exists_best {β : Type*} [Nonempty β] (m G : β → ℝ≥0∞) {M : ℝ≥0∞}
    (hm : ∑' b, m b ≤ M) (hG : (Set.range G).Finite) :
    ∃ b, ∑' b', m b' * G b' ≤ M * G b := by
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Set.exists_max_image (Set.range G) id hG (Set.range_nonempty G)
  refine ⟨b, ?_⟩
  calc ∑' b', m b' * G b' ≤ ∑' b', m b' * G b :=
        tsum_le_tsum fun b' ↦ mul_le_mul_right (hb _ ⟨b', rfl⟩) _
    _ = (∑' b', m b') * G b := ENNReal.tsum_mul_right
    _ ≤ M * G b := mul_le_mul_left hm _

/-- Weighted counts of worlds take finitely many values. -/
theorem finite_range_weighted {Ω τ : Type*} [Fintype Ω] (c : Ω → ℝ≥0∞) (P : τ → Ω → Prop) :
    (Set.range fun t ↦ ∑ w, c w * flag (P t w)).Finite := by
  classical
  refine (Set.finite_range fun S : Finset Ω ↦ ∑ w ∈ S, c w).subset ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨Finset.univ.filter (P t ·), ?_⟩
  show ∑ w ∈ Finset.univ.filter (P t ·), c w = ∑ w, c w * flag (P t w)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : P t w <;> simp [h]

/-! ### The winning mass at one world -/

/-- Programs of the adversary, from any register. -/
abbrev Prog := IFreeM (SignTree (spec (rpmReg (X × Z)))) (QuantumComp₂.Leaf U F)

/-- Leaves after recording the signing log. -/
abbrev Out := Σ u, QuantumComp₂.Leaf U Output u

/-- The leaf map of `logged`. -/
def tag : ∀ u, QuantumComp₂.Leaf U F u → Log → QuantumComp₂.Leaf U Output u :=
  fun _ l log ↦ ⟨l.1, (l.2, log)⟩

variable (p : Profile)

/-- The game runtime at the world `w`. -/
noncomputable abbrev rt (w : PermWorld) : QuantumRuntime (spec (rpmReg (X × Z))) :=
  runtimeOf (classicalPermutation w) (permHonest p w).sign

/-- The winning mass of `x` run from `ρ` at the world `w` after the log `log`. -/
noncomputable def value (w : PermWorld) {A : QReg} (x : Prog A) (log : Log)
    (ρ : SubState (A × U)) : ℝ≥0∞ :=
  letI : MeasurableSpace Out := ⊤
  ((rt p w).run .instruments (logSigns tag x log)).outcomeMeasure ρ
    {o | wins (permHonest p w) o.2.2}

theorem value_eq_tsum (w : PermWorld) {A : QReg} (x : Prog A) (log : Log)
    (ρ : SubState (A × U)) :
    value p w x log ρ = ∑' o : Out, ENNReal.ofReal
      (((rt p w).run .instruments (logSigns tag x log)).branch o ρ.matrix).trace.re *
        {o : Out | wins (permHonest p w) o.2.2}.indicator 1 o := by
  let : MeasurableSpace Out := ⊤
  exact DSubInstrument.outcomeMeasure_apply _ _ (MeasurableSpace.measurableSet_top)

/-- The adversary's program, as a program tree. -/
def prog (x : QComp (spec (rpmReg (X × Z))) U U F) : Prog U := x

theorem winOf_eq_value (w : PermWorld) (a : Adversary (rpmReg (X × Z))) :
    winOf (classicalPermutation w) (permHonest p w) a =
      value p w (prog (a (permHonest p w).pk)) []
        ((SubState.basis ()).prod (SubState.basis ())) := by
  let : MeasurableSpace Output := ⊤
  unfold winOf lawOf QuantumRuntime.evalDist₂
  rw [DSubInstrument.outcomeMeasure_apply _ _ (MeasurableSpace.measurableSet_top), value_eq_tsum,
    ← (QuantumComp₂.leafEquiv U Output).tsum_eq]
  rfl

theorem outcomeMeasure_eq_zero {A ι : Type*} [Fintype A] [MeasurableSpace ι] {B : ι → Type*}
    [∀ i, Fintype (B i)] (q : DSubInstrument A ι B) {ρ : SubState A} (h : ρ.matrix = 0) :
    q.outcomeMeasure ρ = 0 := by
  ext t ht
  rw [DSubInstrument.outcomeMeasure_apply _ _ ht, h]
  simp

theorem value_pure (w : PermWorld) {A : QReg} (l : QuantumComp₂.Leaf U F A) (log : Log)
    (ρ : SubState (A × U)) :
    value p w (IFreeM.pure l) log ρ =
      ENNReal.ofReal ρ.matrix.trace.re * flag (wins (permHonest p w) (l.2, log)) := by
  let : MeasurableSpace Out := ⊤
  unfold value
  change (DSubInstrument.ret (fun o : Out ↦ o.1 × U) ⟨A, tag A l log⟩).outcomeMeasure ρ _ = _
  rw [DSubInstrument.outcomeMeasure_ret, smul_apply,
    Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top), smul_eq_mul]
  have he : (⟨A, tag A l log⟩ : Out) ∈ {o : Out | wins (permHonest p w) o.2.2} ↔
      wins (permHonest p w) (l.2, log) := Iff.rfl
  by_cases hw : wins (permHonest p w) (l.2, log)
  · rw [flag_true hw, Set.indicator_of_mem (he.mpr hw)]
    rfl
  · rw [flag_false hw, Set.indicator_of_notMem (he.not.mpr hw)]

/-- The post-state of a local operation; it does not depend on the world. -/
noncomputable def primPost {A : QReg} (o : LocalSig.instruments.Op A) (ρ : SubState (A × U))
    (b : LocalSig.instruments.Outcome o) : SubState (LocalSig.instruments.next o b × U) :=
  ((LocalSig.Interp.instruments o).frame U).post ρ b

theorem value_prim (w : PermWorld) {A : QReg} (o : LocalSig.instruments.Op A)
    (k : (b : (QuantumComp.Cmd.prim (spec := spec (rpmReg (X × Z))) o).Resp) →
      Prog ((QuantumComp.Cmd.prim (spec := spec (rpmReg (X × Z))) o).next b))
    (log : Log) (ρ : SubState (A × U)) :
    value p w (IFreeM.liftBind (QuantumComp.Cmd.prim o) k) log ρ =
      ∑' b, value p w (k (ULift.up b)) log (primPost o ρ b) := by
  let : MeasurableSpace Out := ⊤
  unfold value
  change (((LocalSig.Interp.instruments o).frame U).bind fun b ↦
    (rt p w).run .instruments (logSigns tag (k (ULift.up b)) log)).outcomeMeasure ρ _ = _
  refine (congrArg (fun μ : Measure Out ↦ μ {o | wins (permHonest p w) o.2.2})
    (DSubInstrument.outcomeMeasure_bind _ _ ρ)).trans ?_
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top)]
  rfl

/-- The post-state of a signing call; it does not depend on the world nor on the reply. -/
noncomputable def signPost {A E : QReg} (ℓ : A ≃ U × E) (ρ : SubState (A × U)) :
    SubState ((U × E) × U) :=
  ((SubInstrument.relabel ℓ).frame U).post ρ ()

theorem trace_signPost_le {A E : QReg} (ℓ : A ≃ U × E) (ρ : SubState (A × U)) :
    ENNReal.ofReal (signPost ℓ ρ).matrix.trace.re ≤ ENNReal.ofReal ρ.matrix.trace.re :=
  ENNReal.ofReal_le_ofReal (DSubInstrument.trace_re_branch_apply_le _ _ ρ.posSemidef)

theorem branch_reply_frame {A E : QReg} (ℓ : A ≃ U × E) (D : Type) [Fintype D] (y r : Resp) :
    ((reply ℓ y).frame D).branch r =
      if r = y then ((SubInstrument.relabel ℓ).frame D).branch () else 0 := by
  rw [reply, SubInstrument.frame_bind, SubInstrument.frame_pure]
  rw [DSubInstrument.branch_bind_apply_univ, Fintype.sum_unique]
  split_ifs with h
  · subst h
    rw [SubInstrument.branch_pure_self, LinearMap.id_comp]
  · rw [SubInstrument.branch_pure_of_ne h, LinearMap.zero_comp]

theorem value_sign (w : PermWorld) {A : QReg} (m : Req) (E : QReg)
    (ℓ : A ≃ U × E) (k : ULift.{0} Resp → Prog (QReg.of (U × E)))
    (log : Log) (ρ : SubState (A × U)) :
    value p w (IFreeM.liftBind (QuantumComp.Cmd.query (Port.sign m) E ℓ) k) log ρ =
      value p w (k (ULift.up ((permHonest p w).sign m)))
        (log ++ [(m, (permHonest p w).sign m)]) (signPost ℓ ρ) := by
  let : MeasurableSpace Out := ⊤
  unfold value
  change (DSubInstrument.bind ((rt p w).queryStep (Port.sign m) E ℓ) fun r ↦
    (rt p w).run .instruments (logSigns tag (k (ULift.up r)) (log ++ [(m, r)]))).outcomeMeasure
      ρ _ = _
  refine (congrArg (fun μ : Measure Out ↦ μ {o | wins (permHonest p w) o.2.2})
    (DSubInstrument.outcomeMeasure_bind _ _ ρ)).trans ?_
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top), sign_step]
  rw [tsum_eq_single ((permHonest p w).sign m) fun r hr ↦ by
    rw [outcomeMeasure_eq_zero]
    · rfl
    · show ((reply ℓ ((permHonest p w).sign m)).frame U).branch r ρ.matrix = 0
      rw [branch_reply_frame]
      simp only [hr, ↓reduceIte]
      rfl]
  congr 2
  apply SubState.ext
  show ((reply ℓ ((permHonest p w).sign m)).frame U).branch ((permHonest p w).sign m) ρ.matrix =
    ((SubInstrument.relabel ℓ).frame U).branch () ρ.matrix
  rw [branch_reply_frame]
  simp

end leanSphincs.QuantumGame.Reverse
