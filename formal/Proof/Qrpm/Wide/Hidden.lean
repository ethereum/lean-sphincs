module

public import Proof.Qrpm.Wide.Grouped

@[expose] public section

/-!
# The grouped hybrid of the wide QRPM game

The grouped witness (`wide_grouped_program`) and the hybrid (`wide_hybrid_of`) at the serial expansion `Wide.serial W a` of an adversary with
at most `d` rounds and `W` slots in all. The scalar program makes `6 W` sponge calls, so the sponge
mass is `μ ≤ 6 W u'` at the averaged single-source weight `u' = Joint.wtU = (1 + 2^-70) 2^-160`
(`2^-160`, twice that on the `2^-70` heavy keys: `Joint.avg_srcWeight_le`); the grouped witness
makes `6 d` quantum calls (six sublayers per round, of the width of the round). Cauchy-Schwarz over
the sublayers gives

  `√(4 · 6d · 6W u') + √(Kp u') = hiddenAmp p (d W) 1`,

the hybrid term of a fixed-width adversary with `d W` slots in one round:
`12 √(1 + 2^-70) √(d W) / 2^80`.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphCost Spec
  Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge Security Security.Graph
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint Round
open leanSphincs.Quantum.Truncation (scanCutoff)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (Pw : Word) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M) {W : ℕ}

/-- **The programmed game at a wide serial expansion is grouped**, with at most `6 d` quantum
calls, for blocks of every width up to `W` satisfying `Grouping`. -/
theorem wide_grouped_program (m₀ : Finset (@Joint.Coord p.params) × M)
    (blk : WBlocks X Z (@Joint.Coord p.params) M)
    (hg : ∀ w ≤ W, Grouping (@Values p.params) (fun _ ↦ True) π m₀ (blk w))
    {a : Wide.Adversary Ports} {d : ℕ} (ha : Wide.Bounded a d W p.limit)
    (w : (j : @Joint.Coord p.params) → @Values p.params j) :
    WGroups W m₀ (6 * d) w (programmed π p Pw R us uv (Wide.serial W a)) := by
  let _ := p.params
  let κ : (recHwSpec X Z (@Joint.Coord p.params) M).Port → ℕ :=
    fun i ↦ if extCls X Z (Finset (@Joint.Coord p.params) × M)
      (recSpec (@Joint.Coord p.params) M) i then 0 else 1
  have hz : ∀ T, κ (.inr T) = 0 := fun _ ↦ rfl
  have hp : ∀ w, κ (.inl (.inr w)) = 0 := fun _ ↦ rfl
  have hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ 0 := fun _ ↦ le_rfl
  refine WGroups.next _ fun t ↦ ?_
  have hs (m : Req) (B : QReg) :
      IFreeM.IsChargeBound (realizeT w (publishSign π p Pw t R us m B)) (portCharge κ) 0 := by
    have h : IFreeM.IsChargeBound (realizeT w (publishSign π p Pw t R us m B)) (portCharge κ)
        ((3 * 0) * (scanCutoff p + numLayers * 2^19)) :=
      publishing_cost κ _ _ _ _ _ _ _ hz (fun x ↦ ask_charge w κ hr π (us m) B x)
        (fun _ _ ↦ install_charge π p Pw t B w κ hz hp _)
    simpa using h
  suffices WGroups W m₀ (0 + (0 + (6 * d + 0))) w
      (start π p Pw t R us uv (Wide.serial W a)) by
    simpa using this
  refine (WGroups.localStage (install_charge π p Pw t U w κ hz hp none)).bind fun _ ↦
    WGroups.next _ fun d ↦ ?_
  refine (WGroups.localStage (by exact trivial)).bind fun _ ↦ ?_
  refine (WGroups.logged _ blk π (fun w' hw' ↦ (hg w' hw').pairs w _)
    (fun w' hw' ↦ (hg w' hw').cost) hs ha _).bind fun o ↦ ?_
  refine WGroups.localStage ?_
  erw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  exact (FreeM₂.isChargeBound_bind (n₂ := 0) (tag_verify_charge w κ hr π uv Pw t _ _)
    fun _ ↦ IFreeM.isChargeBound_pure _ _).mono (by simp)

/-- The wide hybrid term is the fixed-width one with all `d W` slots in one round. -/
theorem wide_hiddenAmp_eq (d W : ℕ) :
    (4 * (((6 * d : ℕ) : ℝ≥0∞) * (((6 * W : ℕ) : ℝ≥0∞) * Joint.wtU))) ^ (2⁻¹ : ℝ) +
        (graphReads p * Joint.wtU) ^ (2⁻¹ : ℝ) =
      hiddenAmp p (d * W) 1 := by
  rw [hiddenAmp]
  congr 3
  push_cast
  ring

variable (m : M)

/-- **The grouped clean hardware comparison** at the wide serial expansion of an adversary with
at most `d` rounds and `W` slots, for layer blocks of every width up to `W` satisfying
`Grouping`. -/
theorem wide_hybrid_of (blk : WBlocks X Z (@Joint.Coord p.params) M)
    (hg : ∀ w ≤ W, Grouping (@Values p.params) (fun _ ↦ True) π
      ((∅ : Finset (@Joint.Coord p.params)), m) (blk w))
    {a : Wide.Adversary Ports} {d : ℕ} (ha : Wide.Bounded a d W p.limit) :
    avg (restricted π p Pw R us uv m (Wide.serial W a)) ≤
      (avg (bare π p Pw R us uv m (Wide.serial W a)) ^ (2⁻¹ : ℝ) + hiddenAmp p (d * W) 1) ^ 2 := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let m₀ : Finset Joint.Coord × M := (∅, m)
  let κ : ℝ≥0∞ := Joint.wtU
  let b := Wide.serial W a
  have hb := Wide.bounded_serial W ha
  choose z hz hc using fun w ↦ wide_grouped_program π p Pw R us uv m₀ blk hg ha w
  let ρ₀ := (SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix
  have hρ₀ : ρ₀.PosSemidef :=
    ((SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init).posSemidef
  have hs : ∀ w, (runtimeR m₀).ForallQueries .instruments
      (Qrpm.Mass.invSupp (runtimeR m₀) Support.observe (valid π p Pw w))
      (realizeT w (programmed π p Pw R us uv b)) ρ₀ := by
    intro w
    refine (programmed_witnessed π p Pw R us uv b m w (SubState.basis ()).matrix).mono _ ?_
    exact fun _ _ _ h hi a hn ↦ Classical.byContradiction fun ha ↦ hn (h hi a ha)
  have hdisc := (programmed_legal π p Pw R us uv b).disc
  have hκ : uavg (srcWeight π p Pw) ≤ κ := avg_srcWeight_le π p Pw
  have hμ := (uavg_portMass_le_weighted m₀ (programmed π p Pw R us uv b) hdisc (valid π p Pw) hs
    _ _ _ _ (sources π p Pw M) (Mass.SpongeQ X Z Joint.Coord M)
    (by rintro (((i | i) | i) | i) h; exact True.intro; all_goals cases h)
    (n := 6 * W) (fun w ↦ by
      rw [← Mass.spongeCharge_eq]; exact programmed_sponge π p Pw R us uv hb w)).trans
    (mul_le_mul_of_nonneg_left hκ zero_le)
  have hν := (uavg_portMass_le_weighted m₀ (programmed π p Pw R us uv b) hdisc (valid π p Pw) hs
    _ _ _ _ (sources π p Pw M) (fun i ↦ Qrom.Mass.readPort i = true)
    (by rintro (((i | i) | i) | i) h; cases h; exact True.intro; all_goals cases h)
    (programmed_reads π p Pw R us uv hb)).trans (mul_le_mul_of_nonneg_left hκ zero_le)
  have hμ' : uavg (fun w ↦ (wmixR X Z W m₀).totalWeight .instruments
      (wmixLaneMass Joint.Coord M W (absentH π p Pw w) (absentK π p Pw w) (absentK' π p Pw w))
        (z w) ((SubState.basis ()).matrix ⊗ₖ (wmixR X Z W m₀).init.matrix)) ≤
      ((6 * W : ℕ) : ℝ≥0∞) * κ :=
    (uavg_mono fun w ↦ (hz w).lane _ _ _ ρ₀ hρ₀).trans hμ
  have hν' : uavg (fun w ↦ (wmixR X Z W m₀).totalWeight .instruments
      (wmixReadMass W (absentH π p Pw w) (absentK π p Pw w) (absentK' π p Pw w))
        (z w) ((SubState.basis ()).matrix ⊗ₖ (wmixR X Z W m₀).init.matrix)) ≤
      (graphReads p : ℝ≥0∞) * κ :=
    (uavg_mono fun w ↦ ((hz w).read _ _ _ ρ₀ hρ₀).trans (totalWeight_le_totalWeight
      (runtimeR m₀) .instruments (fun i σ _ ↦ readMass_le_readPort _ _ _ i σ) _ hρ₀)).trans hν
  have h := uavg_win_wmix1R_le_total .instruments (layer π p Pw) (absentH π p Pw)
    (absentK π p Pw) (absentK' π p Pw) (covers π p Pw) m₀ z (fun _ ↦ SubState.basis ())
    (fun _ ↦ (QuantumComp₂.leafEquiv U (Output × Bool)).symm)
    (MeasurableSpace.measurableSet_top (s := Pruning.Won)) (6 * d) hc _ _ hμ' hν'
  have hr : ∀ w, restricted π p Pw R us uv m b w =
      (wmix1R X Z W (layer π p Pw w) m₀).evalDistMap .instruments (z w) (SubState.basis ())
        (QuantumComp₂.leafEquiv U (Output × Bool)).symm Pruning.Won := by
    intro w
    rw [← QuantumRuntime.evalDist₂_eq_evalDistMap]
    unfold restricted QuantumRuntime.evalDist₂
    rw [(hz w).run1]
    rfl
  have hb' : ∀ w, bare π p Pw R us uv m b w =
      (wmixR X Z W m₀).evalDistMap .instruments (z w) (SubState.basis ())
        (QuantumComp₂.leafEquiv U (Output × Bool)).symm Pruning.Won := by
    intro w
    rw [← QuantumRuntime.evalDist₂_eq_evalDistMap]
    unfold bare QuantumRuntime.evalDist₂
    rw [(hz w).run2]
    rfl
  have hl : avg (restricted π p Pw R us uv m b) = uavg (fun w ↦
      (wmix1R X Z W (layer π p Pw w) m₀).evalDistMap .instruments (z w) (SubState.basis ())
        (QuantumComp₂.leafEquiv U (Output × Bool)).symm Pruning.Won) :=
    congrArg avg (funext hr)
  have hr' : avg (bare π p Pw R us uv m b) = uavg (fun w ↦
      (wmixR X Z W m₀).evalDistMap .instruments (z w) (SubState.basis ())
        (QuantumComp₂.leafEquiv U (Output × Bool)).symm Pruning.Won) :=
    congrArg avg (funext hb')
  rw [hl, hr', ← wide_hiddenAmp_eq p d W, ← add_assoc]
  exact h

end leanSphincs.QuantumGame.Parallel.Qrpm

end
