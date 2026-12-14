module

public import Proof.Qrom.Assembly.JudgeHeldQ
public import Proof.Qrom.Assembly.AdaptiveCost
public import Proof.Qrom.Assembly.WindowCut
public import Proof.Qrom.Assembly.Split

@[expose] public section

/-!
# The terminal judge of the projected QROM game

`Staged.judge p P w o` runs the verifier on the forgery `o.1` by memory-keeping reads of `h`, at
most `920` of them on every path.

* `judge_held`: along every path with log `L`, every database view holding `L` runs the verifier,
  answered by the view, to the value of the path.
* `judge_nonKeep`, `judge_calls`: all reads keep the memory; at most `920` per path.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates PriorGrade QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid IPFunctor OracleSpec Qrpm.Judge
  JudgeLeaf JudgeRead
open Qrpm.Core (Prog compile Within isChargeBound_compile)
open scoped ENNReal Kronecker ComplexOrder

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (o : Output)

/-- The verifier program the judge runs. -/
noncomputable def judgeProg : Prog Bytes DigestResponse Bool :=
  letI := p.params
  Gen.verify (progHashes P (tab w) zeroBases) (publicBytes p P w) o.1.1.toList o.1.2

/-- **The judge is held** for every event containing the registers of `Inv` whose view holds an
accepting log of the fresh forgery held by a register of `I` with no empty cell. -/
theorem judge_held (B : Set (@Store p.params))
    (Inv : Hw DigestResponse Address × (Finset (@Coord p.params) × @Selector.Memory p.params) →
      Prop) (I : @Store p.params → Prop)
    (hIncl : ∀ L : QueryLog (spongeOSpec DigestResponse Address),
      (∃ s₀ : @Store p.params, I s₀ ∧ NoBotDb s₀.1 ∧ DbReg.Agrees L (hwView s₀.2.1 s₀.1)) →
      (∀ V : DbReg DigestResponse Address, DbReg.Agrees L V →
        (judgeProg p P w o).eval (viewAns address V) = true) →
      fresh o → ∀ s : @Store p.params, Inv s.2 → DbReg.Agrees L (hwView s.2.1 s.1) → s ∈ B) :
    letI := p.params
    Held (T := recSpec (@Coord p.params) (@Selector.Memory p.params))
      (LeafGoodD B Inv I Won 920 0 0) (judge p P w o) [] := by
  let := p.params
  unfold judge
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine Held.bind ((held_compile w address U (judgeProg p P w o) 920
    (within_verify _ _ _ _ _ _) []).mono fun L r h ↦ ?_)
  intro hw
  obtain ⟨-, hh, hk, hk', hV⟩ := h
  simp only [readCount, List.countP_nil, zero_add] at hh hk hk'
  exact ⟨hh, hk.le, hk'.le, fun hex s hs hag ↦
    hIncl L hex (fun V hV' ↦ (hV V hV').trans hw.1) hw.2 s hs hag⟩

/-- The judge makes only reads that keep the memory. -/
theorem judge_nonKeep :
    letI := p.params
    IFreeM.IsChargeBound (judge p P w o)
      (portCharge (nonKeep DigestResponse Address (Finset (@Coord p.params) × @Selector.Memory p.params)
        (recSpec (@Coord p.params) (@Selector.Memory p.params)))) 0 := by
  let := p.params
  have hκ : ∀ c : HwRead DigestResponse Address Selector.Memory, KeepUpd c →
      readCharge (nonKeep DigestResponse Address (Finset Coord × Selector.Memory)
        (recSpec Coord Selector.Memory)) (.inr c) = 0 := by
    intro c hc
    have hl : KeepUpd (liftRead (S := Coord) c) := by
      cases c <;> exact fun m o ↦ Prod.ext rfl (hc m.2 o)
    simp only [readCharge, nonKeep, hl, ↓reduceIte]
  unfold judge
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (charge_readLift _ _ (isChargeBound_compile _ _
    (fun x ↦ charge_map _ ((isChargeBound_readCall _ _ U).mono
      (hκ (.readH (address x) (keepUpd (address x))) fun _ _ ↦ rfl).le)) _ 920 (within_verify _ _ _ _ _ _))) fun _ ↦
        IFreeM.isChargeBound_pure _ 0).mono (by omega)

/-- The judge makes at most `920` calls on every path. -/
theorem judge_calls :
    letI := p.params
    IFreeM.IsChargeBound (judge p P w o) (portCharge fun _ ↦ 1) 920 := by
  let := p.params
  unfold judge
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (charge_readLift _ _ (isChargeBound_compile _ _ (n := 1)
    (fun x ↦ charge_map _ (isChargeBound_readCall _ _ U)) _ 920
      (within_verify _ _ _ _ _ _))) fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono (by omega)

section record

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S M' : Type} {iS : Fintype S} {dS : DecidableEq S} {iM : Fintype M'} {dM : DecidableEq M'}

/-- A record port keeps the databases, hence no empty decompressed cell. -/
theorem stepsKeepNoBot_recStepG :
    StepsKeepNoBot (X := X) (Z := Z) (spec := recSpec S M') recStep :=
  stepsKeepNoBot_of_kraus _ (fun T m ↦ recKraus T m) (fun T m ↦ recStep_branch T m)
    fun _ _ m' m hK hm ↦ noBot_of_clsKraus _ _ (fun _ ↦ 1) (fun _ ↦ keepsNoBot_one) m' m hK hm

/-- The read transport of `Sqrt` with an arbitrary extension, in the form `n √(ε tr ρ)`. -/
theorem keepReads_le {M : Type} [Fintype M] [DecidableEq M] (B : Set (HwReg X Z M))
    [DecidablePred (· ∈ B)] (hup : ∀ W m, UpClosed (slice B W m)) (W₀ : Hw X Z) (m₀ : M)
    {T : QuantumOracleSpec.{0, 0}}
    (step' : ∀ j, SubInstrument (T.In j × QReg.of (HwReg X Z M))
      (T.Out j × QReg.of (HwReg X Z M)) (T.Result j))
    (h'nb : StepsKeepNoBot step')
    (h'g : ∀ j r t (σ : Matrix (T.In j × HwReg X Z M) (T.In j × HwReg X Z M) ℂ),
      QuerySupportedOn (fun q : T.In j × HwReg X Z M ↦ dbGrade q.2.1) (Set.Iic t) σ →
        QuerySupportedOn (fun q : T.Out j × HwReg X Z M ↦ dbGrade q.2.1) (Set.Iic (t + 1))
          ((step' j).branch r σ))
    {N : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤) (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    {A Bq : QReg} {α : Type} (y : QComp ((hwSpec X Z M).sum T) A Bq α) {n t : ℕ}
    (hy : IFreeM.IsChargeBound y (portCharge fun _ ↦ 1) n)
    (hyk : IFreeM.IsChargeBound y (portCharge (nonKeep X Z M T)) 0) (htn : t + n ≤ N)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef)
    (hg : QuerySupportedOn (fun m : A × HwReg X Z M ↦ dbGrade m.2.1) (Set.Iic t) ρ)
    (hnb : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :
    ((spongeHardwiredRuntime X Z W₀ m₀).extend (t := T) step').eventWeight .instruments
        (hwProjector B) y ρ ^ (2⁻¹ : ℝ) ≤
      n * (ε * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (QuantumRuntime.potential (hwProjector B) ρ + n * keepCost X Z ε * ENNReal.ofReal ρ.trace.re) ^
          (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_eventWeight_keepReads_le B hup W₀ m₀ step' h'nb h'g hεtop hε
    LocalSig.Interp.instruments y hy hyk htn hρ hg hnb
  rwa [tsum_rpow_inv_two_ite] at h

/-- **Held memory-keeping reads against any event on runtime 2 with record ports.** -/
theorem runtimeR_le_keep (B : Set (HwReg X Z (Finset S × M')))
    [DecidablePred (· ∈ B)] (hup : ∀ W m, UpClosed (slice B W m)) {N t n : ℕ} {ε : ℝ≥0∞}
    (hεtop : ε ≠ ⊤) (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    (Inv : Hw X Z × (Finset S × M') → Prop)
    (I : HwReg X Z (Finset S × M') → Prop) {α : Type} [MeasurableSpace α]
    {W : Set α} (hW : MeasurableSet W) (m₀ : Finset S × M') {A Bq : QReg}
    (x : QComp (recHwSpec X Z S M') A Bq α) {lh lk lk' : ℕ}
    (hx : Held (LeafGoodD B Inv I W lh lk lk') x [])
    (hcalls : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) n)
    (hkeep : IFreeM.IsChargeBound x
      (portCharge (nonKeep X Z (Finset S × M') (recSpec S M'))) 0)
    (htn : t + n ≤ N) (ρ : SubState (A × HwReg X Z (Finset S × M')))
    (hs : QuerySupportedOn (fun m : A × HwReg X Z (Finset S × M') ↦ m.2)
      {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z (Finset S × M'))
        ρ.matrix))
    (hg : QuerySupportedOn (fun m : A × HwReg X Z (Finset S × M') ↦
      dbGrade m.2.1) (Set.Iic t) ρ.matrix) :
    ((runtimeR m₀).run₂ .instruments x).outcomeMeasure ρ W ≤
      (n * (ε * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) +
        (QuantumRuntime.potential (hwProjector B) ρ.matrix +
          n * keepCost X Z ε * ENNReal.ofReal ρ.matrix.trace.re) ^
            (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal (readError X Z lh lk lk') *
          ENNReal.ofReal ρ.matrix.trace.re := by
  have h1 := outcomeMeasure_le_eventWeightD (hwEmpty X Z) m₀ recStep B Inv I
    hW lh lk lk' x hx ρ hs
  have h2 := keepReads_le (M := Finset S × M') (T := recSpec S M') B hup (hwEmpty X Z) m₀
    recStep stepsKeepNoBot_recStepG
    (fun T r n σ hσ ↦ querySupportedOn_recStep T r n σ hσ) hεtop hε x hcalls hkeep htn
    ρ.posSemidef hg (hs.mono fun s h ↦ h.1)
  have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 2)
  rw [rpow_inv_two_rpow_two, ENNReal.rpow_two] at h3
  exact h1.trans (add_le_add h3 le_rfl)

end record

/-- **The terminal judge against any event with up-closed slices and a fresh bound**, for any
held leaf predicate. -/
theorem judge_le (B : Set (@Store p.params)) [DecidablePred (· ∈ B)]
    (hup : ∀ W m, UpClosed (slice B W m)) {N t : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε) (htn : t + 920 ≤ N)
    (Inv : Hw DigestResponse Address × (Finset (@Coord p.params) × @Selector.Memory p.params) →
      Prop) (I : @Store p.params → Prop)
    (hx : letI := p.params
      Held (T := recSpec (@Coord p.params) (@Selector.Memory p.params))
        (LeafGoodD B Inv I Won 920 0 0) (judge p P w o) [])
    (ρ : SubState (U × @Store p.params))
    (hs : QuerySupportedOn (fun m : U × @Store p.params ↦ m.2) {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ compressReg DigestResponse Address
        (Finset (@Coord p.params) × @Selector.Memory p.params)) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × @Store p.params ↦ dbGrade m.2.1) (Set.Iic t) ρ.matrix) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    (oracle.run₂ .instruments (judge p P w o)).outcomeMeasure ρ Won ≤
      ((920 : ℕ) * (ε * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) +
        (QuantumRuntime.potential (hwProjector B) ρ.matrix +
          (920 : ℕ) * keepCost DigestResponse Address ε * ENNReal.ofReal ρ.matrix.trace.re) ^
            (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal (readError DigestResponse Address 920 0 0) *
          ENNReal.ofReal ρ.matrix.trace.re := by
  let := p.params
  let : MeasurableSpace (Output × Bool) := ⊤
  exact runtimeR_le_keep (S := Coord) (M' := Selector.Memory) B hup hεtop hε Inv I
    MeasurableSpace.measurableSet_top empty (judge p P w o) hx (judge_calls p P w o)
    (judge_nonKeep p P w o) htn ρ hs hg

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
