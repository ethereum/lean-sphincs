module

public import Proof.Qrom.Multi.BookTrajectoryLift
public import Proof.Qrom.Assembly.CommitReadPage
public import Proof.Qrom.Multi.Trials
public import Proof.Qrom.Multi.Stable

@[expose] public section

/-!
# The continuation of a request of one user on the sector invariant

For a valid page `r` of user `u` and an input satisfying the invariant `SecInv T H` at the global
trial set `T = trials p A (restrict w)` (sector-fixed for `H`, no trial cell hardwired), the lifted
continuation `tailRunₙ p A w u e r.scan`:

* has zero post-state at every response other than the page's reply (`tailRunₙ_post_eq_zero`);
* transports diagonal masses along the page's move of the erased label, the stamp of the user's
  batch (`tailRunₙ_post_mass_le`).

Both follow from the port-generic analysis (`DetPort`, `tailP_branch_eq`, `returnsT_detTailP`,
`runsE_detTailP`): the lifted read is deterministic on the invariant (`detPort_askₙ`) and the
lifted installation stamps the user's batch (`runs_installₙ`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly Qrom.Assembly.Trial Qrom.Assembly.CommitRead Qrom.Assembly.Deploy Completeness
  Qrpm.Core Coordinates
open scoped ENNReal

/-- The product instance is not found by search (each factor is). -/
noncomputable local instance gmemDecTail [Params] {n : ℕ} :
    DecidableEq (GMem n Coord Selector.Memory) :=
  let _ : DecidableEq Coord := inferInstance
  let _ : DecidableEq Selector.Memory := inferInstance
  inferInstance

theorem AllCalls.mono {α : Type} {p q : Input → Prop} (h : ∀ x, p x → q x) :
    ∀ {x : Calls α}, AllCalls p x → AllCalls q x
  | .pure _, _ => trivial
  | .call _ r, hx => ⟨h _ hx.1, fun y ↦ AllCalls.mono h (x := r y) (hx.2 y)⟩

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n) (u : Fin n)
  {B E : QReg} (e : B ≃ U × E) (H : Qrom.Digests)

/-- The global trial set of the cut. -/
noncomputable abbrev trialsₙ : Finset Address :=
  letI := p.params
  Shared.trials p A (restrict w)

/-! ## The lifted read port -/

/-- User `u`'s read port, lifted into the joint machine. -/
noncomputable abbrev askₙ (x : Input) :=
  letI := p.params
  liftU (n := n) (M := Selector.Memory) u (Staged.ask (D := Staged.Values)
    (Staged.par p (A u) (tab (restrict w u))) B x)

theorem runT_askₙ (x : Input) :
    letI := p.params
    runT w (emptyₙ n) (askₙ p A w u (B := B) x) =
      askI (emptyₙ n) (tagStepU (Staged.par p (A u) (tab (restrict w u))) u) B x := by
  let _ := p.params
  refine (congrArg _ (Multi.realizeT_liftT u (fun _ _ ↦ trivial) w _)).trans ?_
  exact run_liftR_ask _ u w (emptyₙ n) x

/-- **The lifted read is deterministic on the invariant** and keeps the erased label. -/
theorem detPort_askₙ (T : Finset Address) :
    letI := p.params
    DetPort w (emptyₙ n) T H (askₙ p A w u (B := B)) := by
  let _ := p.params
  refine ⟨fun x _ ↦ ?_, fun x hx y hy ρ hρ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [runT_askₙ]
    exact keepsI_readI _ T H _ _ _
  · rw [runT_askₙ]
    exact readI_branch_eq_zero _ T H hx _ _ (fun e ↦ hy e.symm) ρ hρ
  · change MovesE (emptyₙ n) T (runT w (emptyₙ n) (askₙ p A w u (B := B) x)) id
    rw [runT_askₙ]
    exact movesE_readI _ T hx _ _

/-! ## The lifted installation -/

section install

variable {T : Finset Address}

/-- **A lifted emission hardwires the cell of its row.** -/
theorem runs_emitₙ (s : @Qrom.Graph.Act p.params) :
    letI := p.params
    Runs w (emptyₙ n) (liftU u (Staged.emit B (Staged.par p (A u) (tab (restrict w u)))
        (Staged.reader p (A u) (tab (restrict w u))) s))
      (putH (cellOf (A u) (restrict w u) s) (rows (restrict w u) s)) := by
  let _ := p.params
  have he := Staged.payload_eq p (A u) (tab (restrict w u)) (rows (restrict w u)) s
  rw [assign_rows_tab, ← cellOf_eq_Tg p (A u)] at he
  unfold Staged.emit
  rw [liftU, Multi.liftT_next]
  refine runs_next w (emptyₙ n) _ ?_
  rw [Multi.liftT_next]
  refine runs_next w (emptyₙ n) _ ?_
  unfold Staged.put
  rw [Multi.liftT_progThen]
  change Runs w (emptyₙ n) (progThen _ _ (QuantumComp₂.pure ()))
    (putH (cellOf (A u) (restrict w u) s) (rows (restrict w u) s))
  rw [← he]
  exact runs_put w (emptyₙ n) _ trivial (runs_pure w (emptyₙ n) ())

/-- **The law of the lifted installation**: it moves the label by the stamp of its batch. -/
theorem runs_installₙ (g : @Batch p.params) :
    letI := p.params
    Runs w (emptyₙ n) (liftU u (Staged.install p (A u) (tab (restrict w u)) B g))
      (stamp (cells p (A u) (restrict w u) g) (table p (A u) (restrict w u))) := by
  let _ := p.params
  unfold Staged.install
  rw [liftU_batch]
  have h := runs_batch w (emptyₙ n) _ (fun s ↦ runs_emitₙ p A w u (B := B) s)
    (batchRows Subtype.val g)
  have hf : (fun c ↦ (batchRows Subtype.val g).foldl
      (fun c s ↦ putH (cellOf (A u) (restrict w u) s) (rows (restrict w u) s) c) c) =
      stamp (cells p (A u) (restrict w u) g) (table p (A u) (restrict w u)) :=
    funext fun c ↦ foldl_putH (cellOf (A u) (restrict w u)) (rows (restrict w u))
      (table p (A u) (restrict w u)) (table_cell p (A u) (restrict w u)) _ c
  rw [← hf]
  exact h

end install

/-! ## The continuation -/

section tail

variable (tr : List (Base × HashOutput))

/-- The lifted continuation after the scan, as a continuation of `publishing`. -/
noncomputable abbrev tailStageₙ :=
  letI := p.params
  tailP (askₙ p A w u (B := B)) (tagPlan u (Staged.schedule p (A u) (tab (restrict w u))))
    (Staged.par p (A u) (tab (restrict w u))) (Option.map encSignature)
    (fun a f ↦ liftU u (Staged.install p (A u) (tab (restrict w u)) B (some (a, f)))) (2^18) tr

/-- The lifted continuation at the answers of `H`. -/
noncomputable abbrev detTailStageₙ :=
  letI := p.params
  detTailP (askₙ p A w u (B := B)) (tagPlan u (Staged.schedule p (A u) (tab (restrict w u))))
    (Staged.par p (A u) (tab (restrict w u))) (Option.map encSignature)
    (fun a f ↦ liftU u (Staged.install p (A u) (tab (restrict w u)) B (some (a, f)))) (2^18) H tr

/-- The workspace relabelling returning `r`, in the joint machine. -/
noncomputable abbrev relabelRun (r : Resp) :=
  letI := p.params
  (oracleₙ n).run₂ .instruments (realizeT w ((QComp.act (spec := tmplSpec DigestResponse Address
    (Coordₙ n) Valₙ (Fin n → Selector.Memory) (fun _ ↦ True)) (A := B) (B := QReg.of (U × E))
    (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r))

/-- The deterministic continuation of user `u`'s request. -/
noncomputable def detTailRunₙ :=
  letI := p.params
  (runT w (emptyₙ n) (detTailStageₙ p A w u H (B := B) tr)).bind fun r ↦ relabelRun p w e r

theorem tailRunₙ_eq_bind :
    letI := p.params
    tailRunₙ p A w u e tr =
      (runT w (emptyₙ n) (tailStageₙ p A w u (B := B) tr)).bind fun r ↦ relabelRun p w e r := by
  let _ := p.params
  have h : liftU u (tailStage (Staged.schedule p (A u) (tab (restrict w u)))
      (Staged.par p (A u) (tab (restrict w u))) (Option.map encSignature)
      (fun a f ↦ Staged.install p (A u) (tab (restrict w u)) B (some (a, f))) (2^18) tr) =
      tailStageₙ p A w u (B := B) tr :=
    liftU_tailP u _ _ _ _ _ _ tr
  unfold tailRunₙ tailProg
  rw [liftU, Multi.liftT_bind₂]
  rw [liftU] at h
  rw [h]
  erw [realizeT_bind₂, run₂_bind]
  rfl

theorem allCalls_worldₙ :
    letI := p.params
    ∀ a, accepted digestLands tr = some a →
      AllCalls (fun x ↦ address x.val ∈ trialsₙ p A w)
        (GraphSigner.trials (Staged.par p (A u) (tab (restrict w u)))
          (((tagPlan u (Staged.schedule p (A u) (tab (restrict w u)))).messages (ix a)).get w)
          a (2^18)) := by
  let _ := p.params
  intro a h
  exact AllCalls.mono (fun x hx ↦ trialsAt_subset u hx) (allCalls_world p (A u) (restrict w u) tr a h)

/-- **The lifted continuation on the invariant is the deterministic one**, on every branch. -/
theorem tailRunₙ_branch_eq
    (ρ : Matrix (B × (@oracleₙ p.params n).D) (B × (@oracleₙ p.params n).D) ℂ)
    (hρ : letI := p.params; SecInv (trialsₙ p A w) H ρ) (r : Resp) :
    (tailRunₙ p A w u e tr).branch r ρ = (detTailRunₙ p A w u e H tr).branch r ρ := by
  let _ := p.params
  rw [tailRunₙ_eq_bind]
  exact bind_branch_congr_left _ ρ r fun c ↦
    tailP_branch_eq _ _ _ _ _ (detPort_askₙ p A w u H (trialsₙ p A w)) tr
      (allCalls_worldₙ p A w u tr) ρ hρ c

/-- **The deterministic continuation has the single outcome `answer`** of user `u`. -/
theorem returns_detTailRunₙ :
    letI := p.params
    Returns (CommitRead.answer p (A u) (restrict w u) H tr) (detTailRunₙ p A w u e H tr) := by
  let _ := p.params
  have h1 := returnsT_detTailP (v := w) (m₀ := emptyₙ n) (H := H) (port := askₙ p A w u (B := B))
    (tagPlan u (Staged.schedule p (A u) (tab (restrict w u))))
    (Staged.par p (A u) (tab (restrict w u))) (Option.map encSignature)
    (fun a f ↦ liftU u (Staged.install p (A u) (tab (restrict w u)) B (some (a, f)))) (2^18) tr
  have h2 := returnsT_act_relabel (X := DigestResponse) (Z := Address) (good := fun _ ↦ True)
    (C := QReg.of (U × E)) w (emptyₙ n) e
    (tailAnswer w (tagPlan u (Staged.schedule p (A u) (tab (restrict w u))))
      (Staged.par p (A u) (tab (restrict w u))) (Option.map encSignature) (2^18) H tr)
  unfold ReturnsT at h1
  exact Returns.bind h1 h2

/-- **Off the reply of a valid page, the lifted continuation has zero post-state** on the
invariant. -/
theorem tailRunₙ_post_eq_zero (r : @Page p.params)
    (hr : letI := p.params; Staged.pageValid p (A u) (restrict w u) H r)
    (σ : SubState (B × (@oracleₙ p.params n).D))
    (hσ : letI := p.params; SecInv (trialsₙ p A w) H σ.matrix)
    {a : Resp} (ha : letI := p.params; a ≠ Staged.pageReply p (A u) (restrict w u) r) :
    letI := p.params
    ((tailRunₙ p A w u e r.scan).post σ a).matrix = 0 := by
  let _ := p.params
  rw [DSubInstrument.matrix_post, tailRunₙ_branch_eq p A w u e H r.scan σ.matrix hσ a,
    returns_detTailRunₙ p A w u e H r.scan a
      (by rwa [answer_eq_pageReply p (A u) (restrict w u) H r hr])]
  rfl

/-- **The deterministic continuation moves the erased label by the stamp of the selection.** -/
theorem movesE_detTailRunₙ :
    letI := p.params
    MovesE (emptyₙ n) (trialsₙ p A w) (detTailRunₙ p A w u e H tr)
      (tailMove (restrict w u) (Staged.schedule p (A u) (tab (restrict w u)))
        (Staged.par p (A u) (tab (restrict w u))) (2^18) H
        (fun a f ↦ stamp (cells p (A u) (restrict w u) (some (a, f)))
          (table p (A u) (restrict w u))) tr) := by
  let _ := p.params
  refine Moves.bind (g' := id) (runsE_detTailP _ _ _ _ _
      (detPort_askₙ p A w u H (trialsₙ p A w)) _
      (fun a f ↦ runsE_of_runs (emptyₙ n) w (runs_installₙ p A w u (B := B) (some (a, f))) _
        (eraseL_stamp _ _ _)) tr (allCalls_worldₙ p A w u tr)) fun r ↦ ?_
  exact runsE_act_relabel (X := DigestResponse) (Z := Address) (good := fun _ ↦ True)
    (C := QReg.of (U × E)) w (emptyₙ n) (trialsₙ p A w) e r

/-- **Exact mass transport of the lifted continuation of a valid page**: at every response, the
post mass of `Bpost` is at most the pre mass of `Bpre` whenever every post state whose erased label
is the page's move of the erased label of a pre state of the support, in `Bpost`, comes from
`Bpre`. -/
theorem tailRunₙ_post_mass_le (r : @Page p.params)
    (hr : letI := p.params; Staged.pageValid p (A u) (restrict w u) H r)
    (σ : SubState (B × (@oracleₙ p.params n).D))
    (hσ : letI := p.params; SecInv (trialsₙ p A w) H σ.matrix)
    (a : Resp) (Sp Bpre Bpost : Set (@Storeₙ p.params n))
    (hS : diagMass (Prod.snd ⁻¹' Spᶜ) σ.matrix = 0)
    (hB : letI := p.params; ∀ s ∈ Sp, ∀ s', eraseL (trialsₙ p A w) (dw s') =
      pageMove p (A u) (restrict w u) r (eraseL (trialsₙ p A w) (dw s)) → s' ∈ Bpost → s ∈ Bpre) :
    letI := p.params
    diagMass (Prod.snd ⁻¹' Bpost) ((tailRunₙ p A w u e r.scan).post σ a).matrix ≤
      diagMass (Prod.snd ⁻¹' Bpre) σ.matrix := by
  let _ := p.params
  rw [DSubInstrument.matrix_post, tailRunₙ_branch_eq p A w u e H r.scan σ.matrix hσ a]
  have hm := movesE_detTailRunₙ p A w u e H r.scan
  rw [tailMove_page p (A u) (restrict w u) H r hr] at hm
  exact hm.mass_le σ.posSemidef a (Sp := Prod.snd ⁻¹' Sp) hS _
    fun x hx q he hq ↦ hB x.2 hx q.2 he hq

end tail

/-! ## The invariant on a stable book -/

section stable

/-- **A stable book satisfies the invariant** at the global trial set: sector-fixed by `fixed`,
no trial cell hardwired by `hw`. -/
theorem secInv_of_stableₙ {w' : Fin n → @Staged.World p.params} (hA : Function.Injective A)
    {j : Fin n → @Journal p.params} {ρ : SubState (B × (@oracleₙ p.params n).D)}
    (hρ : Stableₙ p A w' H j ρ) :
    letI := p.params
    SecInv (Shared.trials p A w') H ρ.matrix := by
  let _ := p.params
  refine ⟨congrArg SubState.matrix ((Trial.cut_eq_iff _ _ _).mpr hρ.fixed), ?_⟩
  refine hρ.hw.mono fun s hs z hz ↦ ?_
  obtain ⟨v, hv⟩ := mem_trials.mp hz
  exact hardwareₙ_no_trial hA hs v z hv

variable (r : @Page p.params)

/-- User `u`'s scanned substate at the page `r`. -/
noncomputable abbrev scannedPageₙ (ρ : SubState (B × (@oracleₙ p.params n).D)) :=
  letI := p.params
  scannedₙ p A (restrict w) u r.msg r.word ρ r.scan

/-- The post-state of user `u`'s request at the page `r` and response `a`. -/
noncomputable abbrev lastStateₙ (ρ : SubState (B × (@oracleₙ p.params n).D)) (a : Resp) :=
  letI := p.params
  (tailRunₙ p A w u e r.scan).post (scannedPageₙ p A w u r ρ) a

/-- **The scanned page satisfies the invariant** on a stable book. -/
theorem scanned_secInvₙ (hA : Function.Injective A) {j : Fin n → @Journal p.params}
    {ρ : SubState (B × (@oracleₙ p.params n).D)}
    (hρ : letI := p.params; Stableₙ p A (restrict w) H j ρ) :
    letI := p.params
    SecInv (trialsₙ p A w) H (scannedPageₙ p A w u r ρ).matrix :=
  letI := p.params
  secInv_of_stableₙ p A H hA (stableₙ_scanned u r.msg r.word ρ hρ r.scan)

end stable

end leanSphincs.QuantumGame.Multi.Shared
