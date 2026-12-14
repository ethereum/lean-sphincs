module

public import Proof.Qrom.Multi.BookTrajectoryPort
public import Proof.Qrom.Multi.ScanBank
public import Proof.Qrom.Multi.Factor

@[expose] public section

/-!
# A signing request of one user in the joint machine

The request of user `u` at word `z` is the scalar staged signer of `u` lifted into the joint
machine (`issueAt`). It factors exactly (`request_eqₙ`) into the tagged disclosure of the user's
public data (`recordI` of `needₙ`), the scan of the user's window updating only `u`'s memory
(`scanI` with `tagStepU`) and the lifted continuation `tailRunₙ` on the returned transcript.

The lifted continuation is again a continuation of `publishing` (`liftT_tailP`), at the lifted
read port and the lifted installation, with the plan read through the tagged coordinates
(`tagPlan`). The lifted read port is deterministic on the invariant (`detPort_askₙ`) and the lifted
installation moves the label by the stamp of its batch (`runs_installₙ`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly Qrom.Assembly.Trial Qrom.Assembly.CommitRead Qrom.Assembly.Deploy Completeness
  Qrpm.Core Coordinates
open scoped ENNReal

/-! ## Lifting the continuation -/

section lift

variable [Params] {n : ℕ} {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M]
  [DecidableEq M] (u : Fin n) {B : QReg} {α β : Type}

/-- A plan read through the coordinates tagged by `u`. -/
def tagPlan (pl : Plan D) : Plan (TagVal (n := n) D) where
  initial := Fetch.tag u pl.initial
  messages i := Fetch.tag u (pl.messages i)
  opening a f := Fetch.tag u (pl.opening a f)

/-- The lift of a stage of user `u`. -/
noncomputable abbrev liftU {A C : QReg} {γ : Type}
    (x : QComp (tmplSpec DigestResponse Address S D M (fun _ ↦ True)) A C γ) :
    QComp (tmplSpec DigestResponse Address (Fin n × S) (TagVal D) (Fin n → M) (fun _ ↦ True))
      A C γ :=
  Multi.liftT u (fun _ _ ↦ trivial) x

theorem liftU_runStage (port : Input → Stage DigestResponse Address D M (fun _ ↦ True) B HashOutput)
    (k : α → Stage DigestResponse Address D M (fun _ ↦ True) B β) (x : Calls α) :
    liftU u (runStage port k x) = runStage (fun y ↦ liftU u (port y)) (fun a ↦ liftU u (k a)) x := by
  induction x with
  | pure a => rfl
  | call q r ih =>
    change liftU u ((port q).bind fun y ↦ runStage port k (r y)) = _
    rw [liftU, Multi.liftT_bind₂]
    exact congrArg _ (funext ih)

theorem liftU_batch {ι : Type}
    (emit : ι → Install DigestResponse Address D M (fun _ ↦ True) B) :
    ∀ l : List ι, liftU u (batch emit l) = batch (fun i ↦ liftU u (emit i)) l
  | [] => rfl
  | i :: is => by
    change liftU u ((emit i).bind fun _ ↦ batch emit is) = _
    rw [liftU, Multi.liftT_bind₂]
    exact congrArg _ (funext fun _ ↦ liftU_batch emit is)

variable (pl : Plan D) (A : PublicParameter) (send : Option Signature → β)
  (release : Cell → Found → Stage DigestResponse Address D M (fun _ ↦ True) B Unit) (wN : ℕ)

/-- **The lifted continuation is a continuation** at the lifted port, plan and release. -/
theorem liftU_tailP (port : Input → Stage DigestResponse Address D M (fun _ ↦ True) B HashOutput)
    (tr : List (Base × HashOutput)) :
    liftU u (tailP port pl A send release wN tr) =
      tailP (fun y ↦ liftU u (port y)) (tagPlan u pl) A send (fun a f ↦ liftU u (release a f))
        wN tr := by
  unfold tailP
  cases accepted digestLands tr with
  | none => rfl
  | some a =>
    dsimp only
    rw [liftU, Multi.liftT_next]
    refine congrArg _ (funext fun d' ↦ ?_)
    rw [← liftU, liftU_runStage]
    refine congrArg (fun k ↦ runStage _ k _) (funext fun answers ↦ ?_)
    cases allSome answers with
    | none => rfl
    | some f =>
      dsimp only
      rw [liftU, Multi.liftT_bind₂]
      refine congrArg _ (funext fun _ ↦ ?_)
      rw [Multi.liftT_next]
      rfl

theorem tagPlan_get_messages (v : (c : Fin n × S) → TagVal D c) (i : Index) :
    ((tagPlan u pl).messages i).get v = (pl.messages i).get (localVals v u) := rfl

theorem tailAnswer_tagPlan (v : (c : Fin n × S) → TagVal D c) (H : Qrom.Digests)
    (tr : List (Base × HashOutput)) :
    tailAnswer v (tagPlan u pl) A send wN H tr = tailAnswer (localVals v u) pl A send wN H tr :=
  rfl

theorem tailMove_tagPlan (v : (c : Fin n × S) → TagVal D c) (H : Qrom.Digests)
    (G : Cell → Found → DbReg DigestResponse Address × Hw DigestResponse Address →
      DbReg DigestResponse Address × Hw DigestResponse Address)
    (tr : List (Base × HashOutput)) :
    tailMove v (tagPlan u pl) A wN H G tr = tailMove (localVals v u) pl A wN H G tr :=
  rfl

end lift

/-! ## The request of user `u` -/

section request

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n) (u : Fin n)
  {B E : QReg} (e : B ≃ U × E)

/-- The scalar continuation of user `u`'s request after its scan, then the workspace. -/
noncomputable def tailProg (tr : List (Base × HashOutput)) :
    QComp (@Staged.Circuit _ (@Staged.Values p.params) p.params) B (QReg.of (U × E)) Resp :=
  letI := p.params
  (tailStage (Staged.schedule p (A u) (tab (restrict w u))) (Staged.par p (A u) (tab (restrict w u)))
    (Option.map encSignature) (fun a f ↦ Staged.install p (A u) (tab (restrict w u)) B (some (a, f)))
    (2^19) tr).bind fun r ↦
      (QComp.act (A := B) (B := QReg.of (U × E)) (SubInstrument.relabel e)).bind fun _ ↦
        QuantumComp₂.pure r

/-- **The continuation of user `u`'s request** after its scan, in the joint machine. -/
noncomputable def tailRunₙ (tr : List (Base × HashOutput)) :
    SubInstrument (B × (@oracleₙ p.params n).D) ((U × E) × (@oracleₙ p.params n).D) Resp :=
  letI := p.params
  (oracleₙ n).run₂ .instruments (realizeT w (liftU u (tailProg p A w u e tr)))

theorem tailRunₙ_eq_liftR (tr : List (Base × HashOutput)) :
    letI := p.params
    tailRunₙ p A w u e tr =
      (oracleₙ n).run₂ .instruments (liftR u (realizeT (restrict w u) (tailProg p A w u e tr))) := by
  let _ := p.params
  exact congrArg _ (Multi.realizeT_liftT u (fun _ _ ↦ trivial) w (tailProg p A w u e tr))

variable (m : Req) (z : Word)

/-- The scalar request of user `u` as a realized program: the disclosure, the scan and the
continuation on the transcript. -/
theorem realize_issue :
    letI := p.params
    realizeT (restrict w u) (framed (Staged.issue p (A u) (restrict w u) z) m E e) =
      QuantumComp₂.bind (realizeT (restrict w u)
        ((Staged.schedule p (A u) (tab (restrict w u))).initial.next fun _ ↦ QuantumComp₂.pure () :
          Stage DigestResponse Address Staged.Values Selector.Memory (fun _ ↦ True) B Unit))
        fun _ ↦ QuantumComp₂.bind (realizeT (restrict w u)
          (scanStage (B := B) (Staged.par p (A u) (tab (restrict w u))) (dataAt p A (restrict w) u)
            (decMessage m) (window id (base z) (limit p))))
          fun tr ↦ realizeT (restrict w u) (tailProg p A w u e tr) := by
  let _ := p.params
  unfold framed Staged.issue Staged.publishSign
  rw [publishing_eq, realizeT_bind₂, Cut.fetch_bind, runStage_bind, realizeT_bind₂, scanCutoff_eq]
  refine (QuantumComp₂.bind_assoc _ _ _).trans (congrArg _ (funext fun _ ↦ ?_))
  refine (QuantumComp₂.bind_assoc _ _ _).trans (congrArg _ (funext fun tr ↦ ?_))
  unfold tailProg
  rw [realizeT_bind₂]

/-- **Exact factorization of user `u`'s request**: the tagged disclosure, the scan of `u`'s window
updating only `u`'s memory, and the lifted continuation on the returned transcript. -/
theorem request_eqₙ :
    letI := p.params
    Keyed.request (oracleₙ n) w (issueAt p A w) u m E e z =
      (recordI (X := DigestResponse) (Z := Address) (emptyₙ n) (needₙ p A (restrict w) u) B).bind
        fun _ ↦ (scanI (emptyₙ n) (tagStepU (parAt p A (restrict w) u) u) (parAt p A (restrict w) u)
          (dataAt p A (restrict w) u) (decMessage m) B (window id (base z) (limit p))).bind fun tr ↦
            tailRunₙ p A w u e tr := by
  let _ := p.params
  unfold Keyed.request issueAt
  rw [framed_liftₙ]
  refine (congrArg _ (Multi.realizeT_liftT u (fun _ _ ↦ trivial) w
    (framed (Staged.issue p (A u) (restrict w u) z) m E e))).trans ?_
  erw [realize_issue p A w u e m z, liftR_bind₂, run₂_bind, run_liftR_fetch]
  refine congrArg _ (funext fun _ ↦ ?_)
  erw [liftR_bind₂, run₂_bind, run_liftR_scan]
  exact congrArg _ (funext fun tr ↦ (tailRunₙ_eq_liftR p A w u e tr).symm)

variable (ρ : SubState (B × (@oracleₙ p.params n).D))
  (k : Resp → SubState ((U × E) × (@oracleₙ p.params n).D) → ℝ≥0∞)

/-- The continuation of user `u`'s request on the transcript `tr`, at its scanned substate. -/
noncomputable def residualₙ (tr : List (Base × HashOutput)) : ℝ≥0∞ :=
  letI := p.params
  ∑' a, k a ((tailRunₙ p A w u e tr).post (scannedₙ p A (restrict w) u m z ρ tr) a)

variable {k} (hk : ∀ a, Cut.Payoff (k a))
include hk

/-- **The request is its continuation integrated over the actual transcripts.** -/
theorem residual_sumₙ :
    letI := p.params
    (∑' a, k a ((Keyed.request (oracleₙ n) w (issueAt p A w) u m E e z).post ρ a)) =
      ∑' tr, residualₙ p A w u e m z ρ k tr := by
  let _ := p.params
  rw [request_eqₙ]
  refine (Cut.Payoff.bind_sum _ _ k hk ρ).trans ?_
  rw [tsum_fintype, Fintype.sum_unique]
  exact Cut.Payoff.bind_sum _ _ _ hk _

theorem residual_leₙ (tr : List (Base × HashOutput)) :
    letI := p.params
    residualₙ p A w u e m z ρ k tr ≤ Cut.wt (scannedₙ p A (restrict w) u m z ρ tr) :=
  letI := p.params
  (Cut.Payoff.instrument (tailRunₙ p A w u e tr) k hk).le _

end request

end leanSphincs.QuantumGame.Multi.Shared
