module

public import Proof.Qrom.Assembly.CommitReadTail
public import Proof.Qrom.Assembly.CommitTarget

@[expose] public section

/-!
# The signer's tail on a sector-fixed committed table: exact deterministic run

See `CommitReadTail` for the overview. Here the tail itself:

* `detTailStage`: `Trial.tailStage` with the trials read but continued at the answers of `H`;
* `tailStage_branch_eq`: from the invariant, the two runs agree on every branch;
* `returnsT_detTailStage`: the deterministic tail has the single outcome `tailAnswer`;
* `runsE_detTailStage`: it moves the erased label by `tailMove`, the move of the installation of
  the selection at `H` (identity on exhaustion or a failed selection);

and on the request continuation of the QROM cut (`Trial.tailRun`, world `w`, `trialData`):
`tailRun_branch_eq`, `returns_detTailRun`, `movesE_detTailRun`, and `tailAnswer_committed`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

open Matrix IPFunctor Private Stopped StaticWave GraphSigner Deploy Trial QuantumBridge Spec
  Security Security.GraphView Concrete Completeness Qrpm.Core Coordinates _root_.Quantum
  _root_.Quantum.Qrom _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped ENNReal Kronecker

section tail

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] (v : (s : S) → D s) (m₀ : Finset S × Selector.Memory)
  (pl : Plan D) (A : PublicParameter) {β : Type} (send : Option Signature → β) {B : QReg}
  (release : Cell → Found → Install DigestResponse Address D Selector.Memory (fun _ ↦ True) B)
  (wN : ℕ) (H : Qrom.Digests) (T : Finset Address)

/-- **The deterministic tail**: `Trial.tailStage` with every trial read, but continued at the
answers of `H`. -/
noncomputable def detTailStage (tr : List (Base × HashOutput)) :
    Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B β :=
  match accepted digestLands tr with
  | none => QuantumComp₂.pure (send none)
  | some a => (pl.messages (ix a)).next fun d' ↦
      runStageAt (Selector.value H) (Staged.ask A B) (fun answers ↦
        match allSome answers with
        | none => QuantumComp₂.pure (send none)
        | some f => (release a f).bind fun _ ↦
          (pl.opening a f).next fun σ ↦ QuantumComp₂.pure (send (some σ))) (trials A d' a wN)

/-- The selections of the trials at `H`, for the messages disclosed at `v`. -/
noncomputable def tailFound (a : Cell) : Option Found :=
  allSome ((trials A ((pl.messages (ix a)).get v) a wN).eval (Selector.value H))

/-- **The single outcome of the deterministic tail.** -/
noncomputable def tailAnswer (tr : List (Base × HashOutput)) : β :=
  match accepted digestLands tr with
  | none => send none
  | some a => send ((tailFound v pl A wN H a).map fun f ↦ (pl.opening a f).get v)

/-- The move of the erased label by the deterministic tail: that of the installation of the
selection, if any. -/
noncomputable def tailMove (G : Cell → Found → DbReg DigestResponse Address ×
    Hw DigestResponse Address → DbReg DigestResponse Address × Hw DigestResponse Address)
    (tr : List (Base × HashOutput)) :
    DbReg DigestResponse Address × Hw DigestResponse Address →
      DbReg DigestResponse Address × Hw DigestResponse Address :=
  match accepted digestLands tr with
  | none => id
  | some a => match tailFound v pl A wN H a with
    | none => id
    | some f => G a f

/-- **The tail on the invariant is the deterministic tail**, on every branch, whenever the trials
of every landed digest read only cells of `T`. -/
theorem tailStage_branch_eq (tr : List (Base × HashOutput))
    (hall : ∀ a, accepted digestLands tr = some a →
      AllCalls (fun x ↦ address x.val ∈ T) (trials A ((pl.messages (ix a)).get v) a wN))
    (ρ : Matrix (B × HwReg DigestResponse Address (Finset S × Selector.Memory))
      (B × HwReg DigestResponse Address (Finset S × Selector.Memory)) ℂ)
    (hρ : SecInv T H ρ) (c : β) :
    ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (realizeT v (tailStage pl A send release wN tr))).branch c ρ =
      ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (realizeT v (detTailStage pl A send release wN H tr))).branch c ρ := by
  unfold tailStage detTailStage
  cases h : accepted digestLands tr with
  | none => rfl
  | some a =>
    exact next_branch_eq v m₀ T H _
      (fun σ hσ c ↦ runStage_branch_eq v m₀ A T H c _ (hall a h) σ hσ) ρ hρ c

variable {v m₀} in
/-- The deterministic run has the outcome of its continuation at the answers. -/
theorem returnsT_runStageAt (ans : Input → HashOutput) {α : Type}
    {k : α → Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B β} {c : β} :
    ∀ x : Calls α, ReturnsT v m₀ c (k (x.eval ans)) →
      ReturnsT v m₀ c (runStageAt ans (Staged.ask A B) k x)
  | .pure _, hk => hk
  | .call q r, hk => ReturnsT.bind_all v m₀ fun _ ↦ returnsT_runStageAt ans (r (ans q)) hk

/-- **The deterministic tail has the single outcome `tailAnswer`.** -/
theorem returnsT_detTailStage (tr : List (Base × HashOutput)) :
    ReturnsT v m₀ (tailAnswer v pl A send wN H tr) (detTailStage pl A send release wN H tr) := by
  unfold detTailStage tailAnswer
  cases h : accepted digestLands tr with
  | none => exact returnsT_pure v m₀ _
  | some a =>
    dsimp only
    refine ReturnsT.next v m₀ _ (returnsT_runStageAt A _ _ ?_)
    unfold tailFound
    cases hf : allSome ((trials A ((pl.messages (ix a)).get v) a wN).eval (Selector.value H)) with
    | none => exact returnsT_pure v m₀ _
    | some f => exact ReturnsT.bind_all v m₀ fun _ ↦ ReturnsT.next v m₀ _ (returnsT_pure v m₀ _)

/-- **The deterministic tail moves the erased label as the installation of the selection.** -/
theorem runsE_detTailStage (G : Cell → Found → DbReg DigestResponse Address ×
      Hw DigestResponse Address → DbReg DigestResponse Address × Hw DigestResponse Address)
    (hrel : ∀ a f, RunsE m₀ v T (release a f) (G a f)) (tr : List (Base × HashOutput))
    (hall : ∀ a, accepted digestLands tr = some a →
      AllCalls (fun x ↦ address x.val ∈ T) (trials A ((pl.messages (ix a)).get v) a wN)) :
    RunsE m₀ v T (detTailStage pl A send release wN H tr) (tailMove v pl A wN H G tr) := by
  unfold detTailStage tailMove
  cases h : accepted digestLands tr with
  | none => exact runsE_pure m₀ v T _
  | some a =>
    dsimp only
    refine RunsE.next v m₀ T _ (runsE_runStageAt v m₀ A T _ _ (hall a h) ?_)
    unfold tailFound
    cases hf : allSome ((trials A ((pl.messages (ix a)).get v) a wN).eval (Selector.value H)) with
    | none => exact runsE_pure m₀ v T _
    | some f =>
      exact RunsE.bind m₀ v (g := G a f) (g' := id) (hrel a f) fun _ ↦
        RunsE.next v m₀ T _ (runsE_pure m₀ v T _)

end tail

/-! ## The request continuation of the QROM cut -/

/-- The memory of the comparison register of the QROM cut has decidable equality (named, so that
instance search stays small). -/
noncomputable instance storeMemDecEq [Params] :
    DecidableEq (Finset Coordinates.Coord × Selector.Memory) :=
  fun a b ↦ instDecidableEqProd a b

/-- The memory of the comparison register of the QROM cut is finite. -/
noncomputable instance storeMemFintype [Params] :
    Fintype (Finset Coordinates.Coord × Selector.Memory) :=
  instFintypeProd _ _

section world

variable (p : Profile) (P : Word) (w : @Staged.World p.params) {A E : QReg} (e : A ≃ U × E)
  (H : Qrom.Digests)

/-- The deterministic request continuation: the deterministic tail, then the workspace. -/
noncomputable def detTailRun (tr : List (Base × HashOutput)) :=
  letI := p.params
  Rt.run₂ .instruments (realizeT w
    ((detTailStage (Staged.schedule p P (tab w)) (Staged.par p P (tab w)) (Option.map encSignature)
      (fun a f ↦ Staged.install p P (tab w) A (some (a, f))) (2^19) H tr).bind fun r ↦
        (QComp.act (A := A) (B := QReg.of (U × E)) (SubInstrument.relabel e)).bind fun _ ↦
          QuantumComp₂.pure r))

/-- The single outcome of the request continuation. -/
noncomputable def answer (tr : List (Base × HashOutput)) : Resp :=
  letI := p.params
  tailAnswer w (Staged.schedule p P (tab w)) (Staged.par p P (tab w)) (Option.map encSignature)
    (2^19) H tr

/-- The trials of every landed digest read only honest trial addresses of the world. -/
theorem allCalls_world (tr : List (Base × HashOutput)) :
    letI := p.params
    ∀ a, accepted digestLands tr = some a →
      AllCalls (fun x ↦ address x.val ∈ Staged.trialSet p P w)
        (trials (Staged.par p P (tab w)) (((Staged.schedule p P (tab w)).messages (ix a)).get w)
          a (2^19)) := by
  let _ := p.params
  intro a h
  rw [(Staged.implements_world p P w).words]
  exact allCalls_trials _ _ (landed_ix h)

theorem tailRun_eq_bind (tr : List (Base × HashOutput)) :
    letI := p.params
    tailRun p P w e tr =
      (Rt.run₂ .instruments (realizeT w (tailStage (Staged.schedule p P (tab w))
        (Staged.par p P (tab w)) (Option.map encSignature)
        (fun a f ↦ Staged.install p P (tab w) A (some (a, f))) (2^19) tr))).bind fun r ↦
          Rt.run₂ .instruments (realizeT w ((QComp.act
            (spec := tmplSpec DigestResponse Address Coord Val Selector.Memory (fun _ ↦ True))
            (A := A) (B := QReg.of (U × E))
            (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r)) := by
  let _ := p.params
  unfold tailRun
  rw [realizeT_bind₂]
  erw [run₂_bind]

theorem detTailRun_eq_bind (tr : List (Base × HashOutput)) :
    letI := p.params
    detTailRun p P w e H tr =
      (Rt.run₂ .instruments (realizeT w (detTailStage (Staged.schedule p P (tab w))
        (Staged.par p P (tab w)) (Option.map encSignature)
        (fun a f ↦ Staged.install p P (tab w) A (some (a, f))) (2^19) H tr))).bind fun r ↦
          Rt.run₂ .instruments (realizeT w ((QComp.act
            (spec := tmplSpec DigestResponse Address Coord Val Selector.Memory (fun _ ↦ True))
            (A := A) (B := QReg.of (U × E))
            (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r)) := by
  let _ := p.params
  unfold detTailRun
  rw [realizeT_bind₂]
  erw [run₂_bind]

/-- **The request continuation on the invariant is the deterministic one**, on every branch. -/
theorem tailRun_branch_eq :
    letI := p.params
    ∀ (tr : List (Base × HashOutput)) (ρ : Matrix (A × Rt.D) (A × Rt.D) ℂ),
      SecInv (Staged.trialSet p P w) H ρ → ∀ r : Resp,
        (tailRun p P w e tr).branch r ρ = (detTailRun p P w e H tr).branch r ρ := by
  let _ := p.params
  intro tr ρ hρ r
  rw [tailRun_eq_bind, detTailRun_eq_bind]
  exact bind_branch_congr_left _ ρ r fun c ↦
    tailStage_branch_eq w Staged.empty _ _ _ _ (2^19) H _ tr (allCalls_world p P w tr) ρ hρ c

/-- **The deterministic request continuation has the single outcome `answer`.** -/
theorem returns_detTailRun (tr : List (Base × HashOutput)) :
    Returns (answer p P w H tr) (detTailRun p P w e H tr) := by
  let _ := p.params
  rw [detTailRun_eq_bind]
  have h1 := returnsT_detTailStage w Staged.empty (Staged.schedule p P (tab w))
    (Staged.par p P (tab w)) (Option.map encSignature)
    (fun a f ↦ Staged.install p P (tab w) A (some (a, f))) (2^19) H tr
  have h2 := returnsT_act_relabel (X := DigestResponse) (Z := Address) (good := fun _ ↦ True) (C := QReg.of (U × E)) w Staged.empty e
    (tailAnswer w (Staged.schedule p P (tab w)) (Staged.par p P (tab w)) (Option.map encSignature)
      (2^19) H tr)
  unfold ReturnsT at h1
  exact Returns.bind h1 h2

/-- **Off the single outcome, the actual request continuation has weight zero** on the
invariant. -/
theorem tailRun_branch_eq_zero :
    letI := p.params
    ∀ (tr : List (Base × HashOutput)) (ρ : Matrix (A × Rt.D) (A × Rt.D) ℂ),
      SecInv (Staged.trialSet p P w) H ρ → ∀ r : Resp, r ≠ answer p P w H tr →
        (tailRun p P w e tr).branch r ρ = 0 := by
  let _ := p.params
  intro tr ρ hρ r hr
  rw [tailRun_branch_eq p P w e H tr ρ hρ r, returns_detTailRun p P w e H tr r hr,
    LinearMap.zero_apply]

/-- **The deterministic request continuation moves the erased label as the installation of the
selection**, for every input operator, given the moves of the installations. -/
theorem movesE_detTailRun :
    letI := p.params
    ∀ (G : Cell → Found → DbReg DigestResponse Address × Hw DigestResponse Address →
        DbReg DigestResponse Address × Hw DigestResponse Address),
      (∀ a f, RunsE Staged.empty w (Staged.trialSet p P w)
        (Staged.install p P (tab w) A (some (a, f))) (G a f)) →
      ∀ tr : List (Base × HashOutput),
        MovesE Staged.empty (Staged.trialSet p P w) (detTailRun p P w e H tr)
          (tailMove w (Staged.schedule p P (tab w)) (Staged.par p P (tab w)) (2^19) H G tr) := by
  let _ := p.params
  intro G hrel tr
  rw [detTailRun_eq_bind]
  exact Moves.bind
    (g := tailMove w (Staged.schedule p P (tab w)) (Staged.par p P (tab w)) (2^19) H G tr)
    (g' := id)
    (runsE_detTailStage w Staged.empty (Staged.schedule p P (tab w)) (Staged.par p P (tab w))
      (Option.map encSignature) (fun a f ↦ Staged.install p P (tab w) A (some (a, f))) (2^19) H
      (Staged.trialSet p P w) G hrel tr (allCalls_world p P w tr))
    fun r ↦ runsE_act_relabel (X := DigestResponse) (Z := Address) (good := fun _ ↦ True) (C := QReg.of (U × E)) w Staged.empty
      (Staged.trialSet p P w) e r

/-- **On a committed table, the outcome is the assembled signature of the stopped selections.** -/
theorem tailAnswer_committed :
    letI := p.params
    ∀ {tr : List (Base × HashOutput)} {a : Cell}, accepted digestLands tr = some a →
      Commit.Committed (Staged.par p P (tab w)) (Staged.trialData p P w)
        (leanSphincs.Quantum.Selection.xorTable H) →
      ∃ found : Found,
        encodingsWith (2^19) (leanSphincs.Quantum.Selection.xorTable H) (Staged.par p P (tab w))
          (Staged.trialData p P w) (ix a) = some found ∧
        (∀ l, Commit.selection (Staged.par p P (tab w)) (Staged.trialData p P w)
          (leanSphincs.Quantum.Selection.xorTable H) (ix a) l = some (found l)) ∧
        answer p P w H tr = some (encSignature (assemble (Staged.trialData p P w)
          (Staged.coords p P (tab w) (Staged.Y p P (tab w) (rows w))) a found)) := by
  let _ := p.params
  intro tr a h hc
  obtain ⟨found, hf, hs⟩ := Commit.Committed.encodingsWith_spec hc (landed_ix h)
  refine ⟨found, hf, hs, ?_⟩
  have ht : tailFound w (Staged.schedule p P (tab w)) (Staged.par p P (tab w)) (2^19) H a =
      some found := by
    unfold tailFound
    rw [(Staged.implements_world p P w).words]
    rw [show (2 : ℕ) ^ 19 = leanSphincs.Quantum.Selection.selectionCutoff from rfl, eval_trials]
    exact hf
  unfold answer tailAnswer
  rw [h]
  simp only [ht, Option.map_some]
  rw [(Staged.implements_world p P w).signature]

/-- The invariant from a sector-fixed substate whose trial cells are not hardwired. -/
theorem inv_of_cut {T : Finset Address} {B : Type} [Fintype B] [DecidableEq B] {M : Type}
    [Fintype M] [DecidableEq M] (ρ : SubState (B × HwReg DigestResponse Address M))
    (hcut : Sector.cut T H ρ = ρ)
    (hfree : QuerySupportedOn (fun a : B × HwReg DigestResponse Address M ↦ a.2)
      {s | ∀ z ∈ T, s.2.1.1 z = none} ρ.matrix) :
    SecInv T H ρ.matrix :=
  ⟨(Sector.cut_matrix T H ρ).symm.trans (congrArg SubState.matrix hcut), hfree⟩

end world

end leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

end
