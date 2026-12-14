module

public import Proof.Qrom.Multi.Scanned
public import Proof.Qrom.Assembly.CommitReadSign

@[expose] public section

/-!
# The signer's continuation after its scan, for an arbitrary read port

The scalar analysis of the request continuation (`CommitRead.tailStage_branch_eq`,
`returnsT_detTailStage`, `runsE_detTailStage`) is stated for the scalar read port `Staged.ask`
and memory `Selector.Memory`. It uses only three properties of the port on cells of the
invariant set `T`: every read keeps the invariant `SecInv T H`, is deterministic (zero branch off
the value of `H`) and keeps the erased label. Here the same results are proved for an arbitrary
record memory and any port with these properties (`DetPort`), so that they apply to the read of a
user lifted into the global memory.

* `keepsI_readI`, `readI_branch_eq_zero`, `movesE_readI`: the three properties of one read with an
  arbitrary memory update (`readI`).
* `tailP`: the continuation of `publishing` after the scan, at an arbitrary port and release;
  `detTailP`: the same continuation at the answers of `H`.
* `tailP_branch_eq`, `returnsT_detTailP`, `runsE_detTailP`.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly Qrom.Assembly.Trial Qrom.Assembly.CommitRead Qrom.Assembly.Deploy Completeness
  Qrpm.Core
open scoped ENNReal Kronecker

/-! ## One read with an arbitrary update -/

section read

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) (T : Finset Z) (h : Z → X) {α : Type} {B : QReg}

/-- **A read keeps the invariant.** -/
theorem keepsI_readI (z : Z) (upd : Finset S × M → Option X → Finset S × M) (g : Option X → α) :
    KeepsI T h (readI m₀ z upd g B) :=
  (keepsI_read m₀ T h z upd _).bind fun _ ↦ (keepsI_frame _).bind fun _ ↦ keepsI_pure _

/-- **A read of a cell of `T` is deterministic under the invariant.** -/
theorem readI_branch_eq_zero {z : Z} (hz : z ∈ T) (upd : Finset S × M → Option X → Finset S × M)
    (g : Option X → α) {a : α} (ha : g (some (h z)) ≠ a)
    (ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ)
    (hρ : SecInv T h ρ) : (readI m₀ z upd g B).branch a ρ = 0 := by
  unfold readI
  erw [DSubInstrument.branch_bind_apply]
  refine (tsum_congr fun r ↦ ?_).trans tsum_zero
  by_cases hr : r.1 = some (h z)
  · erw [DSubInstrument.branch_bind_apply]
    refine (tsum_congr fun u ↦ ?_).trans tsum_zero
    rw [hr, SubInstrument.branch_pure_of_ne (Ne.symm ha), LinearMap.zero_apply]
  · have hfree : QuerySupportedOn (fun a : B × HwReg X Z (Finset S × M) ↦ a.2.2.1.1 z) {none} ρ :=
      fun i j hij ↦ ⟨Set.mem_singleton_iff.mpr ((hρ.2 i j hij).1 z hz),
        Set.mem_singleton_iff.mpr ((hρ.2 i j hij).2 z hz)⟩
    have e := Sector.runtimeR_queryStep_readH_conj_secProj_eq_zero m₀ T h hz upd r hr B
      (readIn z upd B) ρ hfree
    rw [hρ.1] at e
    change (DSubInstrument.branch _ a) (((runtimeR (X := X) (Z := Z) m₀).queryStep
      (readPort z upd) B (readIn z upd B)).branch r ρ) = 0
    rw [e, map_zero]

/-- **A read of a cell of `T` keeps the erased label.** -/
theorem movesE_readI {z : Z} (hz : z ∈ T) (upd : Finset S × M → Option X → Finset S × M)
    (g : Option X → α) : MovesE m₀ T (readI m₀ z upd g B) id :=
  (movesE_queryStep m₀ T _ B _ (moves_readStepE m₀ T hz upd)).bind fun _ ↦
    (MovesR.erase m₀ (moves_relabel_frame m₀ _) T (g' := id) fun _ ↦ rfl).bind fun _ ↦
      moves_pure _ _

end read

/-! ## Deterministic ports -/

section port

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  (v : (s : S) → D s) (m₀ : Finset S × M) (T : Finset Address) (H : Qrom.Digests) {B : QReg}

/-- The realized run of a stage on the record runtime. -/
noncomputable abbrev runT {α : Type} (x : Stage DigestResponse Address D M (fun _ ↦ True) B α) :=
  (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments (realizeT v x)

/-- A read port whose reads of cells of `T` keep the invariant, are deterministic at the values
of `H` and keep the erased label. -/
structure DetPort (port : Input → Stage DigestResponse Address D M (fun _ ↦ True) B HashOutput) :
    Prop where
  keeps : ∀ x, address x.val ∈ T → KeepsI T H (runT v m₀ (port x))
  det : ∀ x, address x.val ∈ T → ∀ y, y ≠ Selector.value H x →
    ∀ ρ : Matrix (B × HwReg DigestResponse Address (Finset S × M))
      (B × HwReg DigestResponse Address (Finset S × M)) ℂ, SecInv T H ρ →
      (runT v m₀ (port x)).branch y ρ = 0
  runs : ∀ x, address x.val ∈ T → RunsE m₀ v T (port x) id

variable {v m₀ T H} {port : Input → Stage DigestResponse Address D M (fun _ ↦ True) B HashOutput}
  {α β : Type}

theorem runT_bind {γ : Type} (x : Stage DigestResponse Address D M (fun _ ↦ True) B γ)
    (k : γ → Stage DigestResponse Address D M (fun _ ↦ True) B β) :
    runT v m₀ (x.bind k) = (runT v m₀ x).bind fun a ↦ runT v m₀ (k a) := by
  unfold runT
  rw [realizeT_bind₂]
  erw [run₂_bind]

/-- **The deterministic run keeps the erased label as its continuation does.** -/
theorem runsE_runStageAtP (hp : DetPort v m₀ T H port) (ans : Input → HashOutput)
    {k : α → Stage DigestResponse Address D M (fun _ ↦ True) B β}
    {g : DbReg DigestResponse Address × Hw DigestResponse Address →
      DbReg DigestResponse Address × Hw DigestResponse Address} :
    ∀ (x : Calls α), AllCalls (fun x ↦ address x.val ∈ T) x →
      RunsE m₀ v T (k (x.eval ans)) g → RunsE m₀ v T (runStageAt ans port k x) g
  | .pure _, _, hk => hk
  | .call q r, hx, hk =>
    RunsE.bind m₀ v (hp.runs q hx.1) fun _ ↦ runsE_runStageAtP hp ans (r (ans q)) (hx.2 _) hk

/-- The deterministic run has the outcome of its continuation at the answers. -/
theorem returnsT_runStageAtP (ans : Input → HashOutput)
    {k : α → Stage DigestResponse Address D M (fun _ ↦ True) B β} {c : β} :
    ∀ x : Calls α, ReturnsT v m₀ c (k (x.eval ans)) → ReturnsT v m₀ c (runStageAt ans port k x)
  | .pure _, hk => hk
  | .call q r, hk => ReturnsT.bind_all v m₀ fun _ ↦ returnsT_runStageAtP ans (r (ans q)) hk

/-- **The port's reads on the invariant are exactly the deterministic run** at the answers of
`H`, on every branch. -/
theorem runStage_branch_eqP (hp : DetPort v m₀ T H port)
    {k : α → Stage DigestResponse Address D M (fun _ ↦ True) B β} (b : β) :
    ∀ (x : Calls α), AllCalls (fun x ↦ address x.val ∈ T) x →
    ∀ (ρ : Matrix (B × HwReg DigestResponse Address (Finset S × M))
      (B × HwReg DigestResponse Address (Finset S × M)) ℂ), SecInv T H ρ →
      (runT v m₀ (runStage port k x)).branch b ρ =
        (runT v m₀ (runStageAt (Selector.value H) port k x)).branch b ρ
  | .pure _, _, _, _ => rfl
  | .call q r, hx, ρ, hρ => by
    have e1 : runT v m₀ (runStage port k (.call q r)) =
        (runT v m₀ (port q)).bind fun y ↦ runT v m₀ (runStage port k (r y)) :=
      runT_bind (port q) _
    have e2 : runT v m₀ (runStageAt (Selector.value H) port k (.call q r)) =
        (runT v m₀ (port q)).bind fun _ ↦
          runT v m₀ (runStageAt (Selector.value H) port k (r (Selector.value H q))) :=
      runT_bind (port q) _
    have hz : ∀ y, y ≠ Selector.value H q → (runT v m₀ (port q)).branch y ρ = 0 :=
      fun y hy ↦ hp.det q hx.1 y hy ρ hρ
    rw [e1, e2]
    exact (branch_bind_single _ _ _ ρ hz b).trans
      ((runStage_branch_eqP hp b (r (Selector.value H q)) (hx.2 _) _
        (hp.keeps q hx.1 _ _ hρ)).trans (branch_bind_single _
          (fun _ ↦ runT v m₀ (runStageAt (Selector.value H) port k (r (Selector.value H q))))
          _ ρ hz b).symm)

/-! ## The continuation after the scan -/

variable (pl : Plan D) (A : PublicParameter) (send : Option Signature → β)
  (release : Cell → Found → Stage DigestResponse Address D M (fun _ ↦ True) B Unit) (wN : ℕ)

variable (port) in
/-- The continuation of `publishing` after its scan, at the port `port`. -/
noncomputable def tailP (tr : List (Base × HashOutput)) :
    Stage DigestResponse Address D M (fun _ ↦ True) B β :=
  match accepted digestLands tr with
  | none => QuantumComp₂.pure (send none)
  | some a => (pl.messages (ix a)).next fun d' ↦ runStage port (fun answers ↦
      match allSome answers with
      | none => QuantumComp₂.pure (send none)
      | some f => (release a f).bind fun _ ↦
        (pl.opening a f).next fun σ ↦ QuantumComp₂.pure (send (some σ))) (trials A d' a wN)

variable (port) in
/-- The continuation after the scan at the answers of `H`. -/
noncomputable def detTailP (H : Qrom.Digests) (tr : List (Base × HashOutput)) :
    Stage DigestResponse Address D M (fun _ ↦ True) B β :=
  match accepted digestLands tr with
  | none => QuantumComp₂.pure (send none)
  | some a => (pl.messages (ix a)).next fun d' ↦
      runStageAt (Selector.value H) port (fun answers ↦
        match allSome answers with
        | none => QuantumComp₂.pure (send none)
        | some f => (release a f).bind fun _ ↦
          (pl.opening a f).next fun σ ↦ QuantumComp₂.pure (send (some σ))) (trials A d' a wN)

theorem publishing_eqP (n : ℕ) (b : Base) (msg : Message) :
    publishing pl A port send release wN n b msg =
      pl.initial.next fun d ↦ runStage port (tailP port pl A send release wN)
        (search A d msg (window id b n)) := rfl

/-- **The continuation on the invariant is the deterministic one**, on every branch, whenever the
trials of every landed digest read only cells of `T`. -/
theorem tailP_branch_eq (hp : DetPort v m₀ T H port) (tr : List (Base × HashOutput))
    (hall : ∀ a, accepted digestLands tr = some a →
      AllCalls (fun x ↦ address x.val ∈ T) (trials A ((pl.messages (ix a)).get v) a wN))
    (ρ : Matrix (B × HwReg DigestResponse Address (Finset S × M))
      (B × HwReg DigestResponse Address (Finset S × M)) ℂ)
    (hρ : SecInv T H ρ) (c : β) :
    (runT v m₀ (tailP port pl A send release wN tr)).branch c ρ =
      (runT v m₀ (detTailP port pl A send release wN H tr)).branch c ρ := by
  unfold tailP detTailP
  cases h : accepted digestLands tr with
  | none => rfl
  | some a =>
    refine next_branch_eq v m₀ T H (pl.messages (ix a)) ?_ ρ hρ c
    intro σ hσ c
    exact runStage_branch_eqP hp c _ (hall a h) σ hσ

/-- **The deterministic continuation has the single outcome `tailAnswer`.** -/
theorem returnsT_detTailP (tr : List (Base × HashOutput)) :
    ReturnsT v m₀ (tailAnswer v pl A send wN H tr) (detTailP port pl A send release wN H tr) := by
  unfold detTailP tailAnswer
  cases h : accepted digestLands tr with
  | none => exact returnsT_pure v m₀ _
  | some a =>
    dsimp only
    refine ReturnsT.next v m₀ _ (returnsT_runStageAtP _ _ ?_)
    unfold tailFound
    cases hf : allSome ((trials A ((pl.messages (ix a)).get v) a wN).eval (Selector.value H)) with
    | none => exact returnsT_pure v m₀ _
    | some f => exact ReturnsT.bind_all v m₀ fun _ ↦ ReturnsT.next v m₀ _ (returnsT_pure v m₀ _)

/-- **The deterministic continuation moves the erased label as the release of the selection.** -/
theorem runsE_detTailP (hp : DetPort v m₀ T H port)
    (G : Cell → Found → DbReg DigestResponse Address × Hw DigestResponse Address →
      DbReg DigestResponse Address × Hw DigestResponse Address)
    (hrel : ∀ a f, RunsE m₀ v T (release a f) (G a f)) (tr : List (Base × HashOutput))
    (hall : ∀ a, accepted digestLands tr = some a →
      AllCalls (fun x ↦ address x.val ∈ T) (trials A ((pl.messages (ix a)).get v) a wN)) :
    RunsE m₀ v T (detTailP port pl A send release wN H tr) (tailMove v pl A wN H G tr) := by
  unfold detTailP tailMove
  cases h : accepted digestLands tr with
  | none => exact runsE_pure m₀ v T _
  | some a =>
    dsimp only
    refine RunsE.next v m₀ T _ (runsE_runStageAtP hp _ _ (hall a h) ?_)
    unfold tailFound
    cases hf : allSome ((trials A ((pl.messages (ix a)).get v) a wN).eval (Selector.value H)) with
    | none => exact runsE_pure m₀ v T _
    | some f =>
      exact RunsE.bind m₀ v (g := G a f) (g' := id) (hrel a f) fun _ ↦
        RunsE.next v m₀ T _ (runsE_pure m₀ v T _)

end port

end leanSphincs.QuantumGame.Multi.Shared
