module

public import Proof.Qrom.Assembly.CommitReadSign
public import Proof.Qrom.Assembly.PageData
public import Proof.Qrom.Assembly.Deploy

@[expose] public section

/-!
# The exact branches of the request continuation on a valid page

For a valid page `r` (`Staged.pageValid`: a sound scan, and its batch is the stopped selection of the
digest table `H` at the landed digest) and an input substate `σ` satisfying the invariant
`SecInv (trialSet p P w) H` (sector-fixed for `H` on the honest trial addresses, none of them
hardwired):

* `tailRun_post_eq_zero`: the continuation `Trial.tailRun p P w e r.scan` has zero poststate at every
  response other than `Staged.pageReply p P w r`;
* `tailRun_post_mass_le`: at every response, the post mass of a post event `B'` is at most the pre
  mass of `B`, whenever every post state whose erased label is the stamp of the batch (identity
  without a batch) of the erased label of a pre state of the support in `B'` comes from `B`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

open Matrix IPFunctor Private Stopped StaticWave GraphSigner Deploy Trial QuantumBridge Spec
  Security Security.GraphView Concrete Completeness Qrpm.Core Coordinates _root_.Quantum
  _root_.Quantum.Qrom _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped ENNReal Kronecker

/-- **Stamping commutes with the erasure.** -/
theorem eraseL_stamp {X Z : Type} [DecidableEq Z] (T : Finset Z) (zs : List Z)
    (t : Z → Option X) (c : DbReg X Z × Hw X Z) :
    eraseL T (stamp zs t c) = stamp zs t (eraseL T c) := by
  simp only [eraseL, stamp]
  refine Prod.ext (Prod.ext (funext fun z ↦ ?_) rfl) rfl
  by_cases hz : z ∈ T <;> by_cases hs : z ∈ zs <;> simp [hz, hs]

variable (p : Profile) (P : Word) (w : @Staged.World p.params) {A E : QReg} (e : A ≃ U × E)
  (H : Qrom.Digests)

/-- The move of a page: the stamp of its batch, the identity without a batch. -/
noncomputable def pageMove (r : @Page p.params) :
    DbReg DigestResponse Address × Hw DigestResponse Address →
      DbReg DigestResponse Address × Hw DigestResponse Address :=
  letI := p.params
  if r.batch.isSome then stamp (Deploy.cells p P w r.batch) (Deploy.table p P w) else id

/-- The selection of the trials at a valid page's landed digest is its batch. -/
theorem tailFound_page (r : @Page p.params) (hr : Staged.pageValid p P w H r) {a : Cell}
    {f : @Found p.params} (hb : letI := p.params; r.batch = some (a, f)) :
    letI := p.params
    tailFound w (Staged.schedule p P (tab w)) (Staged.par p P (tab w)) (2^19) H a = some f := by
  let _ := p.params
  unfold tailFound
  rw [(Staged.implements_world p P w).words]
  rw [show (2 : ℕ) ^ 19 = leanSphincs.Quantum.Selection.selectionCutoff from rfl, eval_trials]
  exact hr.2 a f hb

/-- **The single outcome of a valid page is its reply.** -/
theorem answer_eq_pageReply (r : @Page p.params) (hr : Staged.pageValid p P w H r) :
    letI := p.params
    answer p P w H r.scan = Staged.pageReply p P w r := by
  let _ := p.params
  have hs := hr.1.2
  unfold answer tailAnswer Staged.pageReply
  cases hb : r.batch with
  | none =>
    rw [hb, Option.map_none] at hs
    rw [hs]
    rfl
  | some af =>
    obtain ⟨a, f⟩ := af
    rw [hb, Option.map_some] at hs
    rw [hs]
    simp only [tailFound_page p P w H r hr hb, Option.map_some]
    rw [(Staged.implements_world p P w).signature]

/-- **The move of the deterministic continuation of a valid page is the stamp of its batch.** -/
theorem tailMove_page (r : @Page p.params) (hr : Staged.pageValid p P w H r) :
    letI := p.params
    tailMove w (Staged.schedule p P (tab w)) (Staged.par p P (tab w)) (2^19) H
      (fun a f ↦ stamp (Deploy.cells p P w (some (a, f))) (Deploy.table p P w)) r.scan =
      pageMove p P w r := by
  let _ := p.params
  have hs := hr.1.2
  unfold tailMove pageMove
  cases hb : r.batch with
  | none =>
    rw [hb, Option.map_none] at hs
    rw [hs]
    rfl
  | some af =>
    obtain ⟨a, f⟩ := af
    rw [hb, Option.map_some] at hs
    rw [hs]
    simp only [tailFound_page p P w H r hr hb]
    rfl

/-- **Off the reply, the poststate of the request continuation of a valid page is zero.** -/
theorem tailRun_post_eq_zero (r : @Page p.params) (hr : Staged.pageValid p P w H r)
    (σ : SubState (A × (@Rt p.params).D))
    (hσ : letI := p.params; SecInv (Staged.trialSet p P w) H σ.matrix) {a : Resp}
    (ha : a ≠ Staged.pageReply p P w r) :
    letI := p.params
    ((tailRun p P w e r.scan).post σ a).matrix = 0 := by
  let _ := p.params
  rw [DSubInstrument.matrix_post]
  exact tailRun_branch_eq_zero p P w e H r.scan σ.matrix hσ a
    (by rwa [answer_eq_pageReply p P w H r hr])

/-- **Exact mass transport of the request continuation of a valid page**: at every response, the
post mass of `B'` is at most the pre mass of `B` whenever every post state whose erased label is
the page's move of the erased label of a pre state of the support, in `B'`, comes from `B`. -/
theorem tailRun_post_mass_le (r : @Page p.params) (hr : Staged.pageValid p P w H r)
    (σ : SubState (A × (@Rt p.params).D))
    (hσ : letI := p.params; SecInv (Staged.trialSet p P w) H σ.matrix) (a : Resp)
    (Sp B B' : Set (@Staged.Store p.params))
    (hS : diagMass (Prod.snd ⁻¹' Spᶜ) σ.matrix = 0)
    (hB : letI := p.params; ∀ s ∈ Sp, ∀ s', eraseL (Staged.trialSet p P w) (dw s') =
      pageMove p P w r (eraseL (Staged.trialSet p P w) (dw s)) → s' ∈ B' → s ∈ B) :
    letI := p.params
    diagMass (Prod.snd ⁻¹' B') ((tailRun p P w e r.scan).post σ a).matrix ≤
      diagMass (Prod.snd ⁻¹' B) σ.matrix := by
  let _ := p.params
  rw [DSubInstrument.matrix_post, tailRun_branch_eq p P w e H r.scan σ.matrix hσ a]
  have hm := movesE_detTailRun p P w e H
    (fun a f ↦ stamp (Deploy.cells p P w (some (a, f))) (Deploy.table p P w))
    (fun a f ↦ runsE_of_runs Staged.empty w
      (Deploy.install_runs p P w Staged.empty A (some (a, f))) _
      (eraseL_stamp _ _ _)) r.scan
  rw [tailMove_page p P w H r hr] at hm
  exact hm.mass_le σ.posSemidef a (Sp := Prod.snd ⁻¹' Sp) hS _
    fun x hx q he hq ↦ hB x.2 hx q.2 he hq

end leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

end
