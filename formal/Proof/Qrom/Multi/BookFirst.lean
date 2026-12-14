module

public import Proof.Qrom.Multi.IssueLaw
public import Proof.Qrom.Multi.ScanBank
public import Proof.Qrom.Multi.Stable
public import Proof.Qrom.Multi.Commit
public import Proof.Qrom.Multi.BookTrajectoryFinal

@[expose] public section

/-!
# A first request of one user in the book of a forecast completion

A memo miss at `(u, m)` samples a fresh word `z`, retains the clear window of the key and runs
the scan of `u`'s window followed by the continuation. On the clear support every transcript has
the stopped uniform trajectory law, and a transcript of positive probability is a valid page of
`u` by the committed selection.

* `first_trajectory`: if the continuation of each valid page `r` is within the bound of the
  journal vector pushed at `u` only, at the residual after the request, then the whole stopped
  scan is within the bound before it. The completion head of `u` pays the disclosure.
* `bound_retain`: retaining a support lowers the bound.
* `first_final`: the continuation of a page is within the bound of the pushed journal vector at
  the scanned state, given its terminal state.
* `bookFirst`: the concrete one-request law at a memo miss (`AtRequest`), the terminal state of
  every page's continuation being `page_completeₙ`.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  Qrom.Assembly Qrom.Assembly.Trial Qrom.Assembly.Coordinates Qrom.Assembly.Staged
  leanSphincs.Quantum.Fibers
open scoped ENNReal

variable {p : Profile} {n : ℕ} {A : Fin n → Word} {w : Fin n → @Staged.World p.params}
  {H : Address → DigestResponse}

/-- A transcript of positive probability is a grinding of the window. -/
theorem trajectory_support {z : Word} {tr : List (Base × HashOutput)}
    (ht : letI := p.params; Cut.trajectory digestLands (window id (base z) (limit p)) tr ≠ 0) :
    letI := p.params; ∃ g, tr = grindR digestLands g (window id (base z) (limit p)) := by
  let _ := p.params
  by_contra! h
  apply ht
  unfold Cut.trajectory
  exact (avg_congr (g := fun _ : Base → HashOutput ↦ (0 : ℝ≥0∞))
    fun g ↦ ite_eq_right (Ne.symm (h g))).trans (avg_const _)

section book

variable {Q : Type} {T : Tapes n (@ForsPrice.View p.params)} {res : (Q → ℕ) → T.Res}

/-- **Retaining a support lowers the bound.** -/
theorem bound_retain (c : ℝ≥0∞) (j : BookH p n) (k : ℕ) (cap : Q → ℕ) {B : QReg}
    (G : Set (B × BookD p n)) (ρ : SubState (B × BookD p n)) :
    (bookOf p A w H T res).bound c j k cap (Cut.retain G ρ) ≤
      (bookOf p A w H T res).bound c j k cap ρ := by
  let _ := p.params
  refine Cut.reserve_mono (Tapes.expect_mono fun d ↦ Cut.mass_retain _ ρ G)
    (mul_le_mul' le_rfl (Cut.retain_le G ρ)) (Cut.retain_le G ρ) le_rfl le_rfl

/-- **The stopped scan of a first request.** Each transcript of positive probability is a valid
page `r` of `u`; if the continuation of every such page is within the bound of the journal vector
pushed at `u`, at the residual after the request, the sum over transcripts is within the bound
before the request. -/
theorem first_trajectory (hA : Function.Injective A) (hc : Committed p A w H) {c : ℝ≥0∞} {k : ℕ}
    {cap cap' : Q → ℕ} {u : Fin n} (hr : T.Allows (res cap) u)
    (hres : res cap' = T.step (res cap) u) (j : BookH p n) (m : Req) (z : Word) {B : QReg}
    (σ : SubState (B × BookD p n)) (hf : Readyₙ p A w u m z σ)
    (F : List (Base × HashOutput) → ℝ≥0∞)
    (hF : ∀ tr, F tr ≤ Cut.wt (scannedₙ p A w u m z σ tr))
    (h : letI := p.params; ∀ r : Page, r.msg = m → r.word = z → pageValid p (A u) (w u) H r →
      F r.scan ^ (2⁻¹ : ℝ) ≤
        (bookOf p A w H T res).bound c (pushAt j u r) k cap' (scannedₙ p A w u m z σ r.scan)) :
    (∑' tr, F tr) ^ (2⁻¹ : ℝ) ≤ (bookOf p A w H T res).bound c j k cap σ := by
  let _ := p.params
  have hn := List.Nodup.of_map _ (cells_nodupₙ p A w u m z)
  refine Tapes.reserve_request (hit := digestLands) (view := outputKept) fibers_landedHit hn hr
    (d := seenₙ j) (evₙ_mono j σ) rateₙ6_mono (w := Cut.wt σ) fun tr ↦ ?_
  by_cases ht : Cut.trajectory digestLands (window id (base z) (limit p)) tr = 0
  · have hz := (hF tr).trans_eq (wt_scannedₙ p A w u m z σ hf tr)
    rw [ht, zero_mul] at hz
    rw [nonpos_iff_eq_zero.mp hz, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  obtain ⟨b, hb⟩ := make_page p (A u) (w u) H (hc u) m z tr (trajectory_support ht)
  let r : Page := ⟨m, z, tr, b⟩
  refine (h r rfl rfl hb).trans ?_
  have hw := wt_scannedₙ p A w u m z σ hf tr
  change Cut.reserve (T.expect (res cap') (seenₙ (pushAt j u r)) fun d ↦
      evₙ p A w H (pushAt j u r) d (scannedₙ p A w u m z σ tr))
    (T.expect (res cap') (seenₙ (pushAt j u r)) (rateₙ6 p) *
      Cut.wt (scannedₙ p A w u m z σ tr)) (Cut.wt (scannedₙ p A w u m z σ tr)) _ _ ≤ _
  rw [seenₙ_pushAt, hres]
  refine Cut.reserve_mono ?_ ?_ hw.le le_rfl le_rfl
  · exact expect_scannedₙ_fresh p A w H j u r hA σ hf T _ _
  · rw [hw, mul_left_comm]
    rfl

end book

section final

variable {Q : Type} {T : Tapes n (@ForsPrice.View p.params)} {res : (Q → ℕ) → T.Res}
  {v : @Worldₙ p.params n}

/-- **The continuation of a page.** If only the page's reply has a nonzero post-state, that
post-state is stable for the journal vector `j'` and its event mass is below that of the scanned
state at every completion, then the continuation of the page is within the bound of `j'` at the
scanned state. -/
theorem first_final (c : ℝ≥0∞) (k : ℕ) (cap' : Q → ℕ) (j' : BookH p n) (u : Fin n)
    (r : @Page p.params) {B E : QReg} (e : B ≃ U × E) (σ : SubState (B × BookD p n))
    (kk : Resp → SubState ((U × E) × BookD p n) → ℝ≥0∞) (hk : ∀ a, Cut.Payoff (kk a))
    (hu : letI := p.params; ∀ a, a ≠ pageReply p (A u) (restrict v u) r →
      ((tailRunₙ p A v u e r.scan).post
        (scannedₙ p A (restrict v) u r.msg r.word σ r.scan) a).matrix = 0)
    (hm : letI := p.params; ∀ d, Cut.mass (A := QReg.of (U × E)) (eventₙ p A (restrict v) H j' d)
      ((tailRunₙ p A v u e r.scan).post (scannedₙ p A (restrict v) u r.msg r.word σ r.scan)
        (pageReply p (A u) (restrict v u) r)) ≤
      Cut.mass (eventₙ p A (restrict v) H j' d) (scannedₙ p A (restrict v) u r.msg r.word σ r.scan))
    (hh : letI := p.params; kk (pageReply p (A u) (restrict v u) r)
      ((tailRunₙ p A v u e r.scan).post (scannedₙ p A (restrict v) u r.msg r.word σ r.scan)
        (pageReply p (A u) (restrict v u) r)) ^ (2⁻¹ : ℝ) ≤
      (bookOf p A (restrict v) H T res).bound (A := QReg.of (U × E)) c j' k cap'
        ((tailRunₙ p A v u e r.scan).post (scannedₙ p A (restrict v) u r.msg r.word σ r.scan)
          (pageReply p (A u) (restrict v u) r))) :
    letI := p.params; residualₙ p A v u e r.msg r.word σ kk r.scan ^ (2⁻¹ : ℝ) ≤
      (bookOf p A (restrict v) H T res).bound c j' k cap'
        (scannedₙ p A (restrict v) u r.msg r.word σ r.scan) := by
  let _ := p.params
  let a := pageReply p (A u) (restrict v u) r
  have ho (b) (hb : b ≠ a) : kk b ((tailRunₙ p A v u e r.scan).post
      (scannedₙ p A (restrict v) u r.msg r.word σ r.scan) b) = 0 := by
    refine nonpos_iff_eq_zero.mp (((hk b).le _).trans ?_)
    simp only [Cut.wt, hu b hb, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero, le_refl]
  let τ := scannedₙ p A (restrict v) u r.msg r.word σ r.scan
  have hw : Cut.wt ((tailRunₙ p A v u e r.scan).post τ a) ≤ Cut.wt τ :=
    le_trans (le_tsum (f := fun b ↦ Cut.wt ((tailRunₙ p A v u e r.scan).post τ b)) a)
      (Cut.sumPost _ _)
  change (∑' b, kk b ((tailRunₙ p A v u e r.scan).post τ b)) ^ (2⁻¹ : ℝ) ≤ _
  rw [tsum_eq_single a ho]
  exact hh.trans (Cut.reserve_mono (Tapes.expect_mono hm) (mul_le_mul' le_rfl hw) hw le_rfl
    le_rfl)

end final

section request

/-- **A first request**, given the terminal state law of the continuation of every valid page
on a stable state: only the page's reply survives, its post-state is stable for the journal
vector pushed at `u`, and its event mass is below that of the scanned state. -/
theorem first_request {p : Profile} {n : ℕ} {A : Fin n → Word} {v : @Worldₙ p.params n}
    {H : Address → DigestResponse} (hA : Function.Injective A) (hc : Committed p A (@restrict p.params n v) H)
    {c : ℝ≥0∞} {Q : Type} {T : Tapes n (@ForsPrice.View p.params)} {res : (Q → ℕ) → T.Res}
    {u : Fin n} {m : Req} {cap cap' : Q → ℕ} {j : BookH p n} {cl : BookC n} {B : QReg}
    {ρ : SubState (B × BookD p n)} {E : QReg} {e : B ≃ U × E} {k : ℕ}
    (hm : cl.2 (u, m) = none)
    (hfin : letI := p.params; ∀ (σ : SubState (B × BookD p n)) (r : Page),
      Stableₙ p A (restrict v) H j σ → pageValid p (A u) (restrict v u) H r →
      (∀ a, a ≠ pageReply p (A u) (restrict v u) r →
        ((tailRunₙ p A v u e r.scan).post
          (scannedₙ p A (restrict v) u r.msg r.word σ r.scan) a).matrix = 0) ∧
      Stableₙ (B := QReg.of (U × E)) p A (restrict v) H (pushAt j u r) ((tailRunₙ p A v u e r.scan).post
          (scannedₙ p A (restrict v) u r.msg r.word σ r.scan) (pageReply p (A u) (restrict v u) r)) ∧
      ∀ d, Cut.mass (A := QReg.of (U × E)) (eventₙ p A (restrict v) H (pushAt j u r) d)
        ((tailRunₙ p A v u e r.scan).post (scannedₙ p A (restrict v) u r.msg r.word σ r.scan)
          (pageReply p (A u) (restrict v u) r)) ≤
        Cut.mass (eventₙ p A (restrict v) H (pushAt j u r) d)
          (scannedₙ p A (restrict v) u r.msg r.word σ r.scan)) :
    AtRequest p A v H c T res u m cap cap' j cl ρ E e k := by
  intro hr hres hv f hf ih
  obtain ⟨hl, hs⟩ := hv
  let _ := p.params
  change (keyedIssue (Keyed.request (oracleₙ n) v (issueAt p A v) u m E e)
      (clearTest p A v B (u, m)) (u, m) cl.2 ρ
      fun t' a τ ↦ f (cl.1 ++ [(u, m, a)], t') a τ) ^ (2⁻¹ : ℝ) ≤ _
  unfold keyedIssue
  rw [hm]
  refine le_trans (Compare.root_mono (avg_le
    (c := ((bookOf p A (restrict v) H T res).bound c j k cap ρ) ^ 2) fun z ↦ ?_))
    (Stopped.Grades.rpow_inv_two_sq _).le
  have hfz := readyₙ_clear p A (restrict v) u m z ρ
  have hi := stableₙ_retain hA u m z (hl.fresh hm) ρ hs
  have hk : ∀ a, Cut.Payoff fun τ ↦
      f (cl.1 ++ [(u, m, a)], Function.update cl.2 (u, m) (some z)) a τ := fun a ↦ hf _ a
  rw [residual_sumₙ p A v u e m z _ hk]
  refine (Stopped.Grades.sq_rpow_inv_two _).symm.le.trans (pow_le_pow_left'
    ((first_trajectory hA hc hr hres j m z _ hfz _ (residual_leₙ p A v u e m z _ hk) ?_).trans
      (bound_retain c j k cap _ ρ)) 2)
  intro r hmr hwr hvr
  subst hmr hwr
  obtain ⟨hu, hst, hmv⟩ := hfin _ r hi hvr
  exact first_final c k cap' (pushAt j u r) u r e _ _ hk hu hmv
    (ih _ _ _ _ ⟨hl.push u r hvr hm, hst⟩)

/-- **The one-request law at a memo miss**: the concrete `GroupedRules.request` of `bookOf` for
any forecast completion, with the terminal state of every valid page's continuation. -/
theorem bookFirst {p : Profile} {n : ℕ} {A : Fin n → Word} {v : @Worldₙ p.params n}
    {H : Address → DigestResponse} (hA : Function.Injective A)
    (hc : Committed p A (@restrict p.params n v) H) {c : ℝ≥0∞} {Q : Type}
    {T : Tapes n (@ForsPrice.View p.params)} {res : (Q → ℕ) → T.Res} {u : Fin n} {m : Req}
    {cap cap' : Q → ℕ} {j : BookH p n} {cl : BookC n} {B : QReg} {ρ : SubState (B × BookD p n)}
    {E : QReg} {e : B ≃ U × E} {k : ℕ} (hm : cl.2 (u, m) = none) :
    AtRequest p A v H c T res u m cap cap' j cl ρ E e k :=
  first_request hA hc hm fun _ r hσ hv ↦
    let _ := p.params
    let h := page_completeₙ (e := e) hA hσ (extensionAt_pushAt j u r) hv
    ⟨h.unique, h.holds, h.move⟩

end request

end leanSphincs.QuantumGame.Multi.Shared

end
