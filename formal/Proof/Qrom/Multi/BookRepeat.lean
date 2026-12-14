module

public import Proof.Qrom.Multi.IssueLaw
public import Proof.Qrom.Multi.Commit
public import Proof.Qrom.Multi.BookTrajectoryFinal

@[expose] public section

/-!
# The repeat law of the concrete book

A request `(u, m)` whose memo already holds a word `z` runs the actual signer on `z` without a
projection. On a valid book the word is that of a page `r` of `u` (`Fitsₙ.used`); the scan is
forced to `r`'s transcript (`scannedₙ_page_fixed`) with its whole weight, and the continuation to
`r`'s reply (`page_completeₙ`). The journals stay, the log receives the real reply again
(`Fitsₙ.reuse`); the event does not grow through the scan (`scannedₙ_repeat`) nor through the
continuation, and the unused forecast head is discarded (`tapeBank_step_le`).

* `issAt_hit`: a memo hit is the actual signer on the recorded word, logged.
* `bookOf_bound_step`: the bound at the stepped residual after a repeat.
* `bookRepeat`: the `AtRequest` law at a memo hit, for any forecast completion.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave Spec Security _root_.Quantum _root_.Quantum.Qrom StaticWave.Cut
  Qrom.Assembly Qrom.Assembly.Staged
open scoped ENNReal

variable {p : Profile} {n : ℕ}

/-- **A memo hit runs the signer on the recorded word**, without projection, and logs its
response. -/
theorem issAt_hit (A : Fin n → Word) (v : @Worldₙ p.params n) {u : Fin n} {m : Req} {E : QReg}
    {B : QReg} (e : B ≃ U × E) (cl : Ctx n) (ρ : SubState (B × BookD p n))
    (f : BookC n → Resp → SubState (QReg.of (U × E) × BookD p n) → ℝ≥0∞) {z : Word}
    (hm : cl.2 (u, m) = some z) :
    issAt p A v u m E e cl ρ f = ∑' a, f (cl.1 ++ [(u, m, a)], cl.2) a
      ((letI := p.params; Keyed.request (oracleₙ n) v (issueAt p A v) u m E e z).post ρ a) := by
  unfold issAt keyedIss keyedIssue
  rw [hm]

/-- **The bound after a memo hit**: the residual is stepped, the record is unchanged, and the event
masses and the weight do not grow. -/
theorem bookOf_bound_step {A : Fin n → Word} {w : Fin n → @Staged.World p.params} {H : Qrom.Digests}
    {Q : Type} {T : Tapes n (@ForsPrice.View p.params)} {res : (Q → ℕ) → T.Res} {u : Fin n}
    {cap cap' : Q → ℕ} (hr : T.Allows (res cap) u) (hs : res cap' = T.step (res cap) u)
    (c : ℝ≥0∞) (j : BookH p n) (k : ℕ) {B B' : QReg} {ρ : SubState (B × BookD p n)}
    {τ : SubState (B' × BookD p n)} (hev : ∀ d, evₙ p A w H j d τ ≤ evₙ p A w H j d ρ)
    (hw : wt τ ≤ wt ρ) :
    (bookOf p A w H T res).bound c j k cap' τ ≤ (bookOf p A w H T res).bound c j k cap ρ := by
  unfold ReserveBook.bound
  refine reserve_mono ?_ (mul_le_mul' (tapeRate_step_le rateₙ6_mono hr hs) hw) hw le_rfl le_rfl
  exact (tapeBank_step_le hr hs (evₙ_mono j τ)).trans (tapeBank_le_of _ _ _ _ hev)

/-- **The repeat law** (`GroupedRules.request` at a memo hit): the recorded word belongs to a page
of `u`, the scan is forced to that page's transcript and the continuation to the page's reply. The
journals are unchanged, the log receives the real reply again, and the bank, the rate and the
weight do not grow while the residual is stepped. -/
theorem bookRepeat {p : Profile} {n : ℕ} {A : Fin n → Word} {v : @Worldₙ p.params n}
    {H : Qrom.Digests} (hA : Function.Injective A) (_hc : Committed p A (@restrict p.params n v) H)
    {c : ℝ≥0∞} {Q : Type} {T : Tapes n (@ForsPrice.View p.params)} {res : (Q → ℕ) → T.Res}
    {u : Fin n} {m : Req} {cap cap' : Q → ℕ} {j : BookH p n} {cl : BookC n} {B : QReg}
    {ρ : SubState (B × BookD p n)} {E : QReg} {e : B ≃ U × E} {k : ℕ} {z : Word}
    (hm : cl.2 (u, m) = some z) : AtRequest p A v H c T res u m cap cap' j cl ρ E e k := by
  let _ := p.params
  intro hr hres hv f hf ih
  obtain ⟨hfit, hst⟩ := hv
  obtain ⟨r, hrj, rfl, rfl⟩ := hfit.used hm
  have hval : pageValid p (A u) (restrict v u) H r := hfit.pages hrj
  have hF := page_completeₙ (e := e) hA hst (extensionAt_self hrj) hval
  rw [issAt_hit A v e cl ρ f hm, residual_sumₙ p A v u e _ _ ρ fun a ↦ hf _ a]
  rw [tsum_eq_single r.scan fun tr hne ↦ le_antisymm ((residual_leₙ p A v u e _ _ ρ
    (fun a ↦ hf _ a) tr).trans (by simp [wt, scannedₙ_page_fixed hrj hval.1 ρ hst tr hne]))
    zero_le]
  unfold residualₙ
  rw [tsum_eq_single (pageReply p (A u) (restrict v u) r) fun a ha ↦ le_antisymm
    (((hf _ a).le _).trans (by erw [wt, hF.unique a ha]; simp)) zero_le]
  refine (ih _ _ j _ ⟨hfit.reuse hrj, hF.holds⟩).trans (bookOf_bound_step hr hres c j k
    (fun d ↦ (hF.move d).trans (scannedₙ_repeat p A (restrict v) H j u r d hA hrj ρ)) ?_)
  exact ((le_tsum _ _).trans (sumPost _ _)).trans_eq (wt_scannedₙ_page hrj hval.1 ρ hst)

end leanSphincs.QuantumGame.Multi.Shared

end
