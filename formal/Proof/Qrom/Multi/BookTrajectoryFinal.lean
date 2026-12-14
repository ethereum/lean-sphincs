module

public import Proof.Qrom.Multi.BookTrajectoryTail
public import Proof.Qrom.Multi.FinalStable
public import Proof.Quantum.StaticWave.Carrier

@[expose] public section

/-!
# The final state of one user's request

For a valid page `r` of user `u` on a stable book at `j`, and any extension `j'` of `j` by `r` at
`u` (a first request `pushAt j u r`, or a repeat on a recorded page with `j' = j`), the post-state
of the request continuation (`lastStateₙ`) satisfies `FinalStateₙ` (`page_completeₙ`):

* `unique`: only the page's reply has a nonzero post-state;
* `holds`: that post-state is stable at `j'`: the label moves by the stamp of the page's batch
  (`last_hardwareₙ`, `moved_hardwareₙ`), and the rest of the book survives (`stable_tailₙ`);
* `move`: the event of `j'` at every completed disclosure does not grow from the scanned substate
  (`last_massₙ`, `moved_eventₙ`): the stamped cells are installed at `j'`.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom Qrom.Assembly Qrom.Assembly.Trial Qrom.Assembly.Staged
open scoped ENNReal

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n) (H : Qrom.Digests)
  {B E : QReg} (e : B ≃ U × E) (ρ : SubState (B × (@oracleₙ p.params n).D))
  (j' : Fin n → @Journal p.params) (u : Fin n) (r : @Page p.params)

/-- **The final state of a request**: only the reply survives, it is stable at `j'` and the event
of `j'` does not grow from the scanned substate. -/
structure FinalStateₙ : Prop where
  unique : letI := p.params
    ∀ a, a ≠ pageReply p (A u) (restrict w u) r → (lastStateₙ p A w u e r ρ a).matrix = 0
  holds : letI := p.params
    Stableₙ (B := QReg.of (U × E)) p A (restrict w) H j'
      (lastStateₙ p A w u e r ρ (pageReply p (A u) (restrict w u) r))
  move : letI := p.params
    ∀ d, StaticWave.Cut.mass (A := QReg.of (U × E)) (eventₙ p A (restrict w) H j' d)
        (lastStateₙ p A w u e r ρ (pageReply p (A u) (restrict w u) r)) ≤
      StaticWave.Cut.mass (eventₙ p A (restrict w) H j' d) (scannedPageₙ p A w u r ρ)

variable {p A w H e ρ j' u r} {j : Fin n → @Journal p.params}

theorem scanned_hardwareₙ (hi : letI := p.params; Stableₙ p A (restrict w) H j ρ) :
    letI := p.params
    Supp {s | Hardwareₙ p A (restrict w) j s.2.1} (scannedPageₙ p A w u r ρ).matrix :=
  letI := p.params
  (stableₙ_scanned u r.msg r.word ρ hi r.scan).hw

/-- **The hardware of the extension** on every post-state of the request. -/
theorem last_hardwareₙ (hA : Function.Injective A)
    (hi : letI := p.params; Stableₙ p A (restrict w) H j ρ)
    (hx : letI := p.params; ExtensionAt j j' u r)
    (hv : letI := p.params; pageValid p (A u) (restrict w u) H r) (a : Resp) :
    letI := p.params
    Supp {s | Hardwareₙ p A (restrict w) j' s.2.1} (lastStateₙ p A w u e r ρ a).matrix := by
  let _ := p.params
  refine StaticWave.Cut.support_of_mass (N := (U × E) × (oracleₙ n).D) (q := Prod.snd)
    (F := {s : Storeₙ n | Hardwareₙ p A (restrict w) j' s.2.1})
    (lastStateₙ p A w u e r ρ a).posSemidef (nonpos_iff_eq_zero.mp ?_)
  refine (tailRunₙ_post_mass_le p A w u e H r hv _ (scanned_secInvₙ p A w u H r hA hi) a
    {s | Hardwareₙ p A (restrict w) j s.2.1} ∅ {s | Hardwareₙ p A (restrict w) j' s.2.1}ᶜ
    (StaticWave.Cut.mass_of_support (scanned_hardwareₙ hi))
    (fun s hs s' he hy ↦ (hy (moved_hardwareₙ hA hx (s := s) (s' := s') hs he)).elim)).trans ?_
  rw [Set.preimage_empty]
  exact (Deploy.diagMass_empty' (scannedPageₙ p A w u r ρ).matrix).le

/-- **The event of the extension does not grow** through the request. -/
theorem last_massₙ (hA : Function.Injective A)
    (hi : letI := p.params; Stableₙ p A (restrict w) H j ρ)
    (hx : letI := p.params; ExtensionAt j j' u r)
    (hv : letI := p.params; pageValid p (A u) (restrict w u) H r) (a : Resp)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    StaticWave.Cut.mass (A := QReg.of (U × E)) (eventₙ p A (restrict w) H j' d)
        (lastStateₙ p A w u e r ρ a) ≤
      StaticWave.Cut.mass (eventₙ p A (restrict w) H j' d) (scannedPageₙ p A w u r ρ) := by
  let _ := p.params
  refine (StaticWave.Cut.mass_diag (A := QReg.of (U × E)) (eventₙ p A (restrict w) H j' d)
    (lastStateₙ p A w u e r ρ a)).le.trans (le_trans ?_
      (StaticWave.Cut.mass_diag (A := B) (eventₙ p A (restrict w) H j' d) (scannedPageₙ p A w u r ρ)).ge)
  exact tailRunₙ_post_mass_le p A w u e H r hv _ (scanned_secInvₙ p A w u H r hA hi) a
    {s | Hardwareₙ p A (restrict w) j s.2.1} (eventₙ p A (restrict w) H j' d)
    (eventₙ p A (restrict w) H j' d) (StaticWave.Cut.mass_of_support (scanned_hardwareₙ hi))
    (fun s _ s' he ↦ moved_eventₙ hA hx (s := s) (s' := s') he d)

/-- **A valid page completes its request** at every extension of the journals by the page. -/
theorem page_completeₙ (hA : Function.Injective A)
    (hi : letI := p.params; Stableₙ p A (restrict w) H j ρ)
    (hx : letI := p.params; ExtensionAt j j' u r)
    (hv : letI := p.params; pageValid p (A u) (restrict w u) H r) :
    FinalStateₙ p A w H e ρ j' u r := by
  let _ := p.params
  exact ⟨fun _ ha ↦ tailRunₙ_post_eq_zero p A w u e H r hv _ (scanned_secInvₙ p A w u H r hA hi) ha,
    stable_tailₙ r ρ _ hi hx (last_hardwareₙ hA hi hx hv _),
    last_massₙ hA hi hx hv _⟩

end leanSphincs.QuantumGame.Multi.Shared

end
