module

public import Proof.Qrom.Multi.BookBase

@[expose] public section

/-!
# Local operations keep the book of `n` users

A framed local instrument of the adversary touches only its workspace: the stable register
survives (`stableₙ_prim`) and the fitted journals are kept, and the aggregate bank contracts:
every completed event contracts under the
instrument (`Cut.mass_frame`) and the completion average follows (`tapeBank_instrument`). This is
the `prim` law of `GroupedRules` for both forecasts.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge Qrom.Assembly Qrom.Assembly.Staged
  StaticWave.Cut
open scoped ENNReal

variable {p : Profile} {n : ℕ} {A : Fin n → Word} {w : Fin n → @Staged.World p.params}
  {H : Address → DigestResponse} {B : QReg}

variable {Q : Type} (T : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → T.Res)

/-- **The local law** (`GroupedRules.prim`): a framed local instrument keeps validity at every
outcome and contracts the aggregate bank. -/
theorem bookOf_prim (o : LocalSig.instruments.{0}.Op B) (j : BookH p n) (cl : BookC n)
    (cap : Q → ℕ) (ρ : SubState (B × BookD p n)) (hv : (bookOf p A w H T res).valid j cl cap ρ) :
    let d := (LocalSig.Interp.instruments o).frame (BookD p n)
    (∀ b, (bookOf p A w H T res).valid (A := LocalSig.instruments.next o b) j cl cap
        (d.post ρ b)) ∧
      (∑' b, (bookOf p A w H T res).bank (A := LocalSig.instruments.next o b) j cap
        (d.post ρ b)) ≤ (bookOf p A w H T res).bank j cap ρ := by
  let _ := p.params
  exact ⟨fun b ↦ ⟨hv.1, stableₙ_prim o ρ hv.2 b⟩,
    tapeBank_instrument T res seenₙ (evₙ p A w H) _ j cap ρ fun _ ↦ mass_frame _ ρ o⟩

end leanSphincs.QuantumGame.Multi.Shared

end
