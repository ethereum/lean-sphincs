module

public import Proof.Qrom.Multi.BookBase
public import Proof.Qrom.Multi.SerialValue

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave Spec Security _root_.Quantum _root_.Quantum.Qrom StaticWave.Cut
open scoped ENNReal

/-- One tagged request, before specializing the capacity update to either policy. -/
def AtRequest (p : Profile) {n : ℕ} (A : Fin n → Word) (v : @Worldₙ p.params n)
    (H : Qrom.Digests) (c : ℝ≥0∞) {Q : Type} (T : Tapes n (@ForsPrice.View p.params))
    (res : (Q → ℕ) → T.Res) (u : Fin n) (m : Req) (cap cap' : Q → ℕ)
    (j : BookH p n) (cl : BookC n) {B : QReg} (ρ : SubState (B × BookD p n))
    (E : QReg) (e : B ≃ U × E) (k : ℕ) : Prop :=
  let book := bookOf p A (@restrict p.params n v) H T res
  T.Allows (res cap) u → res cap' = T.step (res cap) u → book.valid j cl cap ρ →
    ∀ f : BookC n → Resp → SubState (QReg.of (U × E) × BookD p n) → ℝ≥0∞,
      (∀ cl' r, Payoff (f cl' r)) →
      (∀ cl' r j' τ, book.valid j' cl' cap' τ → f cl' r τ ^ (2⁻¹ : ℝ) ≤ book.bound c j' k cap' τ) →
      issAt p A v u m E e cl ρ f ^ (2⁻¹ : ℝ) ≤ book.bound c j k cap ρ

end leanSphincs.QuantumGame.Multi.Shared
