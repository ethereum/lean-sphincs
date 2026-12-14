module

public import Proof.Qrom.Multi.BookBase
public import Proof.Qrom.Multi.LeafStable
public import Proof.Qrom.Multi.Factor
public import Proof.Qrom.Multi.Valuation

@[expose] public section

/-!
# The terminal rule of the grouped induction for the concrete books

At a leaf of the source tree the valuation is the selected user's verifier on the output branch
(`suffixAt`), with the log attached by the source valuation. On a valid record (`Fitsₙ` for the
log and memo, `Stableₙ` register) and committed trials, the global terminal bound `terminalₙ`
holds at the current disclosures; terminal domination (`mass_le_bank`, `rateₙ6_le_rate`) passes
to the forecast bank and rate of **any** completion. Hence `GroupedRules.leaf` for `bookOf T res`,
in particular for the pooled and the separate book (`poolBook_leaf`, `sepBook_leaf`), at every
layer coefficient `c`: the verifier coefficient `4096` and the fixed amplitude `2⁻⁴⁴` are paid
once on the aggregate event.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge Qrom.Assembly Qrom.Assembly.Staged
  StaticWave.Cut
open scoped ENNReal

attribute [local instance] labelsDec

variable {p : Profile} {n : ℕ} {A : Fin n → Word}
  {H : Qrom.Digests}

variable (p A) (w' : @Worldₙ p.params n)

/-- **The terminal rule for the book of any forecast completion.** -/
theorem bookOf_leaf (hA : Function.Injective A) (hc : letI := p.params; Committed p A (restrict w') H) {Q : Type}
    (T : letI := p.params; Tapes n ForsPrice.View) (res : (Q → ℕ) → T.Res) (c : ℝ≥0∞)
    (sg : letI := p.params; Word → Fin n → Answer (Circuitₙ n))
    (G : ∀ B : QReg, Keyed.Key n → Word → Set (B × (@oracleₙ p.params n).D)) (P : ℕ) :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    ∀ {B : QReg} (x : QuantumComp₂.Leaf U (Forgery n) B) (j : BookH p n) (cl : BookC n)
      (cap : Q → ℕ) (ρ : SubState (B × BookD p n)),
      (bookOf p A (restrict w') H T res).valid j cl cap ρ →
      value hPort (oracleₙ n) w' sg (suffixAt p A w') Won G P (.pure x) cl ρ ^ (2⁻¹ : ℝ) ≤
        (bookOf p A (restrict w') H T res).bound c j 0 cap ρ := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  intro B x j cl cap ρ hv
  obtain ⟨rfl, f⟩ := x
  obtain ⟨hf, hs⟩ := hv
  have h := terminalₙ p A (restrict w') H j hA (f, cl.1) (memoAt cl.2 f.1) (hc f.1) (hf f.1) ρ
    (stable_support hA hs)
  refine h.trans (reserve_mono (mass_le_bank j cap ρ)
    (mul_le_mul' (rateₙ6_le_rate j cap) le_rfl) le_rfl ?_ le_rfl)
  rw [bookOf_verify, Nat.cast_zero, zero_mul, add_zero]
  norm_num

/-- **The terminal rule of the pooled book.** -/
theorem poolBook_leaf (hA : Function.Injective A) (hc : letI := p.params; Committed p A (restrict w') H)
    (c : ℝ≥0∞) (sg : letI := p.params; Word → Fin n → Answer (Circuitₙ n))
    (G : ∀ B : QReg, Keyed.Key n → Word → Set (B × (@oracleₙ p.params n).D)) (P : ℕ) :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    ∀ {B : QReg} (x : QuantumComp₂.Leaf U (Forgery n) B) (j : BookH p n) (cl : BookC n)
      (cap : Unit → ℕ) (ρ : SubState (B × BookD p n)),
      (poolBook p A (restrict w') H).valid j cl cap ρ →
      value hPort (oracleₙ n) w' sg (suffixAt p A w') Won G P (.pure x) cl ρ ^ (2⁻¹ : ℝ) ≤
        (poolBook p A (restrict w') H).bound c j 0 cap ρ :=
  bookOf_leaf p A w' hA hc _ _ c sg G P

/-- **The terminal rule of the separate book.** -/
theorem sepBook_leaf (hA : Function.Injective A) (hc : letI := p.params; Committed p A (restrict w') H)
    (c : ℝ≥0∞) (sg : letI := p.params; Word → Fin n → Answer (Circuitₙ n))
    (G : ∀ B : QReg, Keyed.Key n → Word → Set (B × (@oracleₙ p.params n).D)) (P : ℕ) :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    ∀ {B : QReg} (x : QuantumComp₂.Leaf U (Forgery n) B) (j : BookH p n) (cl : BookC n)
      (cap : Fin n → ℕ) (ρ : SubState (B × BookD p n)),
      (sepBook p A (restrict w') H).valid j cl cap ρ →
      value hPort (oracleₙ n) w' sg (suffixAt p A w') Won G P (.pure x) cl ρ ^ (2⁻¹ : ℝ) ≤
        (sepBook p A (restrict w') H).bound c j 0 cap ρ :=
  bookOf_leaf p A w' hA hc _ _ c sg G P

end leanSphincs.QuantumGame.Multi.Shared

end
