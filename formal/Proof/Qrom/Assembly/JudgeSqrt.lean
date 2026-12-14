module

public import Proof.Qrom.Assembly.JudgeClose

@[expose] public section

/-!
# The terminal judge in square-root form

`√(winning mass) ≤ √(potential of event) + 2¹²·√(6·rateH d·tr ρ) + 2⁻⁴⁴·√(tr ρ)`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates PriorGrade QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid IPFunctor OracleSpec Qrpm.Judge
  JudgeLeaf JudgeRead
open scoped ENNReal Kronecker ComplexOrder

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests) (j : @Journal p.params)
  (o : Output)

open scoped Classical in
/-- **The terminal judge in square-root form against the registry event.** -/
theorem judge_sqrt_event (d : Multiset (@ForsPrice.View p.params)) {N t : ℕ} (htn : t + 920 ≤ N)
    (Inv : Hw DigestResponse Address × (Finset (@Coord p.params) × @Selector.Memory p.params) →
      Prop) (I : @Store p.params → Prop)
    (hx : letI := p.params
      Held (T := recSpec (@Coord p.params) (@Selector.Memory p.params))
        (LeafGoodD (event p P w H j d) Inv I Won 920 0 0) (judge p P w o) [])
    (ρ : SubState (U × @Store p.params))
    (hs : QuerySupportedOn (fun m : U × @Store p.params ↦ m.2) {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ compressReg DigestResponse Address
        (Finset (@Coord p.params) × @Selector.Memory p.params)) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × @Store p.params ↦ dbGrade m.2.1) (Set.Iic t) ρ.matrix) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    ((oracle.run₂ .instruments (judge p P w o)).outcomeMeasure ρ Won) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential (hwProjector (event p P w H j d)) ρ.matrix) ^ (2⁻¹ : ℝ) +
        4096 * (6 * rateH d * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) +
        (2 ^ 44 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) := by
  let := p.params
  let : MeasurableSpace (Output × Bool) := ⊤
  have h := judge_le_event p P w H j o d htn Inv I hx ρ hs hg
  have hk : keepCost DigestResponse Address (rateH d) =
      rateH d + (2 / (Fintype.card DigestResponse : ℝ≥0∞) + 2 / (Fintype.card Address : ℝ≥0∞)) := by
    unfold keepCost
    ring
  rw [hk] at h
  exact JudgeClose.close _ JudgeClose.two_mul_half JudgeClose.small_a JudgeClose.small_c h

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
