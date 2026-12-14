module

public import Proof.Qrom.Assembly.JudgeStaged
public import Proof.Qrom.Assembly.Registry
public import Proof.Qrom.Assembly.Exposure
public import Proof.Qrom.Assembly.Predicted

@[expose] public section

/-!
# The terminal judge against the registry event

`judge_le` at `B = event p P w H j d`: its slices are up-closed and its fresh bound is
`rateH d = 2⁻¹⁴⁴ + price d`.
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
/-- **The terminal judge against the registry event `event p P w H j d`.** -/
theorem judge_le_event (d : Multiset (@ForsPrice.View p.params)) {N t : ℕ} (htn : t + 920 ≤ N)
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
    (oracle.run₂ .instruments (judge p P w o)).outcomeMeasure ρ Won ≤
      ((920 : ℕ) * (rateH d * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) +
        (QuantumRuntime.potential (hwProjector (event p P w H j d)) ρ.matrix +
          (920 : ℕ) * keepCost DigestResponse Address (rateH d) *
            ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal (readError DigestResponse Address 920 0 0) *
          ENNReal.ofReal ρ.matrix.trace.re := by
  let := p.params
  exact judge_le p P w o (event p P w H j d)
    (fun W m ↦ by unfold event; exact upClosed_slice_cellTargetBad W m)
    (rateH_ne_top d) (fun W m ↦ by unfold event; exact freshBound_badH _ _ _ _ _ _ _ _ _ _ d W m (N + 1))
    htn Inv I hx ρ hs hg

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
