module

public import Proof.Qrom.Multi.Comparison
public import Proof.Qrom.Multi.RankedAt

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec QuantumGame.Qrom
  QuantumGame.Qrom.Assembly Coordinates Chunks _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {n : ℕ}

section
variable [Params]

/-- The joint sampled coordinate vector in row/expansion coordinates. -/
noncomputable def assignment (n : ℕ) :
    Worldₙ n ≃ (Fin n → Table) × (Fin n × Graph.Act → DigestResponse) :=
  curryₙ.trans ((Equiv.piCongrRight fun _ ↦
    (splitEquiv fun _ : Graph.Act ↦ DigestResponse).symm).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).trans ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _).symm))))

theorem assignment_apply (w : Worldₙ n) :
    assignment n w = (fun u ↦ tab (restrict w u), rowsₙ w) := rfl

theorem restrict_assignment (T : Fin n → Table) (v : Fin n × Graph.Act → DigestResponse)
    (u : Fin n) : restrict ((assignment n).symm (T,v)) u = assign (Tagged.restrict v u) (T u) := rfl

theorem avg_assignment (F : (Fin n → Table) → (Fin n × Graph.Act → DigestResponse) → ℝ≥0∞) :
    (avg fun T ↦ avg fun v ↦ F T v) = avg fun w : Worldₙ n ↦
      F (fun u ↦ tab (restrict w u)) (rowsₙ w) := by
  rw [← avg_prod (fun t ↦ F t.1 t.2), ← avg_equiv (assignment n)]
  rfl

end

variable (p : Profile) {A : Fin n → Word} (hA : Function.Injective A)
    (m : Fin n → @Selector.Memory p.params)
    (y : (Fin n → Bases) → QComp (@Circuitₙ p.params n) U U (Multi.Output n × Bool))

noncomputable def uncut : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
  let r := runtimeR (X := DigestResponse) (Z := Address) (S := Coordₙ n) (∅,m)
  avg fun w : Worldₙ n ↦ avg fun R ↦
    r.evalDist₂ .instruments (realizeT w (y R)) (SubState.basis ()) Won

theorem avg_ideal : (avg fun R ↦ initialMass p hA m (y R) false) = uncut p m y := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  rw [uncut, avg_comm (fun w R ↦ _)]
  refine avg_congr fun R ↦ avg_congr fun w ↦ ?_
  erw [evalDist₂_eq_evalDistMap]
  rfl

theorem avg_real (F : (Fin n → Table) → (Fin n → Bases) →
      (Fin n × @Graph.Act p.params → DigestResponse) → ℝ≥0∞)
    (hf : letI := p.params
      letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
      ∀ w : Worldₙ n, ∀ R, F (fun u ↦ tab (restrict w u)) R (rowsₙ w) ≤
      (runtime1R DigestResponse Address (rowsHwₙ p hA w) (∅,m)).evalDist₂ .instruments
        (realizeT w (y R)) (SubState.basis ()) Won) :
    (avg fun T ↦ avg fun R ↦ avg fun v ↦ F T R v) ≤ avg fun R ↦ initialMass p hA m (y R) true := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  rw [avg_comm]
  refine avg_mono fun R ↦ ?_
  rw [avg_assignment (fun T v ↦ F T R v)]
  refine avg_mono fun w ↦ (hf w R).trans_eq ?_
  erw [evalDist₂_eq_evalDistMap]
  rfl

theorem hidden_shift {P q B : ℕ} {w : ℝ≥0∞}
    (hr : w ≤ avg fun R ↦ initialMass p hA m (y R) true)
    (hc : ∀ R, initialMass p hA m (y R) true ≤
      (initialMass p hA m (y R) false ^ (2⁻¹ : ℝ) + hiddenAmp p n B P q)^2) :
    w ^ (2⁻¹ : ℝ) ≤ uncut p m y ^ (2⁻¹ : ℝ) + hiddenAmp p n B P q := by
  rw [← avg_ideal p hA m y]
  exact (Compare.root_mono hr).trans (Compare.avg_shift _ _ _ fun R ↦
    Curves.root_le_of_le_sq (hc R))

end leanSphincs.QuantumGame.Multi.Shared
