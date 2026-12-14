module

public import Proof.Qrom.Multi.Joint
public import Proof.Quantum.Parallel.Transfer
public import Proof.Qrom.Parallel.Program

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private StaticWave GraphSigner QuantumBridge Spec QuantumGame.Qrom
  QuantumGame.Qrom.Assembly Coordinates Chunks _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Parallel Support
open scoped ENNReal Kronecker ComplexOrder

variable (p : Profile) {n : ℕ} {A : Fin n → Word} (hA : Function.Injective A)
    (m : Fin n → @Selector.Memory p.params)
    (y : QComp (@Circuitₙ p.params n) U U (Multi.Output n × Bool))

noncomputable def initialMass (real : Bool) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
  uavg fun w : Worldₙ n ↦
    let O := if real then runtime1R DigestResponse Address (rowsHwₙ p hA w) (∅,m) else
      runtimeR (X := DigestResponse) (Z := Address) (S := Coordₙ n) (∅,m)
    O.evalDistMap .instruments (realizeT w y) (SubState.basis ())
      (QuantumComp₂.leafEquiv U (Multi.Output n × Bool)).symm Won

/-- Transfer the *total* paid by all slots, but count only layer boundaries for
Cauchy–Schwarz. The read mass uses the tightened aggregate signing cap. -/
theorem compare_layers {P q B : ℕ}
    (hy : letI := p.params; Disc y ∅)
    (hs : letI := p.params; ∀ w : Worldₙ n, Safe (guardedAll A w (shakeBytes_profile p))
      (fun _ ↦ True) (realizeT w y) (hwEmpty _ _, ∅))
    (hd : letI := p.params; ∀ w : Worldₙ n, IFreeM.IsChargeBound (realizeT w y)
      (portCharge fun i ↦ if extCls DigestResponse Address (Labels n)
        (recSpec (Coordₙ n) (Fin n → Selector.Memory)) i then 0 else 1) (P*q))
    (hread : letI := p.params; ∀ w : Worldₙ n, IFreeM.IsChargeBound (realizeT w y)
      (portCharge fun i ↦ if Mass.readPort (X := DigestResponse) (Z := Address) (S := Coordₙ n)
        (M' := Fin n → Selector.Memory) i then 1 else 0) (readCount p n B))
    (hg : letI := p.params; ∀ w : Worldₙ n, QuantumGame.Qrom.Parallel.Groups P q w y) :
    initialMass p hA m y true ≤ (initialMass p hA m y false ^ (2⁻¹ : ℝ) +
      hiddenAmp p n B P q)^2 := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  have hm := joint_mass p hA m y hy hs hd hread
  choose x hex hc using hg
  have hq (w : Worldₙ n) : IFreeM.IsChargeBound (x w) (portCharge fun i ↦
      if roundCls DigestResponse Address (Coordₙ n) (Fin n → Selector.Memory) P i then 0 else 1) q := by
    have he : QuantumGame.Qrom.Parallel.clock (X := DigestResponse) (Z := Address) (S := Coordₙ n)
        (M := Fin n → Selector.Memory) (N := P) 1 = fun i ↦
        if roundCls DigestResponse Address (Coordₙ n) (Fin n → Selector.Memory) P i then 0 else 1 := by
      funext i
      cases i <;> rfl
    simpa only [he, Nat.one_mul] using hc w 1
  let f := (QuantumComp₂.leafEquiv U (Multi.Output n × Bool)).symm
  let r := runtimeR (X := DigestResponse) (Z := Address) (S := Coordₙ n) (∅,m)
  let t := roundR DigestResponse Address P (S := Coordₙ n) (∅,m)
  let σ := (SubState.basis ()).matrix ⊗ₖ r.init.matrix
  have hσ : σ.PosSemidef := (SubState.basis ()).posSemidef.kronecker r.init.posSemidef
  let cls := extCls DigestResponse Address (Labels n)
    (recSpec (Coordₙ n) (Fin n → Selector.Memory))
  have hl : uavg (fun w ↦ t.totalWeight .instruments
      (roundLaneMass (Coordₙ n) (Fin n → Selector.Memory) P (rowSetₙ p hA w) ∅ ∅) (x w) σ) ≤
      ↑(P*q) * Mass.hiddenRate := by
    refine (uavg_mono ?_).trans hm.1
    intro w
    exact (transfer (∅,m) (rowSetₙ p hA w) ∅ ∅ (fun i ↦ cls i = false) (x w) hσ).trans_le
      (by rw [hex]; exact le_rfl)
  have hr : uavg (fun w ↦ t.totalWeight .instruments
      (roundReadMass P (rowSetₙ p hA w) ∅ ∅) (x w) σ) ≤
      readCount p n B * Mass.hiddenRate := by
    refine (uavg_mono ?_).trans hm.2
    intro w
    exact (transfer (∅,m) (rowSetₙ p hA w) ∅ ∅ (fun i ↦ cls i = true) (x w) hσ).trans_le
      (by rw [hex]; exact le_rfl)
  have h := uavg_win_round1R_le_total .instruments P (rowsHwₙ p hA) (rowSetₙ p hA)
    (fun _ ↦ ∅) (fun _ ↦ ∅) (row_coversₙ p hA) (∅,m) x (fun _ ↦ SubState.basis ())
    (fun _ ↦ f) (E := Won) MeasurableSpace.measurableSet_top q hq _ _ hl hr
  rw [add_assoc, layer_cost p n B P q] at h
  refine (uavg_mono ?_).trans (h.trans (pow_le_pow_left' (add_le_add
    (ENNReal.rpow_le_rpow (uavg_mono ?_) (by positivity)) le_rfl) 2))
  · intro w
    exact (congrArg (fun μ ↦ μ Won) ((congrArg
      (fun y ↦ (runtime1R DigestResponse Address (rowsHwₙ p hA w) (∅,m)).evalDistMap .instruments
        y (SubState.basis ()) f) (hex w).symm).trans
          (evalDistMap_seqBatch_runtime1R _ _ _ _ _))).le
  · intro w
    exact (congrArg (fun μ ↦ μ Won) ((evalDistMap_seqBatch_runtimeR (∅,m) (x w)
      (SubState.basis ()) f).symm.trans (congrArg (fun y ↦ r.evalDistMap .instruments y
        (SubState.basis ()) f) (hex w)))).le

end leanSphincs.QuantumGame.Multi.Shared
