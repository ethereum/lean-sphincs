module

public import Proof.Qrom.Parallel.Ranked
public import Proof.Quantum.Parallel.Transfer

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec
  _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid _root_.Quantum.Parallel
open scoped ENNReal Kronecker ComplexOrder

variable (p : Profile) (a : Word) (R : Bases) (m : @Selector.Memory p.params)
  {P q : ℕ}

abbrev layerProgram (p : Profile) (P : ℕ) :=
  letI := p.params
  World → QComp (roundSpec DigestResponse Address Coord Selector.Memory P) U U (Output × Bool)

/-- The real and ideal endpoint games both use the same expansion. Replace the two
scalar weights by their layer totals *before* applying the depth bound to the latter. -/
theorem compare_layers {b : Adversary OnlyH} (hb : Bounded b (P*q) p.limit) (x : layerProgram p P)
    (hex : letI := p.params; ∀ w, seqBatch (x w) = realizeT w (programmed p a R b))
    (hq : letI := p.params; ∀ w, IFreeM.IsChargeBound (x w) (portCharge fun i ↦
      if roundCls DigestResponse Address Coord Selector.Memory P i then 0 else 1) q) :
    initialWin p a R m b true ≤
      (initialWin p a R m b false ^ (2⁻¹ : ℝ) + Parallel.hidden p P q) ^ 2 := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  have hm := joint_mass p a R m hb
  let f := (QuantumComp₂.leafEquiv U (Output × Bool)).symm
  let r := runtimeR (X := DigestResponse) (Z := Address) (S := Coord) (∅,m)
  let t := roundR DigestResponse Address P (S := Coord) (∅,m)
  let σ := (SubState.basis ()).matrix ⊗ₖ r.init.matrix
  have hσ : σ.PosSemidef := (SubState.basis ()).posSemidef.kronecker r.init.posSemidef
  let cls := extCls DigestResponse Address (Finset Coord × Selector.Memory)
    (recSpec Coord Selector.Memory)
  have hl : uavg (fun w ↦ t.totalWeight .instruments
      (roundLaneMass Coord Selector.Memory P (rowSet p a w) ∅ ∅) (x w) σ) ≤
      ↑(P*q) * Mass.hiddenRate := by
    refine (uavg_mono ?_).trans hm.1
    intro w
    exact (transfer (∅,m) (rowSet p a w) ∅ ∅ (fun i ↦ cls i = false) (x w) hσ).trans_le
      (by rw [hex]; exact le_rfl)
  have hr : uavg (fun w ↦ t.totalWeight .instruments
      (roundReadMass P (rowSet p a w) ∅ ∅) (x w) σ) ≤
      Parallel.reads p * Mass.hiddenRate := by
    refine (uavg_mono ?_).trans hm.2
    intro w
    exact (transfer (∅,m) (rowSet p a w) ∅ ∅ (fun i ↦ cls i = true) (x w) hσ).trans_le
      (by rw [hex]; exact le_rfl)
  have h := uavg_win_round1R_le_total .instruments P (rowsHw p a) (rowSet p a)
    (fun _ ↦ ∅) (fun _ ↦ ∅) (row_covers p a) (∅,m) x (fun _ ↦ SubState.basis ())
    (fun _ ↦ f) (E := Won) MeasurableSpace.measurableSet_top q hq _ _ hl hr
  rw [add_assoc, layer_cost p P q] at h
  refine (uavg_mono ?_).trans (h.trans (pow_le_pow_left' (add_le_add
    (ENNReal.rpow_le_rpow (uavg_mono ?_) (by positivity)) le_rfl) 2))
  · intro w
    exact (congrArg (fun μ ↦ μ Won) ((congrArg
      (fun y ↦ (runtime1R DigestResponse Address (rowsHw p a w) (∅,m)).evalDistMap .instruments
        y (SubState.basis ()) f) (hex w).symm).trans
          (evalDistMap_seqBatch_runtime1R _ _ _ _ _))).le
  · intro w
    exact (congrArg (fun μ ↦ μ Won) ((evalDistMap_seqBatch_runtimeR (∅,m) (x w)
      (SubState.basis ()) f).symm.trans (congrArg (fun y ↦ r.evalDistMap .instruments y
        (SubState.basis ()) f) (hex w)))).le

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
