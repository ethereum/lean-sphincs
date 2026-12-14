module

public import Proof.Qrom.Parallel.Joint
public import Proof.Quantum.Parallel.Serial

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable (p : Profile) (a : Word) (R : Bases) (m : @Selector.Memory p.params)
  (b : Adversary OnlyH)

/-- Both runtimes in the grouped hybrid are evaluated on the same scalar expansion. -/
noncomputable def initialWin (real : Bool) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  uavg fun w : World ↦
    let O := if real then runtime1R DigestResponse Address (rowsHw p a w) (∅,m) else
      runtimeR (X := DigestResponse) (Z := Address) (S := Coord) (∅,m)
    O.evalDistMap .instruments (realizeT w (programmed p a R b)) (SubState.basis ())
      (QuantumComp₂.leafEquiv U (Output × Bool)).symm Won

theorem initial_ideal : initialWin p a R m b false = compressed p a R m b := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  apply avg_congr
  intro w
  exact congrArg (· Won) (evalDist₂_eq_evalDistMap _ _ _ _).symm

theorem initial_real :
    letI := p.params
    avg (fun T ↦ avg fun v ↦ programmedWin p a T R b v m) = initialWin p a R m b true := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let e := splitEquiv fun _ : Graph.Act ↦ DigestResponse
  let f := fun x : (Graph.Act → DigestResponse) × Table ↦ programmedWin p a x.2 R b x.1 m
  refine (avg_comm (fun T v ↦ programmedWin p a T R b v m)).trans ((avg_prod f).symm.trans ?_)
  refine (avg_equiv e.symm f).symm.trans (avg_congr fun w ↦ ?_)
  change programmedWin p a (tab w) R b (rows w) m = _
  rw [programmedWin, assign_rows_tab]
  exact congrArg (· Won) (evalDist₂_eq_evalDistMap _ _ _ _)

private theorem avg_shift_sq {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ≥0∞) (c : ℝ≥0∞) :
    avg (fun i ↦ (f i ^ (2⁻¹ : ℝ) + c)^2) ≤ (avg f ^ (2⁻¹ : ℝ) + c)^2 := by
  have h := Costs.uavg_sq_add_le f (fun _ ↦ c^2)
  change avg (fun i ↦ (f i ^ (2⁻¹ : ℝ) + (c^2) ^ (2⁻¹ : ℝ))^2) ≤
    (avg f ^ (2⁻¹ : ℝ) + (avg fun _ : ι ↦ c^2) ^ (2⁻¹ : ℝ))^2 at h
  simpa only [avg_const, Grades.rpow_inv_two_sq] using h

theorem ranked_shift (d : ℝ≥0∞)
    (h : ∀ a R, initialWin p a R (∅,fun _ ↦ none) b true ≤
      (initialWin p a R (∅,fun _ ↦ none) b false ^ (2⁻¹ : ℝ) + d)^2) :
    Graph.rankedWin p b ^ (2⁻¹ : ℝ) ≤ emptyWin p b ^ (2⁻¹ : ℝ) + d := by
  let _ := p.params
  let m : Selector.Memory := (∅, fun _ ↦ none)
  let f := fun P R ↦ compressed p P R m b
  apply Curves.root_le_of_le_sq
  refine (rankedWin_le_programmed p b m).trans (le_trans ?_ (avg_shift_sq (fun P ↦ avg (f P)) d))
  refine avg_mono fun P ↦ ?_
  rw [avg_comm]
  refine le_trans (avg_mono fun R ↦ ?_) (avg_shift_sq (f P) d)
  rw [initial_real]
  simpa only [initial_ideal] using h P R

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
