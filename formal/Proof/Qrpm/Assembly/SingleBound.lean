module

public import Proof.Qrpm.Assembly.SingleWiring
public import Proof.Qrpm.Assembly.MassHybrid
public import Proof.Qrpm.Assembly.PrunedGame

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open IPFunctor Paths Core GraphCost GraphLabels Load Spec Private Stopped StaticWave QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M)
  (m : M) (b : Adversary Ports)

noncomputable def restricted (w : @World p.params) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (runtime1R X Z (layer π p P w) (∅, m)).evalDist₂ .instruments
    (realizeT w (programmed π p P R us uv b)) (SubState.basis ()) Pruning.Won

noncomputable def bare (w : @World p.params) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (runtimeR (∅, m)).evalDist₂ .instruments (realizeT w (programmed π p P R us uv b))
    (SubState.basis ()) Pruning.Won

/-- Pay only for a collision of one-payload labels in the two downstream masks. -/
theorem lift_restricted (w : @World p.params) :
    letI := p.params
    programmedWin π p P (table w) R us uv b (ys w) (fs w) m ≤
      restricted π p P R us uv m b w + flag (¬enabled π p P w) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  by_cases h : enabled π p P w
  · unfold programmedWin restricted layer
    rw [assign_world, ite_eq_left h]
    exact le_self_add
  · rw [flag_true h]
    refine le_trans ?_ le_add_self
    exact (MeasureTheory.measure_mono (Set.subset_univ Pruning.Won)).trans
      (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)

instance nonemptyVal [Params] : ∀ i : Paths.Slot, Nonempty (Val i)
  | .inl _ => ⟨(0 : X)⟩
  | .inr _ => ⟨(0 : Z)⟩

noncomputable def hiddenAmp (q : ℕ) :=
  Mass.hybTermS q ((2 : ℝ≥0∞)^160)⁻¹ (graphReads p * ((2 : ℝ≥0∞)^160)⁻¹)


/-- An average over the worlds of a function of the keys is its average over the keys. -/
theorem avg_world_keys (g : JointKey → ℝ≥0∞) :
    letI := p.params
    avg (fun w : World ↦ g (fs w)) = avg g := by
  let _ := p.params
  rw [← avg_world_assign]
  simp only [fs_assign, avg_const]

/-- **The layer is enabled** for all but `2^-646 + 2^-361 ≤ 2^-360` of the permutations and
worlds. -/
theorem disabled_le : avg (fun π : Equiv.Perm (X × Z) ↦ avg fun w : @World p.params ↦
    flag (¬enabled π p P w)) ≤ ((2 : ℝ≥0∞) ^ 360)⁻¹ := by
  let _ := p.params
  exact le_of_eq_of_le (avg_congr fun π ↦ avg_world_keys p (fun f ↦ flag (¬Enabled (param p P) π f)))
    (avg_not_enabled_le' p (param p P))

/-- **The averaged source weight** is at most `wtU = (1 + 2^-70) 2^-160` for every permutation. -/
theorem avg_srcWeight_le : avg (srcWeight π p P) ≤ wtU := by
  let _ := p.params
  have h := avg_world_keys p (fun f ↦ (capLoad (param p P) π f : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)
  unfold srcWeight
  rw [h]
  simp only [capLoad_cast, add_mul, one_mul]
  rw [avg_add, avg_const, wtU, add_mul, one_mul]
  refine add_le_add le_rfl ?_
  have hm : avg (fun f : JointKey ↦ flag (Heavy (param p P) π f) * ((2 : ℝ≥0∞) ^ 160)⁻¹) =
      avg (fun f : JointKey ↦ flag (Heavy (param p P) π f)) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    simp only [avg, Finset.sum_mul, mul_assoc]
  rw [hm]
  exact mul_le_mul_left (avg_heavy_le p (param p P) π) _

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint
