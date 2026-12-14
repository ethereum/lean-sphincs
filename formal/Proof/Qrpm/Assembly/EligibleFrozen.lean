module

public import Proof.Qrpm.Assembly.EligibleWindow
public import Proof.Qrpm.Assembly.VerifiedSurrogate

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Load

open Spec QuantumBridge Private Stopped StaticWave _root_.Quantum _root_.Quantum.Sponge Paths Core
open scoped ENNReal

variable (p : Profile) (a : Adversary Ports) (w : Word × Table)

noncomputable def eligibleCost (π : Equiv.Perm (X × Z)) (y : @Round p.params → X) : ℝ≥0∞ :=
  letI := p.params
  let M := material p w.1 w.2
  avg fun f : JointKey ↦ flag (Function.Injective (capAt M π y f)) *
    avg fun t : SpongeKeys X Z ↦
      let u := overwrite (frozen M π y f) t
      flag (¬ HwLoad2 M w.1.toList π u.2.1 u.2.2 y)

theorem eligibleCost_le : (avg fun π ↦ avg (eligibleCost p w π)) ≤ ((2 : ℝ≥0∞)^94)⁻¹ := by
  let _ := p.params
  refine le_trans ?_ (avg_not_hwLoad2_masked_le p (material p w.1 w.2)
    (P := w.1.toList) (by rw [Vector.length_toList]; rfl))
  refine avg_mono fun π ↦ ?_
  conv_rhs => enter [1, k]; rw [avg_comm]
  rw [avg_comm (fun k : X → Z ↦ fun y : Round → X ↦ avg fun k' : X → Z ↦
    flag (¬ HwLoad2 (material p w.1 w.2) w.1.toList π k k' y))]
  exact avg_mono fun y ↦ freeze_test_le _ _ _ (fun k k' ↦
    flag (¬ HwLoad2 (material p w.1 w.2) w.1.toList π k k' y))

/-- The regularity, verifier, static counter and root guards are retained, not replaced
by guards on an independent background.  The surrogate predicate uses only `y`. -/
noncomputable def eligiblePay (π : Equiv.Perm (X × Z)) (y : @Round p.params → X) (f : JointKey) :
    ℝ≥0∞ :=
  letI := p.params
  let M := material p w.1 w.2
  flag (Function.Injective (capAt M π y f)) * avg fun t : SpongeKeys X Z ↦
    let u := overwrite (frozen M π y f) t
    let θ : Sample := (w, u, π)
    flag (HwLoad2 M w.1.toList π u.2.1 u.2.2 y) * (flag (regular p θ) *
      onLabels p w.1 w.2 (rpmAction (perm θ)) a (publicH (perm θ)) (lab M y))

noncomputable def eligibleWin : ℝ≥0∞ :=
  avg fun π ↦ avg fun y ↦ flag (¬ publicHit p w y) * avg (eligiblePay p a w π y)

theorem contribution_le_eligible (π : Equiv.Perm (X × Z)) (y : @Round p.params → X) :
    avg (contribution p a w π y) ≤ avg (eligiblePay p a w π y) + eligibleCost p w π y := by
  let _ := p.params
  let M := material p w.1 w.2
  unfold eligibleCost
  rw [← avg_add]
  refine avg_mono fun f ↦ ?_
  unfold contribution eligiblePay
  dsimp only
  rw [← mul_add, ← avg_add]
  by_cases hf : Function.Injective (capAt M π y f)
  · refine mul_le_mul' le_rfl (avg_mono fun t ↦ ?_)
    let u := overwrite (frozen M π y f) t
    let θ : Sample := (w, u, π)
    by_cases h : HwLoad2 M w.1.toList π u.2.1 u.2.2 y
    · rw [flag_true h, one_mul]; exact le_self_add
    rw [flag_false h, zero_mul, zero_add, flag_true h]
    have he := verified_eq p w.1 w.2 (rpmAction (perm θ)) a (publicH (perm θ)) (lab M y)
      fun R ↦ GraphLabels.capped_from_paths p w.1 w.2 R π y hf t
    exact (congrArg (flag (regular p θ) * ·) he.symm).le.trans (admissible_le p a θ)
  · rw [flag_false hf, zero_mul, zero_mul]

theorem cleanWin_le_eligible : cleanWin p a w ≤ eligibleWin p a w + ((2 : ℝ≥0∞)^94)⁻¹ := by
  refine le_trans ?_ (add_le_add le_rfl (eligibleCost_le p w))
  rw [cleanWin, eligibleWin, ← avg_add]
  refine avg_mono fun π ↦ ?_
  rw [← avg_add]
  refine avg_mono fun y ↦ (mul_le_mul' le_rfl (contribution_le_eligible p a w π y)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_mul' (flag_le_one _) le_rfl).trans_eq (one_mul _))

theorem frozenEstimate_of_eligible (h : ∀ q ≤ 2^65, ∀ b : Adversary Ports, Bounded b q p.limit →
    avg (eligibleWin p b) ≤ Curves.beforeStatic (Curves.Qrpm.budget p q) ((2^52)⁻¹)) :
    FrozenEstimate p := by
  refine frozenEstimate_of_clean p fun q hq b hb ↦ (avg_mono (cleanWin_le_eligible p b)).trans ?_
  rw [avg_add, avg_const]
  refine (add_le_add (h q hq b hb) le_rfl).trans ?_
  unfold Curves.beforeStatic
  rw [add_assoc]
  exact add_le_add le_rfl (by ennreal_num)

end leanSphincs.QuantumGame.Qrpm.Load
