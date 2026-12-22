module

public import Proof.Quantum.Games.Observe
public import Proof.Quantum.Games.Total
public import Proof.Quantum.Games.Pointwise

@[expose] public section

namespace leanSphincs.QuantumGame.Compare

open _root_.Quantum
open scoped ENNReal

variable {I Θ : Type} [Fintype Θ] [Nonempty Θ] {R : I → QReg}

theorem root_mono {x y : ℝ≥0∞} (h : x ≤ y) : x ^ (2⁻¹ : ℝ) ≤ y ^ (2⁻¹ : ℝ) :=
  ENNReal.rpow_le_rpow h (by norm_num)

theorem root_add {x y z : ℝ≥0∞} (h : x ≤ y + z) :
    x ^ (2⁻¹ : ℝ) ≤ y ^ (2⁻¹ : ℝ) + z ^ (2⁻¹ : ℝ) :=
  (root_mono h).trans (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))

theorem win_le_of_agree (A : Action R) (h g : Honest) (a : Adversary R) {bad : Prop}
    (e : ¬bad → h = g) : win A h a ≤ win A g a + flag bad := by
  by_cases b : bad
  · rw [flag_true b]; exact (win_le_one A h a).trans le_add_self
  · rw [flag_false b, add_zero, e b]

end leanSphincs.QuantumGame.Compare
