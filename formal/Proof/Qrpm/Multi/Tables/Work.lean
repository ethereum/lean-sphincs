module

public import Proof.Qrpm.Multi.Tables.Interval

@[expose] public section

/-! # Two coherent work certificates at depth `2^40`

At the limiting depth, take exactly `2^(W - 40)` lanes and double them for coherent choice.
The upper integer endpoint suffices; smaller depths and smaller work follow by monotonicity.

`wcurve_depth40_half_coherent_separate`: the wide curve with `d ≤ 2^40` rounds and at most
`2^depth40Exp p` coherent slots (doubled to direct slots) is at most `1/2`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Parallel.Certificate
open scoped ENNReal

def depth40Exp : Profile → ℕ
  | .standard => 91
  | .automated => 94

private theorem endpoint (p : Profile) :
    Tables.rowRaw p .perUser 3 (2 * 2^(depth40Exp p - 40)) (2^40) ≤ dyad 1 1 := by
  apply Tables.rowRaw_le
  · cases p <;> decide
  · cases p <;> decide +kernel

theorem curve_depth40_half_coherent_separate (p : Profile) {P q B : ℕ}
    (hB : B ≤ 2^40 * p.limit) (hq : q ≤ 2^40) (hw : P * q ≤ 2^depth40Exp p) :
    curve p (2^40) B (2*P) q ≤ 1 / 2 := by
  have hcap : B ≤ cap p (users 3) .perUser := hB
  have hwork : 2*P*q ≤ 2 * 2^(depth40Exp p - 40) * 2^40 := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 hw).trans (by cases p <;> decide)
  refine (curve_mono_cap p _ _ (n := users 3) (Tables.users_le 3) hcap).trans ?_
  rw [Tables.curve_row]
  refine (Tables.row_mono p .perUser 3 hwork hq).trans (min_le_of_right_le ?_)
  simpa only [dyad, Nat.cast_one, pow_one] using endpoint p

/-- **The half bound for rounds of any width**: at most `2^40` rounds and `2^91` (standard) or
`2^94` (automated) coherent slots, with the slots doubled. -/
theorem wcurve_depth40_half_coherent_separate (p : Profile) {d W B : ℕ}
    (hB : B ≤ 2^40 * p.limit) (hd : d ≤ 2^40) (hw : W ≤ 2^depth40Exp p) :
    wcurve p (2^40) B d (2 * W) ≤ 1 / 2 := by
  let P : ℕ := 2 ^ (depth40Exp p - 40)
  have hP : P * 2 ^ 40 = 2 ^ depth40Exp p := by
    simp only [P, ← pow_add]
    congr 1
    cases p <;> rfl
  refine (wcurve_le_curve p (m := 2 * P) (q := 2 ^ 40) ?_ ?_).trans
    (curve_depth40_half_coherent_separate p hB le_rfl hP.le)
  · calc d * (2 * W) = 2 * (d * W) := by ring
      _ ≤ 2 * (2 ^ 40 * (P * 2 ^ 40)) := by rw [hP]; gcongr
      _ = 2 ^ 40 * 2 ^ 40 * (2 * P) := by ring
  · calc 2 * W ≤ 2 * (P * 2 ^ 40) := by rw [hP]; gcongr
      _ = 2 * P * 2 ^ 40 := by ring

end leanSphincs.QuantumGame.Multi.Qrpm
