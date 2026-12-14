module

public import Quantum.AdmissibleFraction

@[expose] public section

/-!
# The honest rounds at the two pruning profiles

`honestRoundBound` (`Quantum/SignerRounds.lean`) is bounded by `2^88` uniformly over the parameter
class (`honestRoundBound_le`), and every bad fraction of the hiding step that is a union over the
honest rounds carries that `2^88`. In particular the two additive terms of the hiding step's bound
that are of the order `honestRoundBound / 2^144`, the non-head fraction (`nonHead_le`, `2^-56`) and
the non-separated fraction (`separation_terms_le`, `2^-55`), make a floor on the forging
probability (`quantum-security/OPEN-DECISIONS.md` §1.4).

This file evaluates `honestRoundBound` at the standard and the automated pruning profile and
states the two terms there:

* standard: `honestRoundBound = 24212220221762839 ≤ 2^55` (about `2^54.43`), non-head
  fraction at most `2^-89`, non-separated fraction at most `2^-88`;
* automated: `honestRoundBound = 6198328376771215631 ≤ 2^63` (about `2^62.43`), non-head
  fraction at most `2^-81`, non-separated fraction at most `2^-80`.

Per landed index the count is dominated by two worst cases of the round count, not by the honest
work a signature typically does: every layer's counter search is charged its limit of `2^32`
encoding calls (`otsSignCost`; the expected number is about `1719`), and every layer is charged
the path of a tree of the top layer's height (`treePathBound`, about `2^31.6`), recomputed at every
landed index. Both are counted with `2^subtreeHeight` landed indices (`2^20` and `2^28`).

**Status.** This file counts; it does not change the hiding step's bound, which still uses the
uniform `2^88`.
-/

open scoped ENNReal

namespace leanSphincs.Quantum

section generic

variable [Params]

/-- The non-head fraction when the honest rounds are at most `2^r`. -/
theorem nonHead_le_of_le {r : ℕ} (hr : r ≤ 144) (hround : honestRoundBound ≤ 2 ^ r) :
    (honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ ≤ ((2 : ℝ≥0∞) ^ (144 - r))⁻¹ := by
  have hround' : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ r := by exact_mod_cast hround
  have hexp : (2 : ℝ≥0∞) ^ (8 * hashBytes) = 2 ^ ((144 - r) + r) := by
    rw [hashBytes_eq, Nat.sub_add_cancel hr]
  rw [hexp, mul_comm]
  exact (mul_le_mul' le_rfl hround').trans_eq (two_pow_inv_mul (144 - r) r)

/-- The non-separation fraction's terms when the honest rounds are at most `2^r`. -/
theorem separation_terms_le_of_le {r : ℕ} (hr : r ≤ 88) (hround : honestRoundBound ≤ 2 ^ r) :
    ((2 : ℝ≥0∞) ^ 772)⁻¹ + honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ +
      honestRoundBound ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ ≤ ((2 : ℝ≥0∞) ^ (143 - r))⁻¹ := by
  have hround' : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ r := by exact_mod_cast hround
  set s := 143 - r with hs
  have hexp : (2 : ℝ≥0∞) ^ (8 * hashBytes) = 2 ^ ((s + 1) + r) := by
    rw [hashBytes_eq]; congr 1; omega
  have hrate : (2 : ℝ≥0∞) ^ rateBits = 2 ^ ((1088 - 2 * r) + r * 2) := by
    rw [rateBits_eq]; congr 1; omega
  have hdouble : ∀ n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ + (2 ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ := fun n ↦ by
    have h := two_pow_inv_mul n 1
    rw [pow_one] at h
    rw [← two_mul, mul_comm, h]
  have h1 : ((2 : ℝ≥0∞) ^ 772)⁻¹ ≤ (2 ^ (s + 1 + 1))⁻¹ :=
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by omega))
  have h2 : (honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ ≤ (2 ^ (s + 1))⁻¹ := by
    rw [hexp, mul_comm]
    exact (mul_le_mul' le_rfl hround').trans_eq (two_pow_inv_mul (s + 1) r)
  have h3 : (honestRoundBound : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ ≤ (2 ^ (s + 1 + 1))⁻¹ := by
    rw [hrate, mul_comm]
    refine (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hround' 2)).trans ?_
    rw [← pow_mul, two_pow_inv_mul (1088 - 2 * r) (r * 2)]
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by omega))
  calc ((2 : ℝ≥0∞) ^ 772)⁻¹ + honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ +
        honestRoundBound ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹
      ≤ (2 ^ (s + 1 + 1))⁻¹ + (2 ^ (s + 1))⁻¹ + (2 ^ (s + 1 + 1))⁻¹ :=
        add_le_add (add_le_add h1 h2) h3
    _ = ((2 : ℝ≥0∞) ^ (s + 1 + 1))⁻¹ + (2 ^ (s + 1 + 1))⁻¹ + (2 ^ (s + 1))⁻¹ :=
        add_right_comm _ _ _
    _ = ((2 : ℝ≥0∞) ^ (s + 1))⁻¹ + (2 ^ (s + 1))⁻¹ := by rw [hdouble (s + 1)]
    _ = (2 ^ s)⁻¹ := hdouble s

end generic

section standard

attribute [local instance] standardUsersKey

/-- **The honest rounds of the standard pruning profile.** -/
theorem honestRoundBound_standardUsersKey : honestRoundBound = 24212220221762839 := by
  decide +kernel

theorem honestRoundBound_standardUsersKey_le : honestRoundBound ≤ 2 ^ 55 := by
  decide +kernel

/-- The non-head fraction of the standard pruning profile: at most `2^-89`. -/
theorem nonHead_le_standardUsersKey :
    (honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ ≤ ((2 : ℝ≥0∞) ^ 89)⁻¹ :=
  nonHead_le_of_le (by norm_num) honestRoundBound_standardUsersKey_le

/-- The non-separation fraction's terms of the standard pruning profile: at most `2^-88`. -/
theorem separation_terms_le_standardUsersKey :
    ((2 : ℝ≥0∞) ^ 772)⁻¹ + honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ +
      honestRoundBound ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 88)⁻¹ :=
  separation_terms_le_of_le (by norm_num) honestRoundBound_standardUsersKey_le

end standard

section automated

attribute [local instance] automatedUsersKey

/-- **The honest rounds of the automated pruning profile.** -/
theorem honestRoundBound_automatedUsersKey : honestRoundBound = 6198328376771215631 := by
  decide +kernel

theorem honestRoundBound_automatedUsersKey_le : honestRoundBound ≤ 2 ^ 63 := by
  decide +kernel

/-- The non-head fraction of the automated pruning profile: at most `2^-81`. -/
theorem nonHead_le_automatedUsersKey :
    (honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ ≤ ((2 : ℝ≥0∞) ^ 81)⁻¹ :=
  nonHead_le_of_le (by norm_num) honestRoundBound_automatedUsersKey_le

/-- The non-separation fraction's terms of the automated pruning profile: at most `2^-80`. -/
theorem separation_terms_le_automatedUsersKey :
    ((2 : ℝ≥0∞) ^ 772)⁻¹ + honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ +
      honestRoundBound ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 80)⁻¹ :=
  separation_terms_le_of_le (by norm_num) honestRoundBound_automatedUsersKey_le

end automated

end leanSphincs.Quantum
