module

public import Proof.Qrpm.Multi.Private
public import Proof.Quantum.Multi.Budgets

@[expose] public section

/-!
# Both joint switches, at the original multi-user game

The public wide multi-user game (`wideRpmWin`) is compared with the private game (`privateWin`)
of the serial expansion of the same adversary, with one shared permutation in every slot, every
user and every honest algorithm. There is no user-by-user hybrid and no guessed user:

1. the SHAKE hop switches all `n` expansions at once (`shake`);
2. colliding public key words are split off once at `C(n, 2) / 2^160`, as an outer flag;
3. on injective key words the PRF hop switches all `n · 2^320` PRF inputs at once (`prf`).

Each hop costs `cost n (d * W) 1 t δ + √β` with the *total* signing budget `t` of
`Wide.Bounded a d W t s`: a round of `w` slots has density `w δ`, and the `d` rounds of `W` slots
in all cost `2 √(d W δ)` together (`compare_histories`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Model Spec Private
open QuantumGame.Compare (root_add avg_shift)
open scoped ENNReal

variable {n : ℕ}

/-- The P1 loss of both joint switches and of the public-field split. -/
noncomputable def loss (n P q t : ℕ) : ℝ≥0∞ :=
  (cost n P q t (prfHitN n) + prfBadN n ^ (2⁻¹ : ℝ)) + fieldBad n ^ (2⁻¹ : ℝ) +
    (cost n P q t (shakeHitN n) + shakeBadN n ^ (2⁻¹ : ℝ))

variable (p : Profile) {d W t s : ℕ} {a : Wide.Adversary n Parallel.Rpm}

/-- The SHAKE hop: all rates are conditioned on, every PRF key stays private. -/
theorem shake (ha : Wide.Bounded a d W t s) :
    originalWin p a ^ (2⁻¹ : ℝ) ≤ middleWin p a ^ (2⁻¹ : ℝ) + cost n (d * W) 1 t (shakeHitN n) +
      shakeBadN n ^ (2⁻¹ : ℝ) := by
  rw [originalWin, avg_comm, ← avg_extracted]
  exact shake_hop p ha

/-- The private game of the serial expansion is the private game of the wide adversary. -/
theorem privateWin_serial (ha : ∀ pk, _root_.IPFunctor.IFreeM.IsChargeBound (a pk) (charge Wide.slots) W) :
    privateWin p (Wide.serial W a) =
      avg fun A : Fin n → Word ↦ flag (Function.Injective A) * avg fun T ↦ avg fun R ↦
        avg fun π ↦ winOf (wideOracle π) (detachedN p A T R π) a := by
  unfold privateWin
  simp only [Wide.winOf_serial_unitary W _ _ ha]

/-- The public-field split and the PRF hop on injective key words. -/
theorem prf (ha : Wide.Bounded a d W t s) :
    middleWin p a ^ (2⁻¹ : ℝ) ≤ privateWin p (Wide.serial W a) ^ (2⁻¹ : ℝ) +
      (cost n (d * W) 1 t (prfHitN n) + prfBadN n ^ (2⁻¹ : ℝ)) + fieldBad n ^ (2⁻¹ : ℝ) := by
  have split := avg_field_split (n := n) (fun A ↦ avg fun T ↦ avg fun k ↦ avg fun π ↦
      winOf (wideOracle π) (middleN p A k T π) a)
    fun A ↦ avg_le fun T ↦ avg_le fun k ↦ avg_le fun π ↦ winOf_le_one ..
  refine (root_add split).trans (add_le_add ?_ le_rfl)
  rw [privateWin_serial p fun pk ↦ (ha pk).2.1]
  refine avg_shift _ _ _ fun A ↦ ?_
  by_cases hA : Function.Injective A
  · rw [flag_true hA, one_mul, one_mul]
    refine avg_shift _ _ _ fun T ↦ ?_
    rw [← add_assoc]
    exact prf_hop p hA T ha
  · rw [flag_false hA, zero_mul, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le

/-- **Both joint switches.** The public wide game against the private game of its serial
expansion with the outer flag `Function.Injective A`. -/
theorem decouple (ha : Wide.Bounded a d W t s) :
    wideRpmWin p a ^ (2⁻¹ : ℝ) ≤ privateWin p (Wide.serial W a) ^ (2⁻¹ : ℝ) +
      loss n (d * W) 1 t := by
  rw [rpmWin_eq_original]
  calc originalWin p a ^ (2⁻¹ : ℝ)
      ≤ middleWin p a ^ (2⁻¹ : ℝ) + cost n (d * W) 1 t (shakeHitN n) +
          shakeBadN n ^ (2⁻¹ : ℝ) := shake p ha
    _ ≤ privateWin p (Wide.serial W a) ^ (2⁻¹ : ℝ) + (cost n (d * W) 1 t (prfHitN n) +
          prfBadN n ^ (2⁻¹ : ℝ)) + fieldBad n ^ (2⁻¹ : ℝ) + cost n (d * W) 1 t (shakeHitN n) +
          shakeBadN n ^ (2⁻¹ : ℝ) :=
        add_le_add (add_le_add (prf p ha) le_rfl) le_rfl
    _ = privateWin p (Wide.serial W a) ^ (2⁻¹ : ℝ) + loss n (d * W) 1 t := by
        rw [loss]
        ring

end leanSphincs.QuantumGame.Multi.Qrpm
