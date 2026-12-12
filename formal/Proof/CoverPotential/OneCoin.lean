module

public import Proof.CoverPotential.Groups

@[expose] public section

/-! The cap on the landed pairs as a multiplicative weight:
`lam Lmax ℓ k = (65/64)^ℓ (1 + landing/64)^k (64/65)^Lmax`. It is at least one once `Lmax ≤ ℓ`
(`one_le_lam`) and monotone in `ℓ` and `k` (`lam_mono`). -/

open ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open ForsPrice

/-- The cap on the landed pairs as a martingale: at least one once `Lmax` pairs of unsigned messages land. -/
noncomputable def lam (Lmax ℓ k : ℕ) : ℝ≥0∞ :=
  ((65 : ℝ≥0∞) / 64) ^ ℓ * (1 + landing / 64) ^ k * ((64 : ℝ≥0∞) / 65) ^ Lmax

theorem ratio_mul : ((65 : ℝ≥0∞) / 64) * ((64 : ℝ≥0∞) / 65) = 1 := by
  rw [← mul_div_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num),
    ENNReal.div_self (by norm_num) (by norm_num)]

theorem one_le_ratio : (1 : ℝ≥0∞) ≤ (65 : ℝ≥0∞) / 64 := by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

theorem one_le_lam {Lmax ℓ : ℕ} (h : Lmax ≤ ℓ) (k : ℕ) : 1 ≤ lam Lmax ℓ k := by
  unfold lam
  have h1 : (1 : ℝ≥0∞) ≤ (1 + landing / 64) ^ k := one_le_pow₀ le_self_add
  obtain ⟨e, he⟩ : ∃ e, ℓ = Lmax + e := ⟨ℓ - Lmax, by omega⟩
  rw [he, pow_add]
  calc (1 : ℝ≥0∞) = 1 * 1 * 1 := by simp
    _ ≤ ((65 : ℝ≥0∞) / 64) ^ e * (1 + landing / 64) ^ k * (((65 : ℝ≥0∞) / 64) ^ Lmax * ((64 : ℝ≥0∞) / 65) ^ Lmax) := by
        rw [← mul_pow, ratio_mul, one_pow]
        gcongr
        exact one_le_pow₀ one_le_ratio
    _ = _ := by ring

theorem lam_mono {Lmax ℓ ℓ' k k' : ℕ} (hℓ : ℓ ≤ ℓ') (hk : k ≤ k') :
    lam Lmax ℓ k ≤ lam Lmax ℓ' k' := by
  unfold lam
  gcongr
  · exact one_le_ratio
  · exact le_self_add

end leanSphincs.Security.ForsPotential
