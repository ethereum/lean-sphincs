module

public import Proof.Qrpm.Exposure

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private Compare
open scoped ENNReal

/-- Cost in square-root probability. The reference path of a single request can use all
four 32-bit search windows. Neither these calls nor verification are quantum calls. -/
noncomputable def cost (q s : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  (920 * δ) ^ (2⁻¹ : ℝ) + 2 * q * δ ^ (2⁻¹ : ℝ) +
    (s * (2^35 * δ)) ^ (2⁻¹ : ℝ) + (2^30 * δ) ^ (2⁻¹ : ℝ)

def Preserves (π τ : Permutation) (L : List BasisQuery) : Prop :=
  ∀ t ∈ L, basisAnswer π t = basisAnswer τ t

/-- Reference histories only. In particular the verification history depends on the entire
candidate forgery, not on a fresh uniform state. -/
structure Histories (π : Permutation) (g : Permutation → Honest) where
  key : List BasisQuery
  sign : Req → List BasisQuery
  verify : F → List BasisQuery
  key_length : key.length ≤ 2^30
  sign_length : ∀ m, (sign m).length ≤ 2^35
  verify_length : ∀ f, (verify f).length ≤ 920
  pk : ∀ τ, Preserves π τ key → (g π).pk = (g τ).pk
  signed : ∀ m τ, Preserves π τ key → Preserves π τ (sign m) → (g π).sign m = (g τ).sign m
  checked : ∀ f τ, Preserves π τ key → Preserves π τ (verify f) → (g π).verify f = (g τ).verify f

variable {Θ : Type} [Fintype Θ] [Nonempty Θ]

theorem prob_history (π : Permutation) (τ : Θ → Permutation) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ)
    {L : List BasisQuery} {n : ℕ} (hL : L.length ≤ n) {P : Θ → Prop}
    (hp : ∀ θ, Preserves π (τ θ) L → ¬ P θ) :
    avg (fun θ ↦ flag (P θ)) ≤ n * δ := by
  refine le_trans ?_ ((avg_flag_list L _ hc).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hL) zero_le))
  refine avg_mono fun θ ↦ flag_mono fun h ↦ ?_
  by_contra! he
  exact hp θ he h

end leanSphincs.QuantumGame.Qrpm
