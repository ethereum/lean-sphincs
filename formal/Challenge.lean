module

public import Model.Correctness
public import Model.Costs
public import Model.RandomPermutationModel
public import Model.SufCma
public import Scheme.Spec

@[expose] public section

/-!
# Comparator challenge: headline theorems of leanSPHINCS

This file imports only `Model/` and `Scheme/Spec.lean` (no `Proof/` modules) and states the
headline theorems with `sorry` proofs. Run `lake comparator` (or `lake comparator --paranoid`)
from `formal/` to check that the proof library (`leanSphincs`) proves these exact statements
using only `[propext, Quot.sound, Classical.choice]`.
-/

namespace leanSphincs

open OracleComp Model
open scoped ENNReal

/-! ## Strong unforgeability (SUF-CMA) -/

theorem unforgeabilityStandardUsers :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxSignings := 340_000) (mode := {.direct, .verifier}) (securityBits := 143) :=
  sorry

theorem unforgeabilityAutomatedUsers :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxSignings := 32_610_000) (mode := {.direct, .verifier}) (securityBits := 143) :=
  sorry

/-! ## Correctness -/

theorem correctness (profile : Spec.Profile) :
    Correct (Spec.scheme profile)
      (failure := fun q ↦ (q : ℝ≥0∞) ^ 2 / 2 ^ 436) :=
  sorry

/-! ## Costs of the honest parties -/

theorem fixedCostsStandardUsers :
    CostsAtMost (Spec.scheme .standard) 565_258 829 :=
  sorry

theorem fixedCostsAutomatedUsers :
    CostsAtMost (Spec.scheme .automated) 144_703_488 829 :=
  sorry

theorem signingCostStandardUsers :
    SignsWithin (Spec.scheme .standard) (maxSignings := 340_000) (calls := 289_468)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144) :=
  sorry

theorem signingCostAutomatedUsers :
    SignsWithin (Spec.scheme .automated) (maxSignings := 32_610_000) (calls := 297_222)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144) :=
  sorry

/-! ## Random permutation model equivalence -/

theorem randomPermutationModelEquiv {α : Type}
    (game : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation game =ᵈ
      uniformPermutation >>= fun σ ↦ simulateQ (permutationImpl σ) game :=
  sorry

theorem randomPermutationModelEquiv_prEvent {α : Type}
    (game : OracleComp RandomPermutationOracles α) (p : α → Prop) :
    Pr{let a ← runWithRandomPermutation game}[p a] =
      Pr{let a ← uniformPermutation >>= fun σ ↦ simulateQ (permutationImpl σ) game}[p a] :=
  sorry

end leanSphincs
