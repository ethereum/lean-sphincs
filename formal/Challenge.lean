module

public import Model.Correctness
public import Model.Costs
public import Model.Quantum.SufCma
public import Model.RandomPermutationModel
public import Model.SeedRecovery
public import Model.SufCma
public import Scheme.Spec

@[expose] public section

/-!
# Comparator challenge: headline theorems of leanSPHINCS

This file imports only `Model/` and `Scheme/Spec.lean` (no `Proof/` modules) and states all 17
headline theorems with `sorry` proofs. Run `lake comparator` from `formal/` to check in a `bwrap`
sandbox that the proof library (`leanSphincs`) proves these exact statements using only
`[propext, Quot.sound, Classical.choice]`.
-/

namespace leanSphincs

open OracleComp Model
open scoped ENNReal

/-! ## Strong unforgeability (SUF-CMA) -/

theorem unforgeabilityStandardUsers :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1)
      (maxSignings := 130_687)
      (countingMode := {.direct, .verifier})
      (securityBits := 159) :=
  sorry

theorem unforgeabilityAutomatedUsers :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1)
      (maxSignings := 33_981_680)
      (countingMode := {.direct, .verifier})
      (securityBits := 159) :=
  sorry

theorem multiUserUnforgeabilityStandardSignMode :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 10)
      (maxSignings := 130_687)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 154) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 20)
      (maxSignings := 130_687)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 148) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 30)
      (maxSignings := 130_687)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 144) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40)
      (maxSignings := 130_687)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 140) :=
  sorry

theorem multiUserUnforgeabilityAutomatedSignMode :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 10)
      (maxSignings := 33_981_680)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 155) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 20)
      (maxSignings := 33_981_680)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 151) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 30)
      (maxSignings := 33_981_680)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 147) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40)
      (maxSignings := 33_981_680)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 144) :=
  sorry

/-! ## Correctness -/

theorem correctness (profile : Spec.Profile) :
    Correct (Spec.scheme profile)
      (failure := fun q ↦ (q : ℝ≥0∞) ^ 2 / 2 ^ 436) :=
  sorry

/-! ## Costs of the honest parties -/

theorem fixedCostsStandardUsers :
    CostsAtMost (Spec.scheme .standard) 628_748 920 :=
  sorry

theorem fixedCostsAutomatedUsers :
    CostsAtMost (Spec.scheme .automated) 643_825_664 920 :=
  sorry

theorem signingCostStandardUsers :
    SignsWithin (Spec.scheme .standard) (maxSignings := 130_687) (calls := 355_857)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
  sorry

theorem signingCostAutomatedUsers :
    SignsWithin (Spec.scheme .automated) (maxSignings := 33_981_680) (calls := 365_904)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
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

/-! ## Seed-recovery resistance -/

theorem seedRecoveryStandardUsers :
    SeedRecoveryResistant (Spec.scheme .standard) {.direct, .signer, .verifier} 236 :=
  sorry

theorem seedRecoveryAutomatedUsers :
    SeedRecoveryResistant (Spec.scheme .automated) {.direct, .signer, .verifier} 236 :=
  sorry

/-! ## Quantum strong unforgeability (QRPM SUF-CMA) -/

theorem qrpmUnforgeabilityStandard (q depth : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (depth := depth) (maxSignings := 130_687) (maxTotalSignings := 130_687)
      (countingMode := {.direct}) (q := q)
      (((5400 * q * depth + 3456 * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 64)
    ∧
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (depth := depth) (maxSignings := 130_687) (maxTotalSignings := 130_687)
        (countingMode := {.direct}) (q := q) (1 / 2)) :=
  sorry

theorem qrpmUnforgeabilityAutomated (q depth : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (depth := depth) (maxSignings := 33_981_680)
      (maxTotalSignings := 33_981_680) (countingMode := {.direct}) (q := q)
      (((7776 * q * depth + 3456 * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 64)
    ∧
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (depth := depth) (maxSignings := 33_981_680)
        (maxTotalSignings := 33_981_680) (countingMode := {.direct}) (q := q) (1 / 2)) :=
  sorry

theorem multiUserQrpmUnforgeabilityStandard (q depth : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 130_687

    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
      (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q)
      (((683_341_369 * q * depth + 138_246 * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 14)
    ∧
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 91 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
        (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q)
        (1 / 2)) :=
  sorry

theorem multiUserQrpmUnforgeabilityAutomated (q depth : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 33_981_680

    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
      (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q)
      (((61_542_052 * q * depth + 138_246 * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 22)
    ∧
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 94 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
        (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q)
        (1 / 2)) :=
  sorry

end leanSphincs
