module

public import Model.Quantum.MultiRpmSecurity
import Proof.Quantum.Results.MultiQrpm

/-!
# Multi-user strong unforgeability with one shared quantum permutation

The adversary chooses the forged key after seeing all public keys. Only fresh verifying
forgeries on runs within the signing and depth budgets count. Each of the `P` slots selects
forward or inverse access, by a classical direction vector or coherently in superposition.
The second guarantee bounds success by one half at depth at most `2^40`; work `P * q`
counts the adversary's slots, not the extra slots used to simulate coherent directions.
-/

@[expose] public section

namespace leanSphincs

open QuantumGame
open scoped ENNReal

/-! ## Standard profile -/

/-- Standard profile, classical direction vector, 130,687 signing requests shared by all keys. -/
theorem qrpmMultiDirectSharedStandard {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QrpmDirectSecure .standard n P q (B := 130_687) (limit := 130_687)
      ((3_584 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 77_763 * P * q * 2^20) / 2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P * q ≤ 2^108 →
      Multi.QrpmDirectSecure .standard n P q (B := 130_687) (limit := 130_687) (1 / 2)) :=
  QuantumEstimates.multiQrpmDirectBounds .standard .shared hn hu P q

/-- Standard profile, coherent direction choice, 130,687 signing requests shared by all keys. -/
theorem qrpmMultiCoherentSharedStandard {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QrpmCoherentSecure .standard n P q (B := 130_687) (limit := 130_687)
      ((7_168 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 155_526 * P * q * 2^20) / 2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P * q ≤ 2^107 →
      Multi.QrpmCoherentSecure .standard n P q (B := 130_687) (limit := 130_687) (1 / 2)) :=
  QuantumEstimates.multiQrpmCoherentBounds .standard .shared hn hu P q

/-- Standard profile, classical direction vector, 130,687 signing requests per key. -/
theorem qrpmMultiDirectPerUserStandard {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QrpmDirectSecure .standard n P q (B := n * 130_687) (limit := 130_687)
      ((384_379_520 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 77_763 * P * q * 2^20) / 2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P * q ≤ 2^92 →
      Multi.QrpmDirectSecure .standard n P q (B := n * 130_687) (limit := 130_687) (1 / 2)) :=
  QuantumEstimates.multiQrpmDirectBounds .standard .perUser hn hu P q

/-- Standard profile, coherent direction choice, 130,687 signing requests per key. -/
theorem qrpmMultiCoherentPerUserStandard {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QrpmCoherentSecure .standard n P q (B := n * 130_687) (limit := 130_687)
      ((768_759_040 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 155_526 * P * q * 2^20) / 2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P * q ≤ 2^91 →
      Multi.QrpmCoherentSecure .standard n P q (B := n * 130_687) (limit := 130_687) (1 / 2)) :=
  QuantumEstimates.multiQrpmCoherentBounds .standard .perUser hn hu P q

/-! ## Automated profile -/

/-- Automated profile, classical direction vector, 33,981,680 signing requests shared by all keys. -/
theorem qrpmMultiDirectSharedAutomated {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QrpmDirectSecure .automated n P q (B := 33_981_680) (limit := 33_981_680)
      ((4_937 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 77_763 * P * q) / 2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P * q ≤ 2^108 →
      Multi.QrpmDirectSecure .automated n P q (B := 33_981_680) (limit := 33_981_680) (1 / 2)) :=
  QuantumEstimates.multiQrpmDirectBounds .automated .shared hn hu P q

/-- Automated profile, coherent direction choice, 33,981,680 signing requests shared by all keys. -/
theorem qrpmMultiCoherentSharedAutomated {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QrpmCoherentSecure .automated n P q (B := 33_981_680) (limit := 33_981_680)
      ((9_873 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 155_526 * P * q) / 2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P * q ≤ 2^107 →
      Multi.QrpmCoherentSecure .automated n P q (B := 33_981_680) (limit := 33_981_680) (1 / 2)) :=
  QuantumEstimates.multiQrpmCoherentBounds .automated .shared hn hu P q

/-- Automated profile, classical direction vector, 33,981,680 signing requests per key. -/
theorem qrpmMultiDirectPerUserAutomated {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QrpmDirectSecure .automated n P q (B := n * 33_981_680) (limit := 33_981_680)
      ((34_617_405 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 77_763 * P * q) / 2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P * q ≤ 2^95 →
      Multi.QrpmDirectSecure .automated n P q (B := n * 33_981_680) (limit := 33_981_680) (1 / 2)) :=
  QuantumEstimates.multiQrpmDirectBounds .automated .perUser hn hu P q

/-- Automated profile, coherent direction choice, 33,981,680 signing requests per key. -/
theorem qrpmMultiCoherentPerUserAutomated {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QrpmCoherentSecure .automated n P q (B := n * 33_981_680) (limit := 33_981_680)
      ((69_234_809 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 155_526 * P * q) / 2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P * q ≤ 2^94 →
      Multi.QrpmCoherentSecure .automated n P q (B := n * 33_981_680) (limit := 33_981_680) (1 / 2)) :=
  QuantumEstimates.multiQrpmCoherentBounds .automated .perUser hn hu P q

end leanSphincs
