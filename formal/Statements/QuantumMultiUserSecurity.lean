module

public import Model.Quantum.MultiSecurity
import Proof.Quantum.Multi.One
import Proof.Quantum.Results.MultiQrom

/-!
# Multi-user strong unforgeability in the quantum random-oracle model

For `n` keys sharing the same two random functions, the adversary chooses which key to attack.
The bounds count only fresh, verifying forgeries on runs within all budgets. Failed and repeated
signing requests count. `P` slots may be entangled and select their oracles either classically or
coherently. Each result gives a bound at any depth `q` and a separate half-success guarantee from
the sharper work estimates at depth at most `2^40`.
-/

@[expose] public section

namespace leanSphincs

open QuantumGame
open scoped ENNReal

/-! ## Standard profile -/

/-- Standard profile, with a single budget of 130,687 signing requests shared by all keys. -/
theorem qromMultiSharedStandard {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QromSecure .standard n P q (B := 130_687) (limit := 130_687)
      ((73 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3 * P * q * 2^20) / 2^160 + 1 / 2^60) ∧
    (q ≤ 2^40 → P * q ≤ 2^114 →
      Multi.QromSecure .standard n P q (B := 130_687) (limit := 130_687) (1 / 2)) :=
  QuantumEstimates.multiQromBounds .standard .shared hn hu P q

/-- Standard profile, with up to 130,687 signing requests for each key independently. -/
theorem qromMultiPerUserStandard {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QromSecure .standard n P q (B := (n * 130_687)) (limit := 130_687)
      ((10_667_779 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3 * P * q * 2^20) / 2^160 + 1 / 2^60) ∧
    (q ≤ 2^40 → P * q ≤ 2^97 →
      Multi.QromSecure .standard n P q (B := (n * 130_687)) (limit := 130_687) (1 / 2)) :=
  QuantumEstimates.multiQromBounds .standard .perUser hn hu P q

/-! ## Automated profile -/

/-- Automated profile, with a single budget of 33,981,680 signing requests shared by all keys. -/
theorem qromMultiSharedAutomated {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QromSecure .automated n P q (B := 33_981_680) (limit := 33_981_680)
      ((106 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3 * P * q) / 2^160 + 1 / 2^50) ∧
    (q ≤ 2^40 → P * q ≤ 2^113 →
      Multi.QromSecure .automated n P q (B := 33_981_680) (limit := 33_981_680) (1 / 2)) :=
  QuantumEstimates.multiQromBounds .automated .shared hn hu P q

/-- Automated profile, with up to 33,981,680 signing requests for each key independently. -/
theorem qromMultiPerUserAutomated {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.QromSecure .automated n P q (B := (n * 33_981_680)) (limit := 33_981_680)
      ((958_766 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3 * P * q) / 2^160 + 1 / 2^50) ∧
    (q ≤ 2^40 → P * q ≤ 2^100 →
      Multi.QromSecure .automated n P q (B := (n * 33_981_680)) (limit := 33_981_680) (1 / 2)) :=
  QuantumEstimates.multiQromBounds .automated .perUser hn hu P q

/-! ## One user -/

/-- With one user, the shared and individual signing budgets reduce to their minimum, for any
shared oracle and any width. -/
theorem multiSecure_one {I Ω : Type} {R : I → _root_.Quantum.QReg}
    (P : ℕ) (μ : Distribution Ω)
    (O : Ω → _root_.Quantum.QuantumRuntime (directSpec (Parallel.reg P R)))
    (h : Ω → QuantumGame.Honest) (B s : ℕ) (f : ℕ → ℝ≥0∞) :
    Multi.Secure 1 P R μ O (fun w _ => h w) B s f ↔
      Parallel.Secure P R μ O h (min B s) f :=
  Multi.multiSecure_one P μ O h B s f

/-- With one user and one slot, the sampled unitary game is equivalent to the sequential game
with the smaller of the two signing budgets. -/
theorem multiSecure_one_one {I Ω : Type} {R : I → _root_.Quantum.QReg}
    (μ : Distribution Ω) (A : Ω → Action R) (h : Ω → QuantumGame.Honest)
    (B s : ℕ) (f : ℕ → ℝ≥0∞) :
    Multi.Secure 1 1 R μ (Parallel.oracle 1 ∘ A) (fun w _ => h w) B s f ↔
      QuantumGame.Secure μ (unitaryOracle ∘ A) h (min B s) f :=
  Multi.multiSecure_one_one μ A h B s f

end leanSphincs
