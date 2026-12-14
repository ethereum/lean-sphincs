module

public import Model.Quantum.Security
import Proof.Quantum.Parallel.Within
import Proof.Quantum.Results.ParallelQrom
import Proof.Quantum.Results.ParallelQrpm
import Proof.Quantum.Reverse.Security

/-!
# Strong unforgeability against quantum adversaries

For one key, bound the probability that the adversary produces a fresh, verifying forgery **and**
stays within both budgets. The budgets are tested on the run; the adversary may exceed them.
`Model/Quantum/Security.lean` specifies the experiments. Signing requests are classical, counted
separately even if repeated or unsuccessful, and may be interleaved with direct oracle calls.

In the first four theorems, `P` slots share one sampled oracle per primitive. The adversary can
entangle their inputs and communicate freely between rounds. Depth `q` counts rounds; `P * q`
counts available slots, not gates. Each theorem gives a bound for all widths and depths and a
separate half-success bound at limited depth. The latter uses the sharper estimates in
`Proof/Quantum/Results/`, not the displayed polynomial.
-/

@[expose] public section

namespace leanSphincs

open QuantumGame
open scoped ENNReal

/-! ## Independent random functions (QROM) -/

/-- With at most 130,687 signing requests, the standard profile satisfies the same bound for
classical and coherent selection of the two hash oracles in each slot. At depth at most `2^40`,
up to `2^114` slots give forgery probability at most one half. -/
theorem qromUnforgeabilityStandard (P q : ℕ) :
    QromSecure .standard P q (limit := 130_687)
      ((73 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3 * P * q * 2^20) / 2^160 + 1 / 2^84) ∧
    (q ≤ 2^40 → P * q ≤ 2^114 →
      QromSecure .standard P q (limit := 130_687) (1 / 2)) := by
  constructor
  · intro D _ _ enc hi
    exact ⟨fun a ↦ QuantumEstimates.combineBound
        (QuantumEstimates.parallelRom_standard_closed enc hi P q a),
      fun a ↦ QuantumEstimates.combineBound
        (QuantumEstimates.parallelRomChoice_standard_closed enc hi P q a)⟩
  · intro hq hw D _ _ enc hi
    rw [one_div]
    exact ⟨QuantumEstimates.parallelRom_depth40_half enc hi .standard P q hq hw,
      QuantumEstimates.parallelRomChoice_depth40_half enc hi .standard P q hq hw⟩

/-- With at most 33,981,680 signing requests, the automated profile satisfies the same bound for
classical and coherent selection of the two hash oracles in each slot. At depth at most `2^40`,
up to `2^113` slots give forgery probability at most one half. -/
theorem qromUnforgeabilityAutomated (P q : ℕ) :
    QromSecure .automated P q (limit := 33_981_680)
      ((106 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3 * P * q) / 2^160 + 1 / 2^84) ∧
    (q ≤ 2^40 → P * q ≤ 2^113 →
      QromSecure .automated P q (limit := 33_981_680) (1 / 2)) := by
  constructor
  · intro D _ _ enc hi
    exact ⟨fun a ↦ QuantumEstimates.combineBound
        (QuantumEstimates.parallelRom_automated_closed enc hi P q a),
      fun a ↦ QuantumEstimates.combineBound
        (QuantumEstimates.parallelRomChoice_automated_closed enc hi P q a)⟩
  · intro hq hw D _ _ enc hi
    rw [one_div]
    exact ⟨QuantumEstimates.parallelRom_depth40_half enc hi .automated P q hq hw,
      QuantumEstimates.parallelRomChoice_depth40_half enc hi .automated P q hq hw⟩

/-! ## A uniform permutation of the Keccak state (QRPM) -/

/-- With at most 130,687 signing requests, the standard profile has the following bounds for
classically chosen directions and for coherent direction choice, respectively. At depth at most
`2^40`, forgery probability is at most one half for `2^109` direct or `2^108` coherent slots. -/
theorem qrpmUnforgeabilityStandard (P q : ℕ) :
    QrpmDirectSecure .standard P q (limit := 130_687)
      ((2700 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 1728 * P * q * 2^20) / 2^160 + 3 / 2^56) ∧
    QrpmCoherentSecure .standard P q (limit := 130_687)
      ((5400 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3456 * P * q * 2^20) / 2^160 + 3 / 2^56) ∧
    (q ≤ 2^40 → P * q ≤ 2^109 →
      QrpmDirectSecure .standard P q (limit := 130_687) (1 / 2)) ∧
    (q ≤ 2^40 → P * q ≤ 2^108 →
      QrpmCoherentSecure .standard P q (limit := 130_687) (1 / 2)) := by
  refine ⟨?_, QuantumEstimates.parallelRpmChoiceWin_standard_closed P q, ?_, ?_⟩
  · intro a
    rw [Parallel.rpmWinWithin_eq]
    exact QuantumEstimates.parallelPermutationWin_standard_closed P q a
  · intro hq hw a
    rw [Parallel.rpmWinWithin_eq, one_div]
    exact QuantumEstimates.parallelPermutationWin_depth40_half .standard P q hq hw a
  · intro hq hw a
    rw [one_div]
    exact QuantumEstimates.parallelRpmChoiceWin_depth40_half .standard P q hq hw a

/-- With at most 33,981,680 signing requests, the automated profile has the following bounds for
classically chosen directions and for coherent direction choice, respectively. At depth at most
`2^40`, forgery probability is at most one half for `2^108` direct or `2^107` coherent slots. -/
theorem qrpmUnforgeabilityAutomated (P q : ℕ) :
    QrpmDirectSecure .automated P q (limit := 33_981_680)
      ((3888 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 1728 * P * q) / 2^160 + 3 / 2^56) ∧
    QrpmCoherentSecure .automated P q (limit := 33_981_680)
      ((7776 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3456 * P * q) / 2^160 + 3 / 2^56) ∧
    (q ≤ 2^40 → P * q ≤ 2^108 →
      QrpmDirectSecure .automated P q (limit := 33_981_680) (1 / 2)) ∧
    (q ≤ 2^40 → P * q ≤ 2^107 →
      QrpmCoherentSecure .automated P q (limit := 33_981_680) (1 / 2)) := by
  refine ⟨?_, QuantumEstimates.parallelRpmChoiceWin_automated_closed P q, ?_, ?_⟩
  · intro a
    rw [Parallel.rpmWinWithin_eq]
    exact QuantumEstimates.parallelPermutationWin_automated_closed P q a
  · intro hq hw a
    rw [Parallel.rpmWinWithin_eq, one_div]
    exact QuantumEstimates.parallelPermutationWin_depth40_half .automated P q hq hw a
  · intro hq hw a
    rw [one_div]
    exact QuantumEstimates.parallelRpmChoiceWin_depth40_half .automated P q hq hw a

/-! ## Measured permutation queries -/

/-- For the standard profile, with at most 130,687 signing requests and `q` measured forward or
inverse calls, the probability of a strong forgery is at most `(q + 920) · 2^-159`. The 920 calls
account for final verification, not additional queries available to the adversary. -/
theorem rpmMeasuredUnforgeabilityStandard :
    MeasuredRpmSecure .standard (limit := 130_687)
      (fun q ↦ ((q + 920 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 159) :=
  Reverse.secure_standard

/-- For the automated profile, with at most 33,981,680 signing requests and `q` measured forward or
inverse calls, the probability of a strong forgery is at most `(q + 920) · 2^-159`. The 920 calls
account for final verification, not additional queries available to the adversary. -/
theorem rpmMeasuredUnforgeabilityAutomated :
    MeasuredRpmSecure .automated (limit := 33_981_680)
      (fun q ↦ ((q + 920 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 159) :=
  Reverse.secure_automated

/-! ## Sequential access -/

/-- For a sampled unitary oracle, one slot per round gives exactly the sequential security
notion, for every signing limit and bound. One round corresponds to one scalar query in either
direction of the equivalence, with no change to the signing transcript. -/
theorem parallelSecure_one {I Ω : Type} {R : I → _root_.Quantum.QReg} (μ : Distribution Ω)
    (A : Ω → Action R) (h : Ω → Honest) (limit : ℕ) (bound : ℕ → ℝ≥0∞) :
    Parallel.Secure 1 R μ (Parallel.oracle 1 ∘ A) h limit bound ↔
      QuantumGame.Secure μ (unitaryOracle ∘ A) h limit bound :=
  Parallel.secure_one_iff μ A h limit bound

end leanSphincs
