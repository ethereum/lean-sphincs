module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Results.MultiQrpm
import Proof.Quantum.Results.WideQrpm

/-!
# Coherent permutation bounds for the scheme

The model counts only successful runs within the specified depth and budgets. Transport their mass
to the wide game, whose rounds have any width; stop it at `d` rounds and `W` slots and at the
signing caps; and widen each coherent round of `w` slots into one direct round of `2 w` slots
(`ModelBridge.advantage_le_wide`, `ModelBridge.advantage_le_wide_many`, which also pads to `2^40`
users). The direct wide game is bounded with the depth rows at `√(d W)` and the work rows at `W`
(`Parallel.Qrpm.wide_sampledWin_le`, `Multi.Qrpm.secure`). Then apply either the polynomial
estimate or the half bound below the table's work threshold.
-/

@[expose] public section

namespace leanSphincs.Proof.Quantum

open QuantumGame QuantumEstimates
open scoped ENNReal

private theorem wideSingle (p : Spec.Profile) (d W : ℕ) {b : ℝ≥0∞}
    (h : Parallel.Qrpm.wideCurve p d (2 * W) ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme p) 1 d p.limit p.limit {.direct} W b := by
  intro n hn hu
  obtain rfl := Nat.le_antisymm hu hn
  intro a
  exact (advantage_le_wideCurve p d W a).trans h

private theorem wideMany (p : Spec.Profile) (d W B : ℕ) (hB : B ≤ 2^40 * p.limit) {b : ℝ≥0∞}
    (h : Multi.Qrpm.wcurve p (2^40) B d (2 * W) ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme p) (2^40) d p.limit B {.direct} W b := by
  intro n _ hu a
  exact (advantage_le_wcurve p d W B hB hu a).trans h

theorem qrpmUnforgeabilityStandard_proof (W d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (depth := d) (maxSignings := 130_687) (maxTotalSignings := 130_687)
      (countingMode := {.direct}) (q := W)
      (((5400 * W * d + 3456 * W * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 64) ∧
    (d ≤ 2 ^ 40 → W ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (depth := d) (maxSignings := 130_687) (maxTotalSignings := 130_687)
        (countingMode := {.direct}) (q := W) (1 / 2)) := by
  constructor
  · refine wideSingle .standard d W ((Parallel.Qrpm.wide_standard_closed d W).trans
      (le_of_eq ?_))
    push_cast
    ring_nf
  · intro hd hw
    rw [one_div]
    exact wideSingle .standard d W (Parallel.Qrpm.wide_depth40_half_coherent .standard hd
      (by simpa using hw))

theorem qrpmUnforgeabilityAutomated_proof (W d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (depth := d) (maxSignings := 33_981_680) (maxTotalSignings := 33_981_680)
      (countingMode := {.direct}) (q := W)
      (((7776 * W * d + 3456 * W : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 64) ∧
    (d ≤ 2 ^ 40 → W ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (depth := d) (maxSignings := 33_981_680) (maxTotalSignings := 33_981_680)
        (countingMode := {.direct}) (q := W) (1 / 2)) := by
  constructor
  · refine wideSingle .automated d W ((Parallel.Qrpm.wide_automated_closed d W).trans
      (le_of_eq ?_))
    push_cast
    ring_nf
  · intro hd hw
    rw [one_div]
    exact wideSingle .automated d W (Parallel.Qrpm.wide_depth40_half_coherent .automated hd
      (by simpa using hw))

theorem multiUserQrpmUnforgeabilityStandard_proof (W d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40) (depth := d)
      (maxSignings := 130_687) (maxTotalSignings := 2 ^ 40 * 130_687)
      (countingMode := {.direct}) (q := W)
      (((683_341_369 * W * d + 138_246 * W * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 32) ∧
    (d ≤ 2 ^ 40 → W ≤ 2 ^ 91 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (depth := d)
        (maxSignings := 130_687) (maxTotalSignings := 2 ^ 40 * 130_687)
        (countingMode := {.direct}) (q := W) (1 / 2)) := by
  constructor
  · refine wideMany .standard d W (2 ^ 40 * 130_687) le_rfl
      ((Multi.Qrpm.wseparate_closed .standard).trans (le_of_eq ?_))
    unfold Multi.Qrpm.wseparateBound
    simp only [Multi.Qrpm.separateCoeff, Multi.Qrpm.separateFloor, Stopped.limit]
    push_cast
    ring_nf
  · intro hd hw
    exact wideMany .standard d W (2 ^ 40 * 130_687) le_rfl
      (Multi.Qrpm.wcurve_depth40_half_coherent_separate .standard le_rfl hd hw)

theorem multiUserQrpmUnforgeabilityAutomated_proof (W d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40) (depth := d)
      (maxSignings := 33_981_680) (maxTotalSignings := 2 ^ 40 * 33_981_680)
      (countingMode := {.direct}) (q := W)
      (((61_542_052 * W * d + 138_246 * W : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 36) ∧
    (d ≤ 2 ^ 40 → W ≤ 2 ^ 94 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (depth := d)
        (maxSignings := 33_981_680) (maxTotalSignings := 2 ^ 40 * 33_981_680)
        (countingMode := {.direct}) (q := W) (1 / 2)) := by
  constructor
  · refine wideMany .automated d W (2 ^ 40 * 33_981_680) le_rfl
      ((Multi.Qrpm.wseparate_closed .automated).trans (le_of_eq ?_))
    unfold Multi.Qrpm.wseparateBound
    simp only [Multi.Qrpm.separateCoeff, Multi.Qrpm.separateFloor, Stopped.limit]
    push_cast
    ring_nf
  · intro hd hw
    exact wideMany .automated d W (2 ^ 40 * 33_981_680) le_rfl
      (Multi.Qrpm.wcurve_depth40_half_coherent_separate .automated le_rfl hd hw)

end leanSphincs.Proof.Quantum
