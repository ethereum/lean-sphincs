module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Multi.Padding
import Proof.Quantum.Results.ModelBridge
import Proof.Quantum.Results.ParallelQrpm
import Proof.Quantum.Results.MultiQrpm

/-!
# Coherent permutation bounds for the scheme

The model counts only successful runs within the specified depth and budgets. Transport their mass
to the wide game, whose rounds have any width, and compile it into the coherent game of width
`P = W / d + 1` with at most `2 * d` rounds (`ModelBridge.advantage_le`): a round of `w` slots
becomes `w / P + 1` layers, and `P * d ≤ W + d`. Then apply either the polynomial estimate or its
sharper work threshold at width `P` and depth `2 * d`. The one-key case uses the tighter single-key
estimate.
-/

@[expose] public section

namespace leanSphincs.Proof.Quantum

open QuantumGame QuantumEstimates
open scoped ENNReal

private theorem single (p : Spec.Profile) (d W : ℕ) {b : ℝ≥0∞}
    (h : ∀ a : Parallel.Adversary (Chunk.chunkWidth d W) Parallel.RpmC,
      Parallel.rpmChoiceWinWithin p (2 * d) p.limit a ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme p) 1 d p.limit p.limit {.direct} W b := by
  intro n hn hu
  obtain rfl := Nat.le_antisymm hu hn
  intro a
  exact (ModelBridge.advantage_le_one p d W p.limit p.limit a).trans (h _)

private theorem many (p : Spec.Profile) (d W B : ℕ) {b : ℝ≥0∞}
    (h : ∀ a : Multi.Adversary (2^40) (Chunk.chunkWidth d W) Parallel.CoherentPermutationPorts,
      Multi.rpmChoiceWinWithin p (2 * d) B p.limit a ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme p) (2^40) d p.limit B {.direct} W b := by
  intro n _ hu a
  refine (ModelBridge.advantage_le p d W B p.limit a).trans ?_
  obtain ⟨padded, he⟩ := Multi.rpmChoiceWinWithin_pad p (2 * d) B p.limit hu
    (Chunk.compileWide d W (ModelBridge.translate a))
  exact he.le.trans (h padded)

/-- The layers of the compiled adversary: `P * d ≤ W + d` for `P = W / d + 1`. -/
private theorem chunkWidth_mul (d W : ℕ) : Chunk.chunkWidth d W * d ≤ W + d := by
  rw [Chunk.chunkWidth, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self W d) d

/-- Compare a cast polynomial at width `P` and depth `2 * d` with one in `W + d` and `d`. -/
private theorem poly_le (d W a b c : ℕ) :
    ((a * Chunk.chunkWidth d W * (2 * d) ^ 2 + b * Chunk.chunkWidth d W * (2 * d) * c : ℕ) :
      ℝ≥0∞) ≤ ((4 * a * (W + d) * d + 2 * b * (W + d) * c : ℕ) : ℝ≥0∞) := by
  have h := chunkWidth_mul d W
  refine Nat.cast_le.2 ?_
  calc a * Chunk.chunkWidth d W * (2 * d) ^ 2 + b * Chunk.chunkWidth d W * (2 * d) * c
      = 4 * a * (Chunk.chunkWidth d W * d) * d + 2 * b * (Chunk.chunkWidth d W * d) * c := by ring
    _ ≤ 4 * a * (W + d) * d + 2 * b * (W + d) * c := by gcongr

/-- The work threshold at width `P` and depth `2 * d`. -/
private theorem work_le (d W e : ℕ) (h : W + d ≤ 2 ^ e) :
    Chunk.chunkWidth d W * (2 * d) ≤ 2 ^ (e + 1) := by
  have := chunkWidth_mul d W
  rw [pow_succ]
  calc Chunk.chunkWidth d W * (2 * d) = 2 * (Chunk.chunkWidth d W * d) := by ring
    _ ≤ 2 * 2 ^ e := by omega
    _ = 2 ^ e * 2 := Nat.mul_comm _ _

theorem qrpmUnforgeabilityStandard_proof (W d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (depth := d) (maxSignings := 130_687) (maxTotalSignings := 130_687)
      (countingMode := {.direct}) (q := W)
      (((21600 * (W + d) * d + 6912 * (W + d) * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (d ≤ 2 ^ 39 → W + d ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (depth := d) (maxSignings := 130_687) (maxTotalSignings := 130_687)
        (countingMode := {.direct}) (q := W) (1 / 2)) := by
  constructor
  · refine single .standard d W fun a ↦ (parallelRpmChoiceWin_standard_closed _ _ a).trans ?_
    gcongr
    refine le_trans (le_of_eq ?_) ((poly_le d W 5400 3456 (2 ^ 20)).trans (le_of_eq ?_)) <;>
      push_cast <;> ring
  · intro hd hw
    rw [one_div]
    exact single .standard d W (parallelRpmChoiceWin_depth40_half .standard _ (2 * d) (by omega)
      (by simpa using work_le d W 107 hw))

theorem qrpmUnforgeabilityAutomated_proof (W d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (depth := d) (maxSignings := 33_981_680) (maxTotalSignings := 33_981_680)
      (countingMode := {.direct}) (q := W)
      (((31104 * (W + d) * d + 6912 * (W + d) : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (d ≤ 2 ^ 39 → W + d ≤ 2 ^ 106 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (depth := d) (maxSignings := 33_981_680) (maxTotalSignings := 33_981_680)
        (countingMode := {.direct}) (q := W) (1 / 2)) := by
  constructor
  · refine single .automated d W fun a ↦ (parallelRpmChoiceWin_automated_closed _ _ a).trans ?_
    gcongr
    refine le_trans (le_of_eq ?_) ((poly_le d W 7776 3456 1).trans (le_of_eq ?_)) <;>
      push_cast <;> ring
  · intro hd hw
    rw [one_div]
    exact single .automated d W (parallelRpmChoiceWin_depth40_half .automated _ (2 * d) (by omega)
      (by simpa using work_le d W 106 hw))

theorem multiUserQrpmUnforgeabilityStandard_proof (W d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40) (depth := d)
      (maxSignings := 130_687) (maxTotalSignings := 2 ^ 40 * 130_687)
      (countingMode := {.direct}) (q := W)
      (((3_075_036_160 * (W + d) * d + 311_052 * (W + d) * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 +
        1 / 2 ^ 12) ∧
    (d ≤ 2 ^ 39 → W + d ≤ 2 ^ 90 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (depth := d)
        (maxSignings := 130_687) (maxTotalSignings := 2 ^ 40 * 130_687)
        (countingMode := {.direct}) (q := W) (1 / 2)) := by
  constructor
  · refine many .standard d W (2 ^ 40 * 130_687) fun a ↦
      (separateCoherent .standard _ (2 * d) (2 ^ 40 * 130_687) le_rfl a).trans ?_
    unfold Multi.Qrpm.separateBound
    gcongr ((?_ : ℝ≥0∞) / _ + _)
    refine Nat.cast_le.2 ?_
    have h := Nat.cast_le.1 (poly_le d W 768_759_040 155526 (2 ^ 20))
    simpa [Multi.Qrpm.separateCoeff, Stopped.limit] using h
  · intro hd hw
    exact many .standard d W (2 ^ 40 * 130_687)
      (separateCoherent_half .standard _ (2 * d) (2 ^ 40 * 130_687) le_rfl (by omega)
        (work_le d W 90 hw))

theorem multiUserQrpmUnforgeabilityAutomated_proof (W d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40) (depth := d)
      (maxSignings := 33_981_680) (maxTotalSignings := 2 ^ 40 * 33_981_680)
      (countingMode := {.direct}) (q := W)
      (((276_939_236 * (W + d) * d + 311_052 * (W + d) : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12) ∧
    (d ≤ 2 ^ 39 → W + d ≤ 2 ^ 93 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (depth := d)
        (maxSignings := 33_981_680) (maxTotalSignings := 2 ^ 40 * 33_981_680)
        (countingMode := {.direct}) (q := W) (1 / 2)) := by
  constructor
  · refine many .automated d W (2 ^ 40 * 33_981_680) fun a ↦
      (separateCoherent .automated _ (2 * d) (2 ^ 40 * 33_981_680) le_rfl a).trans ?_
    unfold Multi.Qrpm.separateBound
    gcongr ((?_ : ℝ≥0∞) / _ + _)
    refine Nat.cast_le.2 ?_
    have h := Nat.cast_le.1 (poly_le d W 69_234_809 155526 1)
    simpa [Multi.Qrpm.separateCoeff, Stopped.limit] using h
  · intro hd hw
    exact many .automated d W (2 ^ 40 * 33_981_680)
      (separateCoherent_half .automated _ (2 * d) (2 ^ 40 * 33_981_680) le_rfl (by omega)
        (work_le d W 93 hw))

end leanSphincs.Proof.Quantum
