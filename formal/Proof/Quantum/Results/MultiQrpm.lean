module

public import Proof.Quantum.Results.WideBridge
public import Proof.Qrpm.Multi.Tables.Work
public import Proof.Qrpm.Multi.Closed
import Proof.Qrpm.Multi.Security

/-! # Multi-user estimates at the wide game's depth and slot count

With at most `2^40` users, `d` rounds, `W` slots in all, `B ≤ 2^40 * p.limit` signing requests
overall and `p.limit` for the forged user, the model's advantage is at most the direct wide
multi-user curve at `d` rounds and `2 W` slots (`ModelBridge.advantage_le_wide_many`,
`Multi.Qrpm.secure`), hence at most the separate-budget envelope or, below the table's work
threshold, `1/2`.
-/

@[expose] public section

namespace leanSphincs.QuantumEstimates

open QuantumGame Spec
open scoped ENNReal

/-- **The model's advantage below the wide multi-user curve.** -/
theorem advantage_le_wcurve (p : Profile) (d W B : ℕ) (hB : B ≤ 2^40 * p.limit) {n : ℕ}
    (hn : n ≤ 2^40) (a : Model.Quantum.Adversary n PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) d p.limit B {.direct} W a ≤
      Multi.Qrpm.wcurve p (2^40) B d (2 * W) := by
  obtain ⟨b, hb, h⟩ := ModelBridge.advantage_le_wide_many p d W B p.limit hn a
  exact h.trans (Multi.Qrpm.secure p hB hb)

/-- Separate-budget polynomial bound covering `2^40` users each signing up to `p.limit`, for every
depth `d` and slot count `W`. -/
theorem wideSeparate (p : Profile) (d W B : ℕ) (hB : B ≤ 2^40 * p.limit) {n : ℕ}
    (hn : n ≤ 2^40) (a : Model.Quantum.Adversary n PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) d p.limit B {.direct} W a ≤
      Multi.Qrpm.wseparateBound p d W :=
  (advantage_le_wcurve p d W B hB hn a).trans (Multi.Qrpm.wseparate_closed p)

/-- Separate-budget `1/2` bound at depth `d ≤ 2^40` and `W ≤ 2^depth40Exp p` slots. -/
theorem wideSeparate_half (p : Profile) (d W B : ℕ) (hB : B ≤ 2^40 * p.limit)
    (hd : d ≤ 2^40) (hw : W ≤ 2^Multi.Qrpm.depth40Exp p) {n : ℕ} (hn : n ≤ 2^40)
    (a : Model.Quantum.Adversary n PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) d p.limit B {.direct} W a ≤ 1 / 2 :=
  (advantage_le_wcurve p d W B hB hn a).trans
    (Multi.Qrpm.wcurve_depth40_half_coherent_separate p hB hd hw)

end leanSphincs.QuantumEstimates
