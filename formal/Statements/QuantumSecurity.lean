module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Main

/-!
# leanSPHINCS: quantum strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/Quantum/SufCma.lean`) in the quantum random permutation model (QRPM):
one uniform permutation `π` of the 1,600-bit Keccak state serves key generation, signing,
verification, and the adversary. Each quantum round queries `P` parallel slots with XOR responses;
the direction (forward or inverse) of each slot can be chosen in superposition, independently of
the other slots. Signing requests are classical.

For a single user, `q` counts only quantum rounds. For up to `2^40` users, the combined-budget
theorems (`multiUserQrpmUnforgeability*`) count rounds plus all signing requests, including repeats
and failures, together in `q`, while the separate-budget theorems
(`multiUserQrpmUnforgeability*Separate`) bound quantum rounds `q` independently of total classical
signing requests up to `2^40 * maxSignings`. In all cases `maxSignings` limits requests for the
forged user. See `SECURITYMODEL.md` for the security model summary.

Each theorem below has two parts: a general bound for all `P` and `q`, and a bound of `1/2` under
explicit limits on `q` and on `P · q`. The second part is a statement of its own: it need not follow
from the first part.
-/

@[expose] public section

namespace leanSphincs

open scoped ENNReal

/-- Single-user QRPM strong unforgeability for the `standard` profile: with at most 130,687
classical signing requests and `q` rounds of `P` parallel superposition `π`/`π⁻¹` slots, gives a
general upper bound for all `(P, q)` and a `1/2` guarantee at `q ≤ 2^40`, `P * q ≤ 2^108`. -/
theorem qrpmUnforgeabilityStandard (P q : ℕ) :
    -- General bound for all widths `P` and depths `q`
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (width := P) (maxSignings := 130_687)
      (countingMode := {.direct}) (q := q)
      (((5400 * P * q ^ 2 + 3456 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56)
    ∧
    -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (width := P) (maxSignings := 130_687)
        (countingMode := {.direct}) (q := q) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityStandard_proof P q

/-- Single-user QRPM strong unforgeability for the `automated` profile: with at most 33,981,680
classical signing requests and `q` rounds of `P` parallel superposition `π`/`π⁻¹` slots, gives a
general upper bound for all `(P, q)` and a `1/2` guarantee at `q ≤ 2^40`, `P * q ≤ 2^107`. -/
theorem qrpmUnforgeabilityAutomated (P q : ℕ) :
    -- General bound for all widths `P` and depths `q`
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (width := P) (maxSignings := 33_981_680)
      (countingMode := {.direct}) (q := q)
      (((7776 * P * q ^ 2 + 3456 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56)
    ∧
    -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (width := P) (maxSignings := 33_981_680)
        (countingMode := {.direct}) (q := q) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityAutomated_proof P q

/-- Multi-user QRPM strong unforgeability for the `standard` profile: with up to `2^40` users, at
most 130,687 classical signing requests for the forged user, and at most `q` rounds of `P` parallel
superposition `π`/`π⁻¹` slots and classical signing requests (for all users) combined, gives a
general upper bound for all `(P, q)` with `P ≥ 1` and a `1/2` guarantee at `q ≤ 2^40`,
`P * q ≤ 2^91`.

For one user, `qrpmUnforgeabilityStandard` is stronger: every term of its general bound is smaller
(the additive one is `3 / 2^56` instead of `1 / 2^12`), its `1/2` part holds up to `P * q ≤ 2^108`
instead of `2^91`, and its mode `{direct}` does not charge the signing requests. -/
theorem multiUserQrpmUnforgeabilityStandard (P q : ℕ) (hP : 1 ≤ P) :
    -- General bound for positive widths and all combined budgets
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
      (countingMode := {.direct, .signingRequests}) (q := q)
      (((3_994_101_571 * P * q ^ 2 + 155_526 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    -- Concrete 1/2 guarantee for combined budgets up to 2^40
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 91 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
        (countingMode := {.direct, .signingRequests}) (q := q) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityStandard_proof P q hP

/-- Multi-user QRPM strong unforgeability for the `automated` profile: with up to `2^40` users, at
most 33,981,680 classical signing requests for the forged user, and at most `q` rounds of `P`
parallel superposition `π`/`π⁻¹` slots and classical signing requests (for all users) combined,
gives a general upper bound for all `(P, q)` with `P ≥ 1` and a `1/2` guarantee at `q ≤ 2^40`,
`P * q ≤ 2^94`.

For one user, `qrpmUnforgeabilityAutomated` is stronger: every term of its general bound is smaller
(the additive one is `3 / 2^56` instead of `1 / 2^12`), its `1/2` part holds up to `P * q ≤ 2^107`
instead of `2^94`, and its mode `{direct}` does not charge the signing requests. -/
theorem multiUserQrpmUnforgeabilityAutomated (P q : ℕ) (hP : 1 ≤ P) :
    -- General bound for positive widths and all combined budgets
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
      (countingMode := {.direct, .signingRequests}) (q := q)
      (((69_235_372 * P * q ^ 2 + 155_526 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    -- Concrete 1/2 guarantee for combined budgets up to 2^40
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 94 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
        (countingMode := {.direct, .signingRequests}) (q := q) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityAutomated_proof P q hP

/-- Multi-user QRPM strong unforgeability for the `standard` profile with separate budgets: with up
to `2^40` users, at most 130,687 classical signing requests for the forged user, at most
`2^40 * 130_687` classical signing requests across all users, and at most `q` rounds of `P` parallel
superposition `π`/`π⁻¹` slots, gives a general upper bound for all `(P, q)` and a `1/2` guarantee at
`q ≤ 2^40`, `P * q ≤ 2^91`.

Unlike `multiUserQrpmUnforgeabilityStandard`, classical signing requests do not consume the quantum
round budget `q` (allowing every user to reach its per-key signing limit simultaneously), `P = 0` is
included, and the quadratic coefficient drops from `3,994,101,571` to `768,759,040`. For one user,
`qrpmUnforgeabilityStandard` remains stronger. -/
theorem multiUserQrpmUnforgeabilityStandardSeparate (P q : ℕ) :
    -- General bound for all widths and depths under full-population signing budgets
    Model.Quantum.StronglyUnforgeableSeparate (Spec.scheme .standard)
      (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
      (maxTotalSignings := 2 ^ 40 * 130_687) (q := q)
      (((768_759_040 * P * q ^ 2 + 155_526 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    -- Concrete 1/2 guarantee at depth `q ≤ 2^40` with full-population signing budgets
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 91 →
      Model.Quantum.StronglyUnforgeableSeparate (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
        (maxTotalSignings := 2 ^ 40 * 130_687) (q := q) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityStandardSeparate_proof P q

/-- Multi-user QRPM strong unforgeability for the `automated` profile with separate budgets: with up
to `2^40` users, at most 33,981,680 classical signing requests for the forged user, at most
`2^40 * 33_981_680` classical signing requests across all users, and at most `q` rounds of `P`
parallel superposition `π`/`π⁻¹` slots, gives a general upper bound for all `(P, q)` and a `1/2`
guarantee at `q ≤ 2^40`, `P * q ≤ 2^94`.

Unlike `multiUserQrpmUnforgeabilityAutomated`, classical signing requests do not consume the quantum
round budget `q` (allowing every user to reach its per-key signing limit simultaneously), `P = 0` is
included, and the quadratic coefficient drops from `69,235,372` to `69,234,809`. For one user,
`qrpmUnforgeabilityAutomated` remains stronger. -/
theorem multiUserQrpmUnforgeabilityAutomatedSeparate (P q : ℕ) :
    -- General bound for all widths and depths under full-population signing budgets
    Model.Quantum.StronglyUnforgeableSeparate (Spec.scheme .automated)
      (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
      (maxTotalSignings := 2 ^ 40 * 33_981_680) (q := q)
      (((69_234_809 * P * q ^ 2 + 155_526 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    -- Concrete 1/2 guarantee at depth `q ≤ 2^40` with full-population signing budgets
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 94 →
      Model.Quantum.StronglyUnforgeableSeparate (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
        (maxTotalSignings := 2 ^ 40 * 33_981_680) (q := q) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityAutomatedSeparate_proof P q

end leanSphincs
