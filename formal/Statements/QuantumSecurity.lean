module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Main

/-!
# leanSPHINCS: quantum strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/Quantum/SufCma.lean`) in the quantum random permutation model (QRPM):
one uniform permutation `π` of the 1,600-bit Keccak state serves key generation, signing,
verification, and the adversary. Each quantum round queries a number of parallel slots, chosen
classically and adaptively for each round, with XOR responses; the direction (forward or inverse)
of each slot can be chosen in superposition, independently of the other slots. Signing requests are
classical.

All four theorems use the counting mode `{.direct}`.

- `q` limits the adversary's queries of `π` and `π⁻¹` in total over all rounds: a slot is one
  query of `π` or `π⁻¹` within a round, so the count is the sum of the widths of the rounds. Only
  these queries count toward `q`.
- `depth` limits the number of rounds.
- `maxTotalSignings = maxUsers * maxSignings` limits classical signing requests across all users,
  including repeats and failures. It caps the total only: some users may receive more than
  `maxSignings` requests as long as others receive fewer.
- `maxSignings` limits requests for the forged user. When `maxUsers = 1`, both signing limits have
  the same value and cover the same requests.

See `SECURITYMODEL.md` for the security model summary.

Each theorem below has two parts: a general bound for all `q` and `depth`, and a bound of `1/2`
under explicit limits on `depth` and on `q`. The second part is a statement of its own: it
need not follow from the first part.
-/

@[expose] public section

namespace leanSphincs

open scoped ENNReal

/-- Single-user QRPM strong unforgeability for the `standard` profile.

- The adversary makes at most 130,687 classical signing requests and at most `q` queries to
  `π` or `π⁻¹` in total, in at most `depth` rounds of parallel superposition queries.
- The general bound holds for all `(q, depth)`. The `1/2` guarantee holds when `depth ≤ 2^40` and
  `q ≤ 2^108`. -/
theorem qrpmUnforgeabilityStandard (q depth : ℕ) :
    -- General bound for all `q` and `depth`
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (depth := depth) (maxSignings := 130_687) (maxTotalSignings := 130_687)
      (countingMode := {.direct}) (q := q)
      (((5400 * q * depth + 3456 * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 64)
    ∧
    -- Concrete 1/2 guarantee at `depth ≤ 2^40`
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (depth := depth) (maxSignings := 130_687) (maxTotalSignings := 130_687)
        (countingMode := {.direct}) (q := q) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityStandard_proof q depth

/-- Single-user QRPM strong unforgeability for the `automated` profile.

- The adversary makes at most 33,981,680 classical signing requests and at most `q` queries to
  `π` or `π⁻¹` in total, in at most `depth` rounds of parallel superposition queries.
- The general bound holds for all `(q, depth)`. The `1/2` guarantee holds when `depth ≤ 2^40` and
  `q ≤ 2^107`. -/
theorem qrpmUnforgeabilityAutomated (q depth : ℕ) :
    -- General bound for all `q` and `depth`
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (depth := depth) (maxSignings := 33_981_680)
      (maxTotalSignings := 33_981_680) (countingMode := {.direct}) (q := q)
      (((7776 * q * depth + 3456 * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 64)
    ∧
    -- Concrete 1/2 guarantee at `depth ≤ 2^40`
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (depth := depth) (maxSignings := 33_981_680)
        (maxTotalSignings := 33_981_680) (countingMode := {.direct}) (q := q) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityAutomated_proof q depth

/-- Multi-user QRPM strong unforgeability for the `standard` profile: with up to `2^40` users, at
most 130,687 classical signing requests for the forged user, at most `2^40 * 130_687` classical
signing requests across all users, and at most `q` superposition `π`/`π⁻¹` queries in total over at
most `depth` rounds, gives a general upper bound for all `(q, depth)` and a `1/2` guarantee at
`depth ≤ 2^40`, `q ≤ 2^91`.

For one user, `qrpmUnforgeabilityStandard` is stronger: every term of its general bound is smaller
(the additive one is `3 / 2^64` instead of `1 / 2^32`), and its `1/2` part holds up to
`q ≤ 2^108` instead of `2^91`. -/
theorem multiUserQrpmUnforgeabilityStandard (q depth : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 130_687

    -- General bound for all `q` and `depth`, signing requests capped in total
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
      (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q)
      (((683_341_369 * q * depth + 138_246 * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 32)
    ∧
    -- Concrete 1/2 guarantee at `depth ≤ 2^40`, signing requests capped in total
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 91 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
        (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q)
        (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityStandard_proof q depth

/-- Multi-user QRPM strong unforgeability for the `automated` profile: with up to `2^40` users, at
most 33,981,680 classical signing requests for the forged user, at most `2^40 * 33_981_680`
classical signing requests across all users, and at most `q` superposition `π`/`π⁻¹` queries in
total over at most `depth` rounds, gives a general upper bound for all `(q, depth)` and a `1/2`
guarantee at `depth ≤ 2^40`, `q ≤ 2^94`.

For one user, `qrpmUnforgeabilityAutomated` is stronger: every term of its general bound is smaller
(the additive one is `3 / 2^64` instead of `1 / 2^32`), and its `1/2` part holds up to
`q ≤ 2^107` instead of `2^94`. -/
theorem multiUserQrpmUnforgeabilityAutomated (q depth : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 33_981_680

    -- General bound for all `q` and `depth`, signing requests capped in total
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
      (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q)
      (((61_542_052 * q * depth + 138_246 * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 32)
    ∧
    -- Concrete 1/2 guarantee at `depth ≤ 2^40`, signing requests capped in total
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 94 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
        (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q)
        (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityAutomated_proof q depth

end leanSphincs
