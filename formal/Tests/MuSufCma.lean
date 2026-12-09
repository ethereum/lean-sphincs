import Model.MuSufCma
import Scheme.Spec

/-!
# Multi-user SUF-CMA non-vacuity and target statement checks

Zero-`sorry` non-vacuity sanity checks for `Model.MuSufCma` instantiated on `Spec.scheme`:
1. A trivial zero-query adversary satisfies `MultiUserWithinSigningLimit` and `MultiUserHasQueryBound`
   and achieves zero advantage (`nonvacuity_mu_withinSigningLimit_trivial`,
   `nonvacuity_mu_hasQueryBound_trivial`, `nonvacuity_mu_advantage_trivial`).
2. `MultiUserStronglyUnforgeable` at `maxUsers := 1` reduces to single-user `StronglyUnforgeable`
   (`nonvacuity_mu_one_of_single`).
3. The concrete `132`-bit (`maxUsers := 2 ^ 20`) and `128`-bit (`maxUsers := 2 ^ 30`) target
   propositions for `.standard` (`340_000`) and `.automated` (`32_610_000`) typecheck cleanly.
-/

namespace Tests.MuSufCma

open OracleComp OracleSpec MeasureTheory leanSphincs.Model leanSphincs.Spec
open scoped ENNReal

/-- Trivial zero-query adversary returning an empty signature for user `0`. -/
private def trivialAdversary {u : ℕ} (hu : 1 ≤ u) :
    (Fin u → Bytes) →
      OracleComp (RandomPermutationOracles + ((Fin u × Vector UInt8 MSG_LEN) →ₒ Option Bytes))
        (Fin u × Vector UInt8 MSG_LEN × Bytes) :=
  fun _ ↦ pure (⟨0, hu⟩, Vector.replicate MSG_LEN 0, [])

/-- An empty signature never verifies in `Spec.scheme`. -/
theorem nonvacuity_verify_empty (profile : Profile) (pk : Bytes) (m : Vector UInt8 MSG_LEN) :
    (scheme profile).verify pk m [] = pure false := by
  simp [scheme, verify, SIG, N, K, A, LAYERS, V]

private theorem trivial_support (profile : Profile) {u : ℕ} (hu : 1 ≤ u) :
    ∀ r ∈ support (multiUserForgeryGame (scheme profile) u (trivialAdversary hu)),
      r.1 = false ∧ (∀ i : Fin u, r.2.1 i = 0) ∧ r.2.2 .direct = 0 ∧ r.2.2 .verifier = 0 := by
  intro r hr
  unfold multiUserForgeryGame trivialAdversary at hr
  simp only [simulateQ_pure, StateT.run_pure, pure_bind, nonvacuity_verify_empty,
    withQueryCost, OracleComp.construct_pure, Bool.false_and, List.countP_nil] at hr
  rw [mem_support_bind_iff] at hr
  rcases hr with ⟨v, _, hr⟩
  rw [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  simp [QueryCounts.single]

/-- The trivial zero-query adversary respects any per-user signing limit `maxSignings`. -/
theorem nonvacuity_mu_withinSigningLimit_trivial (profile : Profile) {u : ℕ} (hu : 1 ≤ u)
    (maxSignings : ℕ) :
    MultiUserWithinSigningLimit (scheme profile) u maxSignings (trivialAdversary hu) := by
  unfold MultiUserWithinSigningLimit
  rw [prEvent_runWithRandomPermutation_support_congr _ _ (fun _ ↦ True) fun r hr ↦ ?_]
  · simp
  · simp [(trivial_support profile hu r hr).2.1]

/-- The trivial zero-query adversary satisfies `MultiUserHasQueryBound` in mode `{.direct, .verifier}`
for every `q`. -/
theorem nonvacuity_mu_hasQueryBound_trivial (profile : Profile) {u : ℕ} (hu : 1 ≤ u) (q : ℕ) :
    MultiUserHasQueryBound (scheme profile) u {.direct, .verifier} (trivialAdversary hu) q := by
  unfold MultiUserHasQueryBound
  rw [prEvent_runWithRandomPermutation_support_congr _ _ (fun _ ↦ True) fun r hr ↦ ?_]
  · simp
  · have hsum : ∑ kind ∈ ({.direct, .verifier} : Finset QueryKind), r.2.2 kind =
        r.2.2 .direct + r.2.2 .verifier := Finset.sum_pair (by decide)
    have h0 := (trivial_support profile hu r hr).2.2
    simp [hsum, h0.1, h0.2]

/-- The trivial zero-query adversary has zero advantage and satisfies the security inequality for
every `q` and `bits`. -/
theorem nonvacuity_mu_advantage_trivial (profile : Profile) {u : ℕ} (hu : 1 ≤ u)
    (q bits : ℕ) :
    multiUserAdvantage (scheme profile) u (trivialAdversary hu) = 0 ∧
      multiUserAdvantage (scheme profile) u (trivialAdversary hu) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  have hzero : multiUserAdvantage (scheme profile) u (trivialAdversary hu) = 0 := by
    unfold multiUserAdvantage
    rw [prEvent_runWithRandomPermutation_support_congr _ _ (fun _ ↦ False) fun r hr ↦ ?_]
    · simp
    · simp [(trivial_support profile hu r hr).1]
  exact ⟨hzero, hzero ▸ bot_le⟩

/-- Concrete `u = 1` reduction on `Spec.scheme`: single-user SUF-CMA implies 1-user MU-SUF-CMA. -/
theorem nonvacuity_mu_one_of_single (profile : Profile) (securityBits : ℕ)
    (h : StronglyUnforgeable (scheme profile) profile.limit {.direct, .verifier} securityBits) :
    MultiUserStronglyUnforgeable (scheme profile) 1 profile.limit {.direct, .verifier} securityBits :=
  (multiUserStronglyUnforgeable_one_iff _ _ _ _).mpr h

/-- Concrete `132`-bit and `128`-bit issue `#9` target propositions typecheck cleanly against
`Spec.scheme` and `Spec.Profile.limit`. -/
example : Prop :=
  MultiUserStronglyUnforgeable (scheme .standard) (maxUsers := 2 ^ 20)
    (maxSignings := Profile.standard.limit) (mode := {.direct, .verifier}) (securityBits := 132)

example : Prop :=
  MultiUserStronglyUnforgeable (scheme .automated) (maxUsers := 2 ^ 20)
    (maxSignings := Profile.automated.limit) (mode := {.direct, .verifier}) (securityBits := 132)

example : Prop :=
  MultiUserStronglyUnforgeable (scheme .standard) (maxUsers := 2 ^ 30)
    (maxSignings := Profile.standard.limit) (mode := {.direct, .verifier}) (securityBits := 128)

example : Prop :=
  MultiUserStronglyUnforgeable (scheme .automated) (maxUsers := 2 ^ 30)
    (maxSignings := Profile.automated.limit) (mode := {.direct, .verifier}) (securityBits := 128)

end Tests.MuSufCma
