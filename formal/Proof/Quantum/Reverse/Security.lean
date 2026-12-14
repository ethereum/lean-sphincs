module

public import Statements.Security
public import Proof.Quantum.Reverse.SecurityBridge
public import Proof.Quantum.Reverse.Derandom
public import Proof.Quantum.Reverse.Eval

@[expose] public section

/-!
# The RPM game with measured queries is secure

A quantum adversary of the game whose direct ports measure the query input before answering it with
a uniformly random permutation (`classicalPermutation`) wins at most as often as one deterministic
query tree within its budgets (`derandomize`), whose compiled one-user adversary of the statement's
`Model.forgeryGame` wins within the same budgets exactly as often (`avg_le_forgeryGame`). Paying the
920 calls of an accepting verification (`secure_of_forgeryGame`), the statement's one-user security
in the counting mode `{direct, verifier}` (`unforgeabilityStandardUsers`,
`unforgeabilityAutomatedUsers`) bounds the winning probability by `(q + 920) · 2^-159`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Reverse

open Model Spec

/-- One-user security of the statement in the counting mode `{direct, verifier}` with 159 bits and
the signing bound `limit` makes the measured-query RPM game secure with `(q + 920) · 2^-159`. -/
theorem secure_classicalPermutation (p : Profile) {limit : ℕ}
    (hS : StronglyUnforgeable (scheme p) 1 [({.signTarget}, limit)] {.direct, .verifier} 159) :
    Secure (uniform PermWorld) classicalPermutation (permHonest p) limit
      fun q ↦ ((q + 920 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 159 :=
  secure_of_forgeryGame p hS fun _ _ ha ↦ by
    obtain ⟨t, hfit, hle⟩ := derandomize p ha
    exact ⟨adversary t, hle.trans (avg_le_forgeryGame p t hfit)⟩

/-- **Standard profile.** With at most 130,687 signing requests and `q` measured direct calls, the
RPM game is won with probability at most `(q + 920) · 2^-159`. -/
theorem secure_standard :
    Secure (uniform PermWorld) classicalPermutation (permHonest .standard) 130_687
      fun q ↦ ((q + 920 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 159 :=
  secure_classicalPermutation .standard unforgeabilityStandardUsers

/-- **Automated profile.** With at most 33,981,680 signing requests and `q` measured direct calls,
the RPM game is won with probability at most `(q + 920) · 2^-159`. -/
theorem secure_automated :
    Secure (uniform PermWorld) classicalPermutation (permHonest .automated) 33_981_680
      fun q ↦ ((q + 920 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 159 :=
  secure_classicalPermutation .automated unforgeabilityAutomatedUsers

end leanSphincs.QuantumGame.Reverse

end
