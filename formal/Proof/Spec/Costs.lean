module

public import Model.Costs
public import Proof.Spec.CountVerify
public import Proof.Spec.SigningCost

@[expose] public section

/-! The worst-case permutation calls of key generation and of verification of the scheme of
`Scheme/Spec.lean` (`costsAtMost`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Spec

open Model

/-- The worst case of key generation and of verification for a profile. -/
theorem costsAtMost (p : Profile) :
    CostsAtMost (scheme p) (keygenCalls p.b) verifyCalls := by
  refine ⟨fun σ seed ↦ ?_, fun σ pk message signature ↦ ?_⟩
  · simp only [scheme, simulateQ_keygen_cost]
    have h := keygen_calls (hashesOf σ) (hashesOf_sized σ) seed.toList (by simp) p.b
      (by cases p <;> decide)
    simp [h]
  · simp only [scheme, simulateQ_verify_cost]
    have h := verify_calls_le (hashesOf σ) (hashesOf_sized σ) pk message.toList signature
    simp [Nat.not_lt.mpr h]

end leanSphincs.Spec
