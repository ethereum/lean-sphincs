module

public import Model.SignatureScheme

/-!
# The costs of the honest parties

The work of the honest parties, in calls of `π`. The worst case of key generation and of one
verification, with probability one over the random permutation (`CostsAtMost`). A signature within a
number of calls, against an adversary that chooses the seed and the message, except with a small
probability (`SignsWithin`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

/-- A computation with the total cost of the queries it makes, a query `t` costing `cost t`. -/
noncomputable def withQueryCost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (cost : ι → ℕ)
    (oa : OracleComp spec α) : OracleComp spec (α × ℕ) :=
  OracleComp.construct (fun a ↦ pure (a, 0))
    (fun t _ next ↦ do
      let u ← liftM (spec.query t)
      let r ← next u
      pure (r.1, cost t + r.2)) oa

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The fixed costs of the honest parties: with probability one over the random permutation, key
generation from any seed makes at most `keygenCalls` calls of `π`, and a verification of any message
and signature at most `verifyCalls`. -/
structure CostsAtMost
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (keygenCalls verifyCalls : ℕ) : Prop where
  keygen : ∀ seed : Seed,
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.generateKeys seed))}[keygenCalls < out.2] = 0
  verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.verify publicKey message signature))}[
      verifyCalls < out.2] = 0

/-- Signing within `calls` calls of `π`, against an adversary that chooses the seed and the message:
every adversary that makes at most `q` calls of `π` and `π⁻¹`, on every path, and then outputs a seed
and a message, makes the signer of that message, under the key of that seed, return no signature or
make more than `calls` calls of `π` with probability at most `failure q`. -/
def SignsWithin
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (calls : ℕ) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, ∀ adversary : OracleComp RandomPermutationOracles (Seed × Message),
    QueryCostAtMost adversary permutationCallCost q →
      Pr{let out ← runWithRandomPermutation (do
          let (seed, message) ← adversary
          let (_, secretKey) ← scheme.generateKeys seed
          withQueryCost permutationCallCost (scheme.sign secretKey message))}[
        out.1 = none ∨ calls < out.2] ≤ failure q

end leanSphincs.Model

end
