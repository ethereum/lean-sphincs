module

public import Model.Counting

/-!
# The costs of the honest parties

The work of the honest parties, in calls of `π`. The worst case of key generation and of one
verification, with probability one over the random permutation (`CostsAtMost`). A signature within a
number of calls, for a message chosen by an adversary that sees the public key and earlier
signatures, except with a small probability (`SignsWithin`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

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

/-- Key generation from a uniform seed; the adversary, on the public key, with `countedOracles`,
outputs a message; the signer signs it. Returns the answer and the signer's calls of `π` for that
message, and the counts of the adversary's phase. -/
noncomputable def signingCostGame
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message) :
    OracleComp RandomPermutationOracles ((Option Signature × ℕ) × QueryCounts) := do
  -- sample the seed and generate the keys
  let seed ← liftM scheme.sampleSeed
  let (publicKey, secretKey) ← scheme.generateKeys seed
  -- run the adversary on the public key, from an empty transcript and zero counts; it returns its
  -- message, and the oracles leave the transcript and the counts `sign`, `direct` and `signer`
  let (message, state) ←
    (simulateQ (countedOracles scheme secretKey) (adversary publicKey)).run ([], 0)
  -- sign the message, counting the signer's calls of `π`
  let (answer, calls) ← withQueryCost permutationCallCost (scheme.sign secretKey message)
  return ((answer, calls), state.2)

/-- Signing within `calls` calls of `π`, for a message an adversary chooses: every adversary that
makes at most `q` calls of `π` and `π⁻¹` and at most `maxSignings` signing requests, with probability
one, and then outputs a message, makes the signer of that message return no signature or make more
than `calls` calls of `π` with probability at most `failure q`, the key coming from a uniform seed
(`signingCostGame`). -/
def SignsWithin
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings calls : ℕ) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message,
    Pr{let out ← runWithRandomPermutation (signingCostGame scheme adversary)}[
      out.2 .direct ≤ q] = 1 →
    Pr{let out ← runWithRandomPermutation (signingCostGame scheme adversary)}[
      out.2 .sign ≤ maxSignings] = 1 →
      Pr{let out ← runWithRandomPermutation (signingCostGame scheme adversary)}[
        out.1.1 = none ∨ calls < out.1.2] ≤ failure q

end leanSphincs.Model

end
