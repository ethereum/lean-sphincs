module

public import Model.Costs

/-!
# Strong unforgeability with bounds on every path, a proof device

The statement (`Model/SufCma.lean`) counts the work of a run inside its game and bounds the counts
with probability one. The proofs bound the adversary's queries on every path of its computation
instead, and their game returns the winning bit alone (`plainForgeryGame`,
`StronglyUnforgeableOnPaths`). `Proof/Transfer/CountingModes.lean` derives the statement's notion from
this one. The same holds for the signing bound of `Model/Costs.lean` (`plainSigningCostGame`,
`SignsWithinOnPaths`).
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

/-- The adversary's own calls of `π` and `π⁻¹`, one each; coins and signing requests cost nothing here. -/
def ownCalls {Message : Type} : RandomPermutationOracles.Domain ⊕ Message → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => 0

/-- The adversary's signing requests, one each. -/
def signingRequests {Message : Type} : RandomPermutationOracles.Domain ⊕ Message → ℕ
  | .inl _ => 0
  | .inr _ => 1

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The game without counts: key generation, then the adversary, which queries coins, `π`, `π⁻¹` and
the signing oracle (each message and answer logged) and returns a message and a signature. It wins
when the verifier accepts them and the signing oracle never answered that message with that
signature. -/
noncomputable def plainForgeryGame [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature)) :
      OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM scheme.sampleSeed
  let (pk, secretKey) ← scheme.generateKeys seed
  let (((message, signature), log) :
      (Message × Signature) × QueryLog (Message →ₒ Option Signature)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Message →ₒ Option Signature))
          (OracleComp RandomPermutationOracles)) +
      QueryImpl.withLogging (spec := Message →ₒ Option Signature) (scheme.sign secretKey))
        (adversary pk)).run
  let verified ← scheme.verify pk message signature
  return verified && decide (¬∃ entry ∈ log, entry.1 = message ∧ entry.2 = some signature)

/-- Every adversary that itself makes at most `q` calls of `π` and `π⁻¹` and at most `maxSignings`
signing requests, on every path, wins the game without counts with probability at most
`(q + slack) · 2^-securityBits`. -/
def StronglyUnforgeableOnPaths [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings slack securityBits : ℕ) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature),
    (∀ pk : PublicKey, QueryCostAtMost (adversary pk) ownCalls q) →
    (∀ pk : PublicKey, QueryCostAtMost (adversary pk) signingRequests maxSignings) →
      Pr{let b ← runWithRandomPermutation (plainForgeryGame scheme adversary)}[b = true] ≤
        ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

/-- The signing game without counts: key generation from a uniform seed; the adversary, on the public
key, with `π`, `π⁻¹` and the signing oracle, outputs a message; the signer signs it. Returns the
answer and the signer's calls of `π` for that message. -/
noncomputable def plainSigningCostGame
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message) :
    OracleComp RandomPermutationOracles (Option Signature × ℕ) := do
  let seed ← liftM scheme.sampleSeed
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let message ← simulateQ
    (QueryImpl.ofLift RandomPermutationOracles (OracleComp RandomPermutationOracles) +
      (scheme.sign secretKey : QueryImpl (Message →ₒ Option Signature) _)) (adversary publicKey)
  withQueryCost permutationCallCost (scheme.sign secretKey message)

/-- `SignsWithin` with bounds on every path: every adversary that, on any public key, makes at most
`q` calls of `π` and `π⁻¹` and at most `maxSignings` signing requests on every path makes the signer
of its message return no signature or make more than `calls` calls of `π` with probability at most
`failure q`. -/
def SignsWithinOnPaths
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings calls : ℕ) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message,
    (∀ publicKey, QueryCostAtMost (adversary publicKey) ownCalls q) →
    (∀ publicKey, QueryCostAtMost (adversary publicKey) signingRequests maxSignings) →
      Pr{let out ← runWithRandomPermutation (plainSigningCostGame scheme adversary)}[
        out.1 = none ∨ calls < out.2] ≤ failure q

end leanSphincs.Model

end
