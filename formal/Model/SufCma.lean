module

public import Model.Counting

/-!
# Strong unforgeability (SUF-CMA)

The SUF-CMA game of a signature scheme in the random permutation model, with one key. The game
returns whether the adversary wins and a count for each kind of work of the run (`QueryKind`, in
`Model/Counting.lean`). A counting mode is a set of kinds: the work of a run in that mode is the sum
of its counts of these kinds. Security in a mode bounds the probability that an adversary wins by its
work in that mode.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The game: key generation, then the adversary with `countedOracles`, which returns a message and
a signature, then their verification. It returns whether the adversary wins (the verifier accepts
and the signing oracle never answered that message with that signature) and the counts of the run. -/
noncomputable def forgeryGame [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature)) :
      OracleComp RandomPermutationOracles (Bool × QueryCounts) := do
  -- sample the seed
  let seed ← liftM scheme.sampleSeed
  -- generate the keys, counting key generation's calls of `π`
  let ((publicKey, secretKey), keygenCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys seed)
  -- run the adversary on the public key, with access to coins, `π`, `π⁻¹` and the signing oracle,
  -- starting from an empty transcript and zero counts; it returns its forgery, and the oracles
  -- leave the signing transcript and the counts `sign`, `direct` and `signer`
  let ((message, signature), log, counts) ←
    (simulateQ (countedOracles scheme secretKey) (adversary publicKey)).run ([], 0)
  -- verify the forgery, counting the verifier's calls of `π`
  let (verified, verifierCalls) ←
    withQueryCost permutationCallCost (scheme.verify publicKey message signature)
  -- the adversary wins if the forgery verifies and the signing oracle never answered its message
  -- with its signature; the counts of the run are those of the adversary's phase, of key
  -- generation and of the verification
  return (verified && decide (¬∃ entry ∈ log, entry.1 = message ∧ entry.2 = some signature),
    counts + QueryCounts.single .keygen keygenCalls + QueryCounts.single .verifier verifierCalls)

/-- The probability that the adversary wins the game, over the seed, the adversary's coins and the
random permutation. -/
noncomputable def advantage [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature)) :
    ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[result.1 = true]

/-- The work of the game with this adversary in the counting mode `mode` (the sum of the counts of
the kinds in `mode`) is at most `q`, with probability one. -/
def HasQueryBound [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (mode : Finset QueryKind)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature))
    (q : ℕ) : Prop :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[
    (∑ kind ∈ mode, result.2 kind) ≤ q] = 1

/-- The adversary makes at most `maxSignings` signing requests, with probability one. -/
def WithinSigningLimit [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) (maxSignings : ℕ)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature)) :
    Prop :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[
    result.2 .sign ≤ maxSignings] = 1

/-- `securityBits` bits of SUF-CMA security up to `maxSignings` signatures in the counting mode
`mode`: every adversary that makes at most `maxSignings` signing requests and whose work in `mode`
is at most `q ≥ 1` wins with probability at most `q · 2^-securityBits`. Work of a kind outside `mode`
is not charged to `q`. -/
def StronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings : ℕ) (mode : Finset QueryKind) (securityBits : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature),
    WithinSigningLimit scheme maxSignings adversary →
    HasQueryBound scheme mode adversary q →
      advantage scheme adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanSphincs.Model

end
