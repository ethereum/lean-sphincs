module

public import Model.SufCma
public import Proof.VcvModel.Costs

/-!
# Strong unforgeability (SUF-CMA, VCVio internal formulation)
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.VcvModel

export Model (QueryKind QueryKind.sign QueryKind.signTarget QueryKind.direct QueryKind.keygen
  QueryKind.signer QueryKind.verifier QueryCounts QueryCounts.single QueryCounts.work GameResult)

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The signing oracle of the game. -/
abbrev SigningOracle (numUsers : ℕ) (Message Signature : Type) :=
  Fin numUsers × Message →ₒ Option Signature

/-- An adversary against `numUsers` users. -/
abbrev Adversary (numUsers : ℕ) (PublicKey Message Signature : Type) :=
  (Fin numUsers → PublicKey) →
    OracleComp (RandomPermutationOracles + SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)

/-- The adversary's oracles in the game. -/
noncomputable def countedOracles {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (secretKeys : Fin numUsers → SecretKey) :
    QueryImpl (RandomPermutationOracles + SigningOracle numUsers Message Signature)
      (StateT (QueryLog (SigningOracle numUsers Message Signature) × QueryCounts)
        (OracleComp RandomPermutationOracles))
  | .inl t => do
      modify fun state ↦ (state.1, state.2 + QueryCounts.single .direct (permutationCallCost t))
      liftM (RandomPermutationOracles.query t)
  | .inr (user, message) => do
      let (answer, calls) ←
        liftM (withQueryCost permutationCallCost (scheme.sign (secretKeys user) message))
      modify fun state ↦ (state.1 ++ [⟨(user, message), answer⟩],
        state.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer calls)
      return answer

/-- The SUF-CMA game (VCVio internal formulation). -/
noncomputable def forgeryGame [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : Adversary numUsers PublicKey Message Signature) :
    OracleComp RandomPermutationOracles GameResult := do
  let keys ← Fin.mOfFn numUsers fun _ ↦ do
    let seed ← liftM scheme.sampleSeed
    withQueryCost permutationCallCost (scheme.generateKeys seed)
  let publicKeys := fun user ↦ (keys user).1.1
  let secretKeys := fun user ↦ (keys user).1.2
  let ((user, message, signature), log, counts) ←
    (simulateQ (countedOracles scheme secretKeys) (adversary publicKeys)).run ([], 0)
  let (verified, verifierCalls) ←
    withQueryCost permutationCallCost (scheme.verify (publicKeys user) message signature)
  return {
    won := verified &&
      decide (¬∃ entry ∈ log, entry.1 = (user, message) ∧ entry.2 = some signature)
    counts := counts + QueryCounts.single .keygen (∑ user, (keys user).2) +
      QueryCounts.single .signTarget (log.countP fun entry ↦ entry.1.1 = user) +
      QueryCounts.single .verifier verifierCalls }

/-- SUF-CMA advantage (VCVio internal formulation). -/
noncomputable def advantage [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (bounds : List (Finset QueryKind × ℕ)) (mode : Finset QueryKind) (q : ℕ)
    (adversary : Adversary numUsers PublicKey Message Signature) : ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[
    result.won = true ∧ result.counts.work mode ≤ q ∧
      ∀ bound ∈ bounds, result.counts.work bound.1 ≤ bound.2]

/-- SUF-CMA security (VCVio internal formulation). -/
def StronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxUsers : ℕ) (bounds : List (Finset QueryKind × ℕ)) (mode : Finset QueryKind)
    (securityBits : ℕ) : Prop :=
  ∀ numUsers : ℕ, 1 ≤ numUsers → numUsers ≤ maxUsers →
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : Adversary numUsers PublicKey Message Signature,
    advantage scheme bounds mode q adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanSphincs.VcvModel

end
