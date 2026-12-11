module

public import Proof.VcvModel.SignatureScheme

/-!
# Correctness of a signature scheme (VCVio internal formulation)
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.VcvModel

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The correctness game (VCVio internal formulation). -/
def correctnessGame (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : OracleComp RandomPermutationOracles (Seed × Message)) :
    OracleComp RandomPermutationOracles Bool := do
  let (seed, message) ← adversary
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey message
  match response with
  | some signature => scheme.verify publicKey message signature
  | none => pure false

/-- Correctness up to `failure` (VCVio internal formulation). -/
def Correct (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : OracleComp RandomPermutationOracles (Seed × Message),
    QueryCostAtMost adversary permutationCallCost q →
      Pr{let accepted ← runWithRandomPermutation (correctnessGame scheme adversary)}[
        accepted = false] ≤ failure q

end leanSphincs.VcvModel

end
