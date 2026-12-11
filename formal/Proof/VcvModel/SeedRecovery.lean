module

public import Proof.VcvModel.SufCma

/-!
# Seed-recovery resistance under chosen-message attacks (VCVio internal formulation)
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.VcvModel

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- An adversary against seed recovery. -/
abbrev SeedAdversary (Seed PublicKey Message Signature : Type) :=
  PublicKey → OracleComp (RandomPermutationOracles + SigningOracle 1 Message Signature) Seed

/-- The seed-recovery game (VCVio internal formulation). -/
noncomputable def seedRecoveryGame [DecidableEq PublicKey]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : SeedAdversary Seed PublicKey Message Signature) :
    OracleComp RandomPermutationOracles (Bool × QueryCounts) := do
  let seed ← liftM scheme.sampleSeed
  let ((publicKey, secretKey), keygenCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys seed)
  let (candidate, _log, counts) ←
    (simulateQ (countedOracles scheme fun _ : Fin 1 ↦ secretKey) (adversary publicKey)).run ([], 0)
  let ((derivedKey, _), verifyCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys candidate)
  return (decide (derivedKey = publicKey),
    counts + QueryCounts.single .keygen keygenCalls + QueryCounts.single .verifier verifyCalls)

/-- Seed-recovery advantage (VCVio internal formulation). -/
noncomputable def seedRecoveryAdvantage [DecidableEq PublicKey]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (mode : Finset QueryKind) (q : ℕ) (adversary : SeedAdversary Seed PublicKey Message Signature) :
    ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (seedRecoveryGame scheme adversary)}[
    result.1 = true ∧ result.2.work mode ≤ q]

/-- Seed-recovery resistance (VCVio internal formulation). -/
def SeedRecoveryResistant [DecidableEq PublicKey]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (mode : Finset QueryKind) (securityBits : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : SeedAdversary Seed PublicKey Message Signature,
    seedRecoveryAdvantage scheme mode q adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanSphincs.VcvModel

end
