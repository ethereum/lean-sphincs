module

public import Model.Quantum.RandomPermutationModel

/-!
# Strong unforgeability against a quantum adversary

The adversary gets one public key and shares the scheme's random permutation. It must return
a fresh, verifying message and signature within both budgets on the same run.
-/

@[expose] public section

open _root_.Quantum (QuantumOracleSpec)
open OracleComp MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model.Quantum

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The signing oracle of the game: a classical message, answered by a signature or `none`. -/
abbrev SigningOracle (Message Signature : Type) : QuantumOracleSpec.{0, 0} :=
  classicalOracle Message (Option Signature)

/-- An adversary against one key: from its public key, a quantum computation that queries
`π` and `π⁻¹` (`width` slots in parallel, choosing forward or inverse coherently) and the
signing oracle, and returns a message and a signature. -/
abbrev Adversary (width : ℕ) (PublicKey Message Signature : Type) :=
  PublicKey →
    QuantumComp (QuantumPermutationOracles width + SigningOracle Message Signature)
      (Message × Signature)

/-- What a run of the game returns. -/
structure GameResult where
  /-- Whether the forgery verifies and is fresh. -/
  won : Bool
  /-- The adversary's permutation rounds, not the number of slots. -/
  directCalls : ℕ
  /-- All signing requests, including repeats and failures. -/
  signCalls : ℕ

/-- Generate a key from `seed`, run the adversary and verify its forgery, all at the same
permutation `σ`. A new signature on a previously signed message still counts as a forgery. -/
noncomputable def forgeryGame [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width : ℕ) (σ : Equiv.Perm KeccakState) (seed : Seed)
    (adversary : Adversary width PublicKey Message Signature) : @Measure GameResult ⊤ :=
  -- Give the public key to the adversary and keep the secret key for the signing oracle.
  let keys := deterministic σ (scheme.generateKeys seed)
  let publicKey := keys.1
  let sign := fun message ↦ deterministic σ (scheme.sign keys.2 message)
  -- Start with an empty signing transcript and both counts at zero.
  let runs := runWithCounts width σ sign (adversary publicKey)
  -- Check the forgery against the transcript of the very same run.
  @Measure.map _ _ ⊤ ⊤ (fun run ↦
    let output := run.1
    let forgery := output.1
    let transcript := output.2
    let counts := run.2
    let verified := deterministic σ (scheme.verify publicKey forgery.1 forgery.2)
    { won := verified && decide ((forgery.1, some forgery.2) ∉ transcript)
      directCalls := counts.1
      signCalls := counts.2 }) runs

/-- The probability of winning within `q` permutation rounds and `maxSignings` signing requests,
averaged over a uniform permutation and the scheme's own seed distribution. -/
noncomputable def advantage [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width maxSignings q : ℕ) (adversary : Adversary width PublicKey Message Signature) : ℝ≥0∞ :=
  (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞)⁻¹ *
    ∑ σ : Equiv.Perm KeccakState, ∑' seed : Seed,
      Pr{let sampled ← scheme.sampleSeed}[sampled = seed] *
        forgeryGame scheme width σ seed adversary
          {r | r.won = true ∧ r.directCalls ≤ q ∧ r.signCalls ≤ maxSignings}

/-- Every adversary wins within the budgets with probability at most `bound`. The adversary
may exceed either budget on other runs. -/
def StronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width maxSignings q : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ adversary : Adversary width PublicKey Message Signature,
    advantage scheme width maxSignings q adversary ≤ bound

end leanSphincs.Model.Quantum
