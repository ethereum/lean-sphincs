module

public import Model.Quantum.RandomPermutationModel

/-!
# Strong unforgeability (SUF-CMA) against a quantum adversary

The SUF-CMA game of a signature scheme in the quantum random permutation model (QRPM), with
`numUsers` users, each with a key generated from its own seed, the seeds sampled independently;
security bounds the adversary for every number of users from `1` to `maxUsers`.

The adversary gets every public key, makes parallel coherent XOR superposition queries to the
shared random permutation `π` and its inverse `π⁻¹` (`width` slots per round, choosing direction
coherently in each slot), and makes classical signing requests for any user. It wins if it returns
a user, a message, and a verifying signature that the signing oracle never returned for that user
and message on the same run.

The game returns whether the adversary wins and a count for each kind of work of the run
(`QueryKind`). A counting mode is a set of kinds: the work of a run in that mode is the sum of its
counts of these kinds. Security in a mode, up to `maxSignings` signatures, bounds for every
adversary the probability that it wins with work at most `q` in that mode and with at most
`maxSignings` signing requests for the user of the forgery (`signTarget`).

## External dependencies

Beyond `Model/Quantum/RandomPermutationModel.lean`, this module depends on:
- **VCVio**: `QuantumOracleSpec`, `QReg`, `QComp`, `QComp.act`, `QComp.pi`, `SubInstrument.relabel`.
- **Mathlib**: `ENNReal`, `Finset`, `Finset.sum`.
-/

@[expose] public section

open _root_.Quantum
open scoped ENNReal

namespace leanSphincs.Model.Quantum

/-- The kinds of work that the quantum game counts. -/
inductive QueryKind where
  /-- All classical signing requests across all users, including repeats and failures. -/
  | sign
  /-- Classical signing requests for the user of the forgery only. -/
  | signTarget
  /-- The adversary's quantum permutation rounds (each round evaluates `width` slots in parallel). -/
  | direct
deriving DecidableEq

/-- A count for each kind of work. -/
abbrev QueryCounts := QueryKind → ℕ

/-- The work of a run in the counting mode `countingMode`: the sum of its counts of the kinds in
`countingMode`. -/
def QueryCounts.work (counts : QueryCounts) (countingMode : Finset QueryKind) : ℕ :=
  ∑ kind ∈ countingMode, counts kind

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The signing oracle of the game: a user and a message, answered classically by a signature
under the key of that user, or by `none` if the signer gives up. -/
abbrev SigningOracle (numUsers : ℕ) (Message Signature : Type) : QuantumOracleSpec.{0, 0} :=
  classicalOracle (Fin numUsers × Message) (Option Signature)

/-- An adversary against `numUsers` users: from their public keys, a quantum computation that
queries `π` and `π⁻¹` (`width` slots in parallel per round, choosing forward or inverse coherently)
and the classical signing oracle, and returns a user, a message, and a signature. -/
abbrev Adversary (numUsers width : ℕ) (PublicKey Message Signature : Type) :=
  (Fin numUsers → PublicKey) →
    QuantumOracleComp (QuantumPermutationOracles width + SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)

/-- What a run of the game returns. -/
structure GameResult where
  /-- Whether the forgery verifies under the chosen user's public key and is fresh. -/
  won : Bool
  /-- The work of the run, for each kind; `sign` is summed over all users, and `signTarget` counts
  the signing requests for the user of the forgery only. -/
  counts : QueryCounts

/-- Run the adversary with its signing requests answered by `scheme.sign` (over the shared random
permutation), forwarding its quantum permutation rounds, counting those rounds, and recording every
signing request and answer. Local quantum operations affect neither the round count nor the log. -/
noncomputable def runAdversary {numUsers width : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (secretKeys : Fin numUsers → SecretKey)
    (program : QuantumOracleComp
      (QuantumPermutationOracles width + SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)) :
    QuantumOracleComp (QuantumRandomPermutationOracles width)
      ((Fin numUsers × Message × Signature) ×
        List ((Fin numUsers × Message) × Option Signature) × ℕ) :=
  go program [] 0
where
  go : {A : QReg} →
      QComp (QuantumPermutationOracles width + SigningOracle numUsers Message Signature)
        A UnitRegister (Fin numUsers × Message × Signature) →
      List ((Fin numUsers × Message) × Option Signature) → ℕ →
      QComp (QuantumRandomPermutationOracles width) A UnitRegister
        ((Fin numUsers × Message × Signature) ×
          List ((Fin numUsers × Message) × Option Signature) × ℕ)
    | _, .pure forgery, log, calls => .pure (forgery, log, calls)
    | _, .liftBind (.prim op) next, log, calls =>
        .liftBind (.prim op) fun resp ↦ go (next resp) log calls
    | _, .liftBind (.query (.inl port) E ℓ) next, log, calls =>
        .liftBind (.query (.inl port) E ℓ) fun resp ↦ go (next resp) log (calls + 1)
    | _, .liftBind (.query (.inr req) _ ℓ) next, log, calls =>
        (runClassical (scheme.sign (secretKeys req.1) req.2)).bind fun answer ↦
          (QComp.act (SubInstrument.relabel ℓ)).bind fun _ ↦
            go (next ⟨answer⟩) (log ++ [(req, answer)]) calls

/-- The game: for each user, sample a seed and generate a key pair, run the adversary on all public
keys with `runAdversary`, and verify the returned forgery under the chosen user's public key, all
over the same random permutation. A new signature on a previously signed message still counts as a
forgery. -/
noncomputable def forgeryGame [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width : ℕ) (adversary : Adversary numUsers width PublicKey Message Signature) :
    QuantumOracleComp (QuantumRandomPermutationOracles width) GameResult := do
  -- Sample an independent seed and generate the key pair for each user.
  let keys ← QComp.pi fun _ : Fin numUsers ↦ do
    let seed ← runProb scheme.sampleSeed
    runClassical (scheme.generateKeys seed)
  let publicKeys := fun user ↦ (keys user).1
  let secretKeys := fun user ↦ (keys user).2
  -- Run the adversary on all public keys, recording signing requests and permutation rounds.
  let run ← runAdversary scheme secretKeys (adversary publicKeys)
  let forgery := run.1
  let user := forgery.1
  let message := forgery.2.1
  let signature := forgery.2.2
  let transcript := run.2.1
  let directCalls := run.2.2
  -- Verify the forgery under the chosen user's public key.
  let verified ← runClassical (scheme.verify (publicKeys user) message signature)
  return {
    won := verified && decide (((user, message), some signature) ∉ transcript)
    counts := fun kind ↦ match kind with
      | .direct => directCalls
      | .sign => transcript.length
      | .signTarget => transcript.countP fun entry ↦ decide (entry.1.1 = user) }

/-- The probability that the adversary wins the game with work at most `q` in the counting mode
`countingMode` and with at most `maxSignings` signing requests for the user of the forgery, over a
uniform random permutation and independent user seeds. -/
noncomputable def advantage [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width maxSignings : ℕ) (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Adversary numUsers width PublicKey Message Signature) : ℝ≥0∞ :=
  runWithRandomPermutation width (forgeryGame scheme width adversary)
    {r | r.won = true ∧ r.counts.work countingMode ≤ q ∧
      r.counts .signTarget ≤ maxSignings}

/-- Strong unforgeability for up to `maxUsers` users, up to `maxSignings` signatures of the user
of the forgery, in the counting mode `countingMode`: for every number of users from `1` to
`maxUsers` and every adversary making `width` parallel coherent permutation queries per round, the
probability that the adversary wins with work at most `q` in `countingMode` and with at most
`maxSignings` signing requests for the user of the forgery is at most `bound`. `maxSignings` does
not limit the signing requests for the other users. Work of a kind outside `countingMode` is not
charged to `q`. With `maxUsers = 0` there is no number of users to bound, and every scheme
satisfies the definition. -/
def StronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxUsers width maxSignings : ℕ) (countingMode : Finset QueryKind)
    (q : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ numUsers : ℕ, 1 ≤ numUsers → numUsers ≤ maxUsers →
  ∀ adversary : Adversary numUsers width PublicKey Message Signature,
    advantage scheme width maxSignings countingMode q adversary ≤ bound

end leanSphincs.Model.Quantum
