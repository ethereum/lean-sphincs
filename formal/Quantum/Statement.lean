module

public import Quantum.ParallelGame
public import Quantum.Embedding
public import Quantum.ClassicalAdversary
public import Quantum.SpongeState
public import Proof.Rpm.Headline
public import Proof.Transfer.StatementGame
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The quantum security statement of leanSphincs in the QRPM

The headline shape of `quantum-security/qrpm-design.md`, §0, for leanSphincs as specified
(`Params.hyper18`, the two keys of `Statements/Security.lean`).

**Status: a definition, not a theorem.** `QuantumStronglyUnforgeableRpm P shape` is a `def` of
type `Prop`; this file, and the repository at this stage, prove it for no key `P` and no
constants `shape`. What is proved here is only what the definition implies for weaker
adversaries (`prEvent_forgeryGame_le_of_quantumStronglyUnforgeableRpm`: *if* the quantum
statement holds, the classical adversaries are bounded). The quantum theorems for
`standardUsersKey` and `automatedUsersKey`, the counterparts of `Rpm.standardUsers` and
`Rpm.automatedUsers` (`Proof/Rpm/Keys.lean`), are the goal of the later slices of the design note
and do not exist yet. Until they do, the specification's quantum security level is a claim of the
design note, not of the Lean development.

**The resources.** The adversary evaluates Keccak-f[1600] and its inverse `queries` times in all,
in `attacker_depth` sequential rounds of at most `attacker_parallelism` evaluations each on
disjoint registers, and obtains `num_signatures ≤ signatureLimit` signatures
(`Quantum/ParallelGame.lean`). The honest parties' evaluations are not counted in `queries`.

**The bound.** `qrpmBound shape queries attacker_depth` is

```
( ( C_grover · √(queries · effective_depth) + C_encoding · √queries + C_floor ) / 2^72
  + C_capacity · queries^(7/4) / 2^163 )²,    effective_depth = min attacker_depth queries,
```

for the explicit constants `shape = (C_grover, C_encoding, C_floor, C_capacity)`. The exponent
`72` is half the hash length `144 = 8 · hashBytes`: in amplitude, the square root of the
probability, each term is a count of adversary operations times `2^-72`, the Grover scaling for
a 144-bit target. Since `queries ≤ attacker_parallelism · attacker_depth`
(`Parallel.callsAtMost_of_widthAtMost_of_depthAtMost`), the leading term in processors and depth
reads `C_grover · attacker_depth · √attacker_parallelism`. The sequential statement is the case
`attacker_depth = queries`. The term in `2^-163` is the sponge's capacity term, `163 = 512 / 4 +
35`, the only term that depends on the capacity `512` rather than on the hash length.

**The statement.** `QuantumStronglyUnforgeableRpm P shape`: for the key `P`, every parallel
quantum adversary within the budgets wins the SUF-CMA game of `Quantum/ParallelGame.lean` against
leanSphincs over the random permutation (`Rpm.rpmScheme`, the scheme of the classical
`StronglyUnforgeable`) with probability at most `qrpmBound shape queries attacker_depth`. The game's
state type is the sponge state `SpongeState` through `keccakStateEquiv`.

**The classical case.** `QuantumStronglyUnforgeableRpm` restricted to classical adversaries is the
classical statement's form: `prEvent_forgeryGame_le_of_quantumStronglyUnforgeableRpm`. This is
how the classical theorems `Rpm.standardUsers` and `Rpm.automatedUsers` behind
`Statements/Security.lean` become instances of the quantum ones once those are proved (design
note §6).
-/

open OracleComp OracleSpec leanSphincs.Model
open scoped ENNReal

namespace leanSphincs.Quantum

/-- **The constants of the bound**, named `C_…` to keep them apart from the parameters of
leanSphincs itself (`Params`) and from the sponge's capacity. -/
structure BoundShape where
  /-- The coefficient of `√(queries · effective_depth)`: the Grover term for the hidden 144-bit
  targets, the hiding hybrid and FORS coverage (design note §0, §3.4, §3.5). -/
  C_grover : ℝ
  /-- The coefficient of `√queries`: the WOTS+C encoding term (design note §3.5, §4). -/
  C_encoding : ℝ
  /-- The constant term: the honest parties' reads of the oracle's table (design note §3.6). -/
  C_floor : ℝ
  /-- The coefficient of `queries^(7/4) / 2^163`: the sponge's capacity term (design note
  §3.5). -/
  C_capacity : ℝ

/-- The depth that enters the bound: a round cannot hold more calls than the adversary makes in
all, so `attacker_depth` beyond `queries` buys nothing. -/
def effectiveDepth (queries attacker_depth : ℕ) : ℕ := min attacker_depth queries

/-- **The bound** of the statement, as a real number (design note §0). -/
noncomputable def qrpmBound (shape : BoundShape) (queries attacker_depth : ℕ) : ℝ :=
  ((shape.C_grover * Real.sqrt (queries * effectiveDepth queries attacker_depth) +
      shape.C_encoding * Real.sqrt queries + shape.C_floor) / 2 ^ 72 +
    shape.C_capacity * (queries : ℝ) ^ ((7 : ℝ) / 4) / 2 ^ 163) ^ 2

/-- **Strong unforgeability of leanSphincs against quantum adversaries in the QRPM**, for the
key `P`: every parallel quantum adversary that makes at most `queries` evaluations of
Keccak-f[1600] and its inverse, in at most `attacker_depth` rounds, and obtains at most
`num_signatures ≤ signatureLimit` signatures, forges with probability at most
`qrpmBound shape queries attacker_depth`. The scheme is leanSphincs over the random permutation
(`Rpm.rpmScheme`, the scheme of the classical `StronglyUnforgeable`) with the winning condition of
the classical statement's game (`SignatureScheme.withWin`, `Proof/Transfer/StatementGame.lean`): a
forgery is a message with a signature, and it wins when the signer was asked at most
`signatureLimit` times and never answered that message with that signature.

This is the statement to be proved, not a result: at this stage no theorem has
`QuantumStronglyUnforgeableRpm P shape` as its conclusion for any `P` or `shape`. -/
def QuantumStronglyUnforgeableRpm (P : Params) (shape : BoundShape) : Prop :=
  letI := P
  ∀ queries attacker_depth num_signatures : ℕ,
    ∀ A : SufCma.Parallel.Adversary PublicKey Message (Option Signature) (Message × Signature)
      SpongeState,
      num_signatures ≤ signatureLimit →
      (∀ pk, SufCma.Parallel.CallsAtMost (A pk) queries) →
      (∀ pk, SufCma.Parallel.DepthAtMost (A pk) attacker_depth) →
      (∀ pk, SufCma.Parallel.SigningRequestsAtMost (A pk) num_signatures) →
        SufCma.Parallel.winProb (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv A ≤
          ENNReal.ofReal (qrpmBound shape queries attacker_depth)

/-- The statement, as the parallel SUF-CMA notion of `Quantum/ParallelGame.lean` at the limit
`signatureLimit` with the bound `qrpmBound shape`. -/
theorem quantumStronglyUnforgeableRpm_iff (P : Params) (shape : BoundShape) :
    QuantumStronglyUnforgeableRpm P shape ↔
      letI := P
      SufCma.Parallel.QuantumStronglyUnforgeable (Rpm.rpmScheme.withWin signatureLimit)
        keccakStateEquiv signatureLimit
        fun queries attacker_depth ↦ ENNReal.ofReal (qrpmBound shape queries attacker_depth) := by
  constructor
  · intro h
    exact fun queries attacker_depth A hq hd hs ↦ h queries attacker_depth _ A le_rfl hq hd hs
  · intro h
    exact fun queries attacker_depth num_signatures A hn hq hd hs ↦
      h queries attacker_depth A hq hd fun pk ↦ IPFunctor.IFreeM.IsChargeBound.mono (hs pk) hn

/-- **The classical adversaries are covered**: under `QuantumStronglyUnforgeableRpm P shape`,
every classical adversary of the classical statement's game (`Model.forgeryGame`, the game of
`StronglyUnforgeable`) that itself makes at most `queries` calls of `π` and `π⁻¹` and at most
`signatureLimit` signing requests forges, against the lazily sampled random permutation, with
probability at most `qrpmBound shape queries queries`: a classical adversary makes its calls one
at a time, so its depth is its number of calls. -/
theorem prEvent_forgeryGame_le_of_quantumStronglyUnforgeableRpm {P : Params} {shape : BoundShape}
    (h : QuantumStronglyUnforgeableRpm P shape) :
    letI := P
    ∀ queries : ℕ,
      ∀ adversary : PublicKey →
        OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature))
          (Message × Signature),
      (∀ pk, QueryCostAtMost (adversary pk) adversaryPermutationCost queries) →
      (∀ pk, QueryCostAtMost (adversary pk) signingRequestCost signatureLimit) →
        Pr{let b ← runWithRandomPermutation (forgeryGame Rpm.rpmScheme adversary)}[b = true] ≤
          ENNReal.ofReal (qrpmBound shape queries queries) := by
  intro queries adversary hq hs
  rw [Transfer.forgeryGame_eq_withWin Rpm.rpmScheme signatureLimit adversary hs]
  exact SufCma.prEvent_forgeryGame_le_of_quantumStronglyUnforgeable _ _ adversary
    (SufCma.Parallel.QuantumStronglyUnforgeable.sequential _ _
      ((quantumStronglyUnforgeableRpm_iff P shape).mp h)) hq hs

end leanSphincs.Quantum

end
