module

public import Quantum.ParallelGame
public import Quantum.Embedding
public import Quantum.ClassicalAdversary
public import Quantum.SpongeState
public import Proof.Rpm.Headline
public import Proof.Transfer.CountingModes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The quantum security statement of leanSphincs in the QRPM

The headline shape of `quantum-security/qrpm-design.md`, §0, for leanSphincs as specified
(`Params.hyper18`, the two pruning profiles of `Statements/Security.lean`).

**Status: a definition, not a theorem.** `QuantumStronglyUnforgeableRpm P shape` is a `def` of
type `Prop`; this file, and the repository at this stage, prove it for no pruning profile `P` and no
constants `shape`. What is proved here is only what the definition implies for weaker
adversaries (`prEvent_plainForgeryGame_le_of_quantumStronglyUnforgeableRpm`: *if* the quantum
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

**The statement.** `QuantumStronglyUnforgeableRpm P shape`: for the pruning profile `P`, every
parallel quantum adversary within the budgets wins the SUF-CMA game of
`Quantum/ParallelGame.lean` against leanSphincs over the random permutation (`Rpm.rpmScheme`, the
scheme of the classical `StronglyUnforgeable`) with probability at most
`qrpmBound shape queries attacker_depth`, for budgets with
`queries · effective_depth ≥ shape.W_min`. The game's state type is the sponge state `SpongeState`
through `keccakStateEquiv`.

**The least work `W_min`.** The proof's bad fractions are unions over the honest hash rounds,
about `honestRoundBound · 2^-144` (`Quantum/ProfileRounds.lean`): a floor on the forging
probability that holds for every adversary, about `2^-87` for the standard and `2^-79` for the
automated pruning profile. It is a modelling artifact, not a security property, and it is absorbed
into the `C_grover` term by stating the bound only for budgets of work at least `W_min`
(`quantum-security/OPEN-DECISIONS.md` §1.4). This excludes no adversary: the budgets are upper
bounds, so every adversary also satisfies budgets rounded up to that work, and the bound at those
budgets applies to it (`winProb_le_of_quantumStronglyUnforgeableRpm_of_le`; with the rounding
`max queries (workRoot W_min)` and `max attacker_depth (workRoot W_min)`:
`winProb_le_of_quantumStronglyUnforgeableRpm`). Like the cap on the queries that are not on the
target in the classical statement, `W_min` is a side condition that does not enter the bits of
security, which are read off the bound at large budgets. `floor_absorbed` is the step that
absorbs a floor `ε` with `ε · 2^144 ≤ C_grover² · W_min`.

**The resources against the classical statement's.** The classical statement
(`Model/SufCma.lean`) counts the work of a run by kind and charges the kinds of a counting mode to
one bound `q`; its headline theorems are in the mode `{direct, verifier}`. The quantum statement
keeps the kinds apart as resources, as it keeps depth and width apart: the adversary's own calls
(`queries`, in `attacker_depth` rounds) and its signing requests (`num_signatures`) are bounded
separately, and the honest parties' calls, the verification's included, are not charged. A bound
by separate resources and a bound by their sum are not comparable in general, since an adversary
may choose the kind of its next query adaptively or at random; the resources are the finer
statement for the quantum case, and the classical corollaries below read the quantum bound in
the classical forms.

**The classical case.** `QuantumStronglyUnforgeableRpm` restricted to classical adversaries gives
the classical statement's form with bounds on every path
(`prEvent_plainForgeryGame_le_of_quantumStronglyUnforgeableRpm`, the game without counts of
`Proof/Transfer/OnPaths.lean`) and the counted form in the mode `{direct}`
(`advantage_le_of_quantumStronglyUnforgeableRpm`, by the cut adversary of
`Proof/Transfer/CountingModes.lean`). This is how the classical theorems `Rpm.standardUsers` and
`Rpm.automatedUsers` behind `Statements/Security.lean` become instances of the quantum ones once
those are proved (design note §6); the mode `{direct, verifier}` of the headline is reached from
the on-paths form as in `Proof/Transfer/VerifierMode.lean`, for a linear bound. The classical
budget `q` is rounded up to `max q (workRoot W_min)` there.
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
  /-- **The least work** the bound is stated for: budgets with
  `queries · effective_depth ≥ W_min`. It absorbs the floor of the honest rounds' bad fractions
  into the `C_grover` term and excludes no adversary
  (`winProb_le_of_quantumStronglyUnforgeableRpm`). -/
  W_min : ℕ

/-- The depth that enters the bound: a round cannot hold more calls than the adversary makes in
all, so `attacker_depth` beyond `queries` buys nothing. -/
def effectiveDepth (queries attacker_depth : ℕ) : ℕ := min attacker_depth queries

/-- **The bound** of the statement, as a real number (design note §0). -/
noncomputable def qrpmBound (shape : BoundShape) (queries attacker_depth : ℕ) : ℝ :=
  ((shape.C_grover * Real.sqrt (queries * effectiveDepth queries attacker_depth) +
      shape.C_encoding * Real.sqrt queries + shape.C_floor) / 2 ^ 72 +
    shape.C_capacity * (queries : ℝ) ^ ((7 : ℝ) / 4) / 2 ^ 163) ^ 2

/-- **The bound as a function of the budgets**: `qrpmBound shape queries attacker_depth` when
`queries · effective_depth ≥ W_min`, and the trivial bound `⊤` below. -/
noncomputable def qrpmBudgetBound (shape : BoundShape) (queries attacker_depth : ℕ) : ℝ≥0∞ :=
  if shape.W_min ≤ queries * effectiveDepth queries attacker_depth then
    ENNReal.ofReal (qrpmBound shape queries attacker_depth)
  else ⊤

/-- **Strong unforgeability of leanSphincs against quantum adversaries in the QRPM**, for the
pruning profile `P`: every parallel quantum adversary that makes at most `queries` evaluations of
Keccak-f[1600] and its inverse, in at most `attacker_depth` rounds, and obtains at most
`num_signatures ≤ signatureLimit` signatures, forges with probability at most
`qrpmBound shape queries attacker_depth`, for budgets with
`queries · effective_depth ≥ shape.W_min`. The side condition excludes no adversary
(`winProb_le_of_quantumStronglyUnforgeableRpm`). The scheme is leanSphincs over the random permutation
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
      shape.W_min ≤ queries * effectiveDepth queries attacker_depth →
        SufCma.Parallel.winProb (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv A ≤
          ENNReal.ofReal (qrpmBound shape queries attacker_depth)

/-- The statement, as the parallel SUF-CMA notion of `Quantum/ParallelGame.lean` at the limit
`signatureLimit` with the bound `qrpmBudgetBound shape`. -/
theorem quantumStronglyUnforgeableRpm_iff (P : Params) (shape : BoundShape) :
    QuantumStronglyUnforgeableRpm P shape ↔
      letI := P
      SufCma.Parallel.QuantumStronglyUnforgeable (Rpm.rpmScheme.withWin signatureLimit)
        keccakStateEquiv signatureLimit
        fun queries attacker_depth ↦ qrpmBudgetBound shape queries attacker_depth := by
  constructor
  · intro h queries attacker_depth A hq hd hs
    show _ ≤ qrpmBudgetBound shape queries attacker_depth
    unfold qrpmBudgetBound
    split_ifs with hW
    · exact h queries attacker_depth _ A le_rfl hq hd hs hW
    · exact le_top
  · intro h queries attacker_depth num_signatures A hn hq hd hs hW
    have h' : _ ≤ qrpmBudgetBound shape queries attacker_depth :=
      h queries attacker_depth A hq hd fun pk ↦ IPFunctor.IFreeM.IsChargeBound.mono (hs pk) hn
    rwa [qrpmBudgetBound, ite_eq_left hW] at h'

/-! ## The least work excludes no adversary -/

/-- **The statement at rounded-up budgets**: an adversary within the budgets `queries`,
`attacker_depth` is also within any larger budgets, so the bound at larger budgets of work at
least `W_min` applies to it. -/
theorem winProb_le_of_quantumStronglyUnforgeableRpm_of_le {P : Params} {shape : BoundShape}
    (h : QuantumStronglyUnforgeableRpm P shape) :
    letI := P
    ∀ {queries attacker_depth num_signatures queries' attacker_depth' : ℕ}
      (A : SufCma.Parallel.Adversary PublicKey Message (Option Signature) (Message × Signature)
        SpongeState),
      num_signatures ≤ signatureLimit →
      (∀ pk, SufCma.Parallel.CallsAtMost (A pk) queries) →
      (∀ pk, SufCma.Parallel.DepthAtMost (A pk) attacker_depth) →
      (∀ pk, SufCma.Parallel.SigningRequestsAtMost (A pk) num_signatures) →
      queries ≤ queries' → attacker_depth ≤ attacker_depth' →
      shape.W_min ≤ queries' * effectiveDepth queries' attacker_depth' →
        SufCma.Parallel.winProb (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv A ≤
          ENNReal.ofReal (qrpmBound shape queries' attacker_depth') :=
  fun A hn hq hd hs hq' hd' hW ↦
    h _ _ _ A hn (fun pk ↦ IPFunctor.IFreeM.IsChargeBound.mono (hq pk) hq')
      (fun pk ↦ IPFunctor.IFreeM.IsChargeBound.mono (hd pk) hd') hs hW

/-- The budget every budget is rounded up to: `⌊√W⌋ + 1`, whose square exceeds `W`. -/
def workRoot (W : ℕ) : ℕ := Nat.sqrt W + 1

/-- Budgets rounded up to `workRoot W` have work at least `W`. -/
theorem le_mul_effectiveDepth_max (W queries attacker_depth : ℕ) :
    W ≤ max queries (workRoot W) *
      effectiveDepth (max queries (workRoot W)) (max attacker_depth (workRoot W)) := by
  have hroot : W < workRoot W * workRoot W := Nat.lt_succ_sqrt W
  have hq : workRoot W ≤ max queries (workRoot W) := le_max_right _ _
  have hd : workRoot W ≤
      effectiveDepth (max queries (workRoot W)) (max attacker_depth (workRoot W)) :=
    le_min (le_max_right _ _) (le_max_right _ _)
  exact hroot.le.trans (Nat.mul_le_mul hq hd)

/-- **The least work excludes no adversary**: under the statement, every adversary within the
budgets `queries`, `attacker_depth` forges with probability at most the bound at the budgets
rounded up to `workRoot W_min`. -/
theorem winProb_le_of_quantumStronglyUnforgeableRpm {P : Params} {shape : BoundShape}
    (h : QuantumStronglyUnforgeableRpm P shape) :
    letI := P
    ∀ {queries attacker_depth num_signatures : ℕ}
      (A : SufCma.Parallel.Adversary PublicKey Message (Option Signature) (Message × Signature)
        SpongeState),
      num_signatures ≤ signatureLimit →
      (∀ pk, SufCma.Parallel.CallsAtMost (A pk) queries) →
      (∀ pk, SufCma.Parallel.DepthAtMost (A pk) attacker_depth) →
      (∀ pk, SufCma.Parallel.SigningRequestsAtMost (A pk) num_signatures) →
        SufCma.Parallel.winProb (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv A ≤
          ENNReal.ofReal (qrpmBound shape (max queries (workRoot shape.W_min))
            (max attacker_depth (workRoot shape.W_min))) :=
  fun A hn hq hd hs ↦ winProb_le_of_quantumStronglyUnforgeableRpm_of_le h A hn hq hd hs
    (le_max_left _ _) (le_max_left _ _) (le_mul_effectiveDepth_max _ _ _)

/-- **A floor is absorbed by the least work**: a constant `ε` in probability, with
`ε · 2^144 ≤ C_grover² · W_min`, is at most the `C_grover` term at work `W_min` in amplitude. -/
theorem floor_absorbed {ε C W : ℝ} (hC : 0 ≤ C) (hε : ε * 2 ^ 144 ≤ C ^ 2 * W) :
    Real.sqrt ε ≤ C * Real.sqrt W / 2 ^ 72 := by
  have h72 : (0 : ℝ) < 2 ^ 72 := by positivity
  rw [le_div_iff₀ h72]
  calc Real.sqrt ε * 2 ^ 72 = Real.sqrt ε * Real.sqrt (2 ^ 144) := by
        rw [show (2 : ℝ) ^ 144 = (2 ^ 72) ^ 2 by norm_num, Real.sqrt_sq h72.le]
    _ = Real.sqrt (ε * 2 ^ 144) := (Real.sqrt_mul' _ (by positivity)).symm
    _ ≤ Real.sqrt (C ^ 2 * W) := Real.sqrt_le_sqrt hε
    _ = C * Real.sqrt W := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

/-- **The classical adversaries are covered, with bounds on every path**: under
`QuantumStronglyUnforgeableRpm P shape`, every classical adversary of the game without counts
(`Model.plainForgeryGame`, the game of `StronglyUnforgeableOnPaths`) that itself makes at most
`queries` calls of `π` and `π⁻¹` and at most `signatureLimit` signing requests on every path
forges, against the lazily sampled random permutation, with probability at most
`qrpmBound shape q q` at `q = max queries (workRoot W_min)`: a classical adversary makes its
calls one at a time, so its depth is its number of calls, and the budget is rounded up to the
least work. -/
theorem prEvent_plainForgeryGame_le_of_quantumStronglyUnforgeableRpm {P : Params}
    {shape : BoundShape} (h : QuantumStronglyUnforgeableRpm P shape) :
    letI := P
    ∀ queries : ℕ,
      ∀ adversary : PublicKey →
        OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature))
          (Message × Signature),
      (∀ pk, QueryCostAtMost (adversary pk) adversaryPermutationCost queries) →
      (∀ pk, QueryCostAtMost (adversary pk) signingRequestCost signatureLimit) →
        Pr{let b ← runWithRandomPermutation (plainForgeryGame Rpm.rpmScheme adversary)}[b = true] ≤
          ENNReal.ofReal (qrpmBound shape (max queries (workRoot shape.W_min))
            (max queries (workRoot shape.W_min))) := by
  intro queries adversary hq hs
  rw [Transfer.plainForgeryGame_eq_withWin Rpm.rpmScheme signatureLimit adversary hs]
  have hround := SufCma.prEvent_forgeryGame_le_of_quantumStronglyUnforgeable _ _ adversary
    (SufCma.Parallel.QuantumStronglyUnforgeable.sequential _ _
      ((quantumStronglyUnforgeableRpm_iff P shape).mp h))
    (fun pk ↦ (hq pk).mono (le_max_left queries (workRoot shape.W_min))) hs
  rwa [qrpmBudgetBound, ite_eq_left (le_mul_effectiveDepth_max shape.W_min queries queries)]
    at hround

/-- **The classical adversaries are covered, in the statement's counted game**: under
`QuantumStronglyUnforgeableRpm P shape`, every classical adversary of the statement's game
(`Model.forgeryGame`, which counts the work of a run by kind) whose own calls of `π` and `π⁻¹`
are at most `q` (the counting mode `{direct}`) and whose signing requests are at most
`signatureLimit`, each with probability one, forges with probability at most
`qrpmBound shape q' q'` at `q' = max q (workRoot W_min)`. The verification's calls are not charged, as in the quantum statement;
the adversary cut to `q` calls and `signatureLimit` requests wins as often, and has the bounds on
every path. -/
theorem advantage_le_of_quantumStronglyUnforgeableRpm {P : Params} {shape : BoundShape}
    (h : QuantumStronglyUnforgeableRpm P shape) :
    letI := P
    ∀ q : ℕ,
      ∀ adversary : PublicKey →
        OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature))
          (Message × Signature),
      WithinSigningLimit Rpm.rpmScheme signatureLimit adversary →
      HasQueryBound Rpm.rpmScheme {.direct} adversary q →
        advantage Rpm.rpmScheme adversary ≤ ENNReal.ofReal (qrpmBound shape
          (max q (workRoot shape.W_min)) (max q (workRoot shape.W_min))) := by
  intro q adversary hN hq
  have hN' := (OracleComp.prEvent_eq_one_iff _ _).mp hN
  have hq' := (OracleComp.prEvent_eq_one_iff _ _).mp hq
  have hsum : ∀ r : Bool × QueryCounts,
      ∑ kind ∈ ({.direct} : Finset QueryKind), r.2 kind = r.2 .direct := fun r ↦
    Finset.sum_singleton _ _
  have hadv : advantage Rpm.rpmScheme adversary =
      Pr{let r ← runWithRandomPermutation (forgeryGame Rpm.rpmScheme adversary)}[
        r.1 = true ∧ r.2 .direct ≤ q ∧ r.2 .sign ≤ signatureLimit] :=
    prEvent_congr_of_support _ _ _ fun r hr ↦
      ⟨fun hw ↦ ⟨hw, hsum r ▸ hq' r hr, hN' r hr⟩, And.left⟩
  rw [hadv]
  calc _ ≤ Pr{let b ← runWithRandomPermutation (plainForgeryGame Rpm.rpmScheme fun pk ↦
          Transfer.truncate (adversary pk) q signatureLimit)}[b = true] :=
        prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦
          Transfer.prEvent_countedGame_le_truncate Rpm.rpmScheme σ adversary q signatureLimit
    _ ≤ _ :=
        prEvent_plainForgeryGame_le_of_quantumStronglyUnforgeableRpm h q _
          (fun _ ↦ Transfer.truncate_permutationCost _ _ _)
          (fun _ ↦ Transfer.truncate_signingCost _ _ _)

end leanSphincs.Quantum

end
