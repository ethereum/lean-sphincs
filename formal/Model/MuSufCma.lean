module

public import Model.SufCma

/-!
# Multi-user strong unforgeability (MU-SUF-CMA)

The multi-user SUF-CMA game of a signature scheme in the random permutation model, for `u` users
with static, independent keys and no corruption. Each of the `u` users generates a key pair from
an independent uniform seed. The adversary receives all `u` public keys, access to coins, `π` and
`π⁻¹` (charged as `direct`), and a signing oracle indexed by `(user : Fin u, message)` (each call
charged as `sign`, with the signer's permutation calls charged as `signer`). The adversary outputs
`(user, message, signature)` and wins if the signature verifies under `publicKeys user` and the
signing oracle never returned `some signature` for `(user, message)`.

## Equivalence at `u = 1` and concrete `leanSPHINCS` targets (issue #9)

`multiUserStronglyUnforgeable_one_iff` proves that `MultiUserStronglyUnforgeable` at
`maxUsers = 1` is equivalent to single-user `StronglyUnforgeable` (`Model/SufCma.lean`).

With per-user signing caps matching `Spec.Profile.limit` (`340_000` for `.standard` and
`32_610_000` for `.automated`) in counting mode `{.direct, .verifier}`, the concrete multi-user
targets beyond the union bound are:
- `MultiUserStronglyUnforgeable (Spec.scheme .standard) (2 ^ 20) 340_000 {.direct, .verifier} 132`;
- `MultiUserStronglyUnforgeable (Spec.scheme .automated) (2 ^ 20) 32_610_000 {.direct, .verifier} 132`;
- `MultiUserStronglyUnforgeable (Spec.scheme .standard) (2 ^ 30) 340_000 {.direct, .verifier} 128`;
- `MultiUserStronglyUnforgeable (Spec.scheme .automated) (2 ^ 30) 32_610_000 {.direct, .verifier} 128`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The adversary's oracles in the `u`-user game, with the signing transcript and counts as state.
A coin or a call of `π` or `π⁻¹` is passed on, a permutation call counted as `direct`. A signing
request `(user, message)` is counted as `sign` and answered by the signer for `secretKeys user`,
whose calls of `π` are counted as `signer`; the request and the answer are added to the
transcript. -/
noncomputable def multiUserCountedOracles {u : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (secretKeys : Fin u → SecretKey) :
    QueryImpl (RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature))
      (StateT (QueryLog ((Fin u × Message) →ₒ Option Signature) × QueryCounts)
        (OracleComp RandomPermutationOracles))
  -- a coin, or a call of `π` or `π⁻¹`
  | .inl t => do
      -- count the call as `direct` (a coin costs nothing)
      modify fun state ↦ (state.1, state.2 + QueryCounts.single .direct (permutationCallCost t))
      -- pass the query on
      liftM (RandomPermutationOracles.query t)
  -- a signing request `(user, message)`
  | .inr req => do
      -- sign the message under `secretKeys req.1`, counting the signer's calls of `π`
      let (answer, calls) ←
        liftM (withQueryCost permutationCallCost (scheme.sign (secretKeys req.1) req.2))
      -- add `(req, answer)` to the transcript; count one `sign` and the signer's calls
      modify fun state ↦ (state.1 ++ [⟨req, answer⟩],
        state.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer calls)
      -- answer the adversary
      return answer

/-- The `u`-user SUF-CMA game: independent key generation from uniform seeds for all `u` users, then
the adversary with `multiUserCountedOracles` returning `(user, message, signature)`, then
verification under `publicKeys user`. Returns whether the adversary wins (the verifier accepts and
the signing oracle never answered `(user, message)` with `some signature`), the per-user signing
request counts, and the total work counts of the run. -/
noncomputable def multiUserForgeryGame [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) (u : ℕ)
    (adversary : (Fin u → PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature))
        (Fin u × Message × Signature)) :
    OracleComp RandomPermutationOracles (Bool × (Fin u → ℕ) × QueryCounts) := do
  -- sample independent seeds and generate the `u` user key pairs, counting all keygen calls of `π`
  let keygenRes ← Vector.ofFnM fun (_ : Fin u) ↦ do
    let seed ← liftM scheme.sampleSeed
    withQueryCost permutationCallCost (scheme.generateKeys seed)
  let publicKeys : Fin u → PublicKey := fun i ↦ (keygenRes.get i).1.1
  let secretKeys : Fin u → SecretKey := fun i ↦ (keygenRes.get i).1.2
  let keygenCalls : ℕ := ∑ i : Fin u, (keygenRes.get i).2
  -- run the adversary on all `u` public keys
  let ((user, message, signature), log, counts) ←
    (simulateQ (multiUserCountedOracles scheme secretKeys) (adversary publicKeys)).run ([], 0)
  -- verify the forgery under the claimed user's public key
  let (verified, verifierCalls) ←
    withQueryCost permutationCallCost (scheme.verify (publicKeys user) message signature)
  -- the adversary wins if the forgery verifies and `(user, message)` was never answered with `signature`
  let wins : Bool :=
    verified && decide (¬∃ entry ∈ log, entry.1 = (user, message) ∧ entry.2 = some signature)
  let perUserSignings : Fin u → ℕ :=
    fun i ↦ log.countP fun entry ↦ decide (entry.1.1 = i)
  return (wins, perUserSignings,
    counts + QueryCounts.single .keygen keygenCalls + QueryCounts.single .verifier verifierCalls)

/-- The probability that the adversary wins the `u`-user game, over all `u` user seeds, the
adversary's coins, and the random permutation. -/
noncomputable def multiUserAdvantage [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) (u : ℕ)
    (adversary : (Fin u → PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature))
        (Fin u × Message × Signature)) : ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (multiUserForgeryGame scheme u adversary)}[
    result.1 = true]

/-- The total work of the `u`-user game with this adversary in counting mode `mode` is at most `q`,
with probability one. -/
def MultiUserHasQueryBound [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) (u : ℕ)
    (mode : Finset QueryKind)
    (adversary : (Fin u → PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature))
        (Fin u × Message × Signature))
    (q : ℕ) : Prop :=
  Pr{let result ← runWithRandomPermutation (multiUserForgeryGame scheme u adversary)}[
    (∑ kind ∈ mode, result.2.2 kind) ≤ q] = 1

/-- Every user `i : Fin u` is asked for at most `maxSignings` signatures, with probability one. -/
def MultiUserWithinSigningLimit [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) (u : ℕ)
    (maxSignings : ℕ)
    (adversary : (Fin u → PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature))
        (Fin u × Message × Signature)) : Prop :=
  Pr{let result ← runWithRandomPermutation (multiUserForgeryGame scheme u adversary)}[
    ∀ i : Fin u, result.2.1 i ≤ maxSignings] = 1

/-- `securityBits` bits of multi-user SUF-CMA security for up to `maxUsers` users, each making at
most `maxSignings` signatures, in counting mode `mode`: for every `1 ≤ u ≤ maxUsers` and every
adversary with work at most `q ≥ 1` in `mode`, the forging probability is at most
`q · 2^-securityBits`. -/
def MultiUserStronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxUsers maxSignings : ℕ) (mode : Finset QueryKind) (securityBits : ℕ) : Prop :=
  ∀ u : ℕ, 1 ≤ u → u ≤ maxUsers →
    ∀ q : ℕ, 1 ≤ q →
      ∀ adversary : (Fin u → PublicKey) →
        OracleComp (RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature))
          (Fin u × Message × Signature),
      MultiUserWithinSigningLimit scheme u maxSignings adversary →
      MultiUserHasQueryBound scheme u mode adversary q →
        multiUserAdvantage scheme u adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

/-! ## Monotonicity and equivalence with single-user SUF-CMA -/

/-- Security for at most `maxUsers` users implies security for any smaller user cap `maxUsers'`. -/
theorem MultiUserStronglyUnforgeable.mono_users [DecidableEq Message] [DecidableEq Signature]
    {scheme : SignatureScheme Seed PublicKey SecretKey Message Signature}
    {maxUsers maxUsers' maxSignings : ℕ} {mode : Finset QueryKind} {securityBits : ℕ}
    (h : MultiUserStronglyUnforgeable scheme maxUsers maxSignings mode securityBits)
    (hle : maxUsers' ≤ maxUsers) :
    MultiUserStronglyUnforgeable scheme maxUsers' maxSignings mode securityBits :=
  fun u hu1 huLe ↦ h u hu1 (huLe.trans hle)

/-- Security up to `maxSignings` per-user signatures implies security for any smaller limit
`maxSignings'`. -/
theorem MultiUserStronglyUnforgeable.mono_signings [DecidableEq Message] [DecidableEq Signature]
    {scheme : SignatureScheme Seed PublicKey SecretKey Message Signature}
    {maxUsers maxSignings maxSignings' : ℕ} {mode : Finset QueryKind} {securityBits : ℕ}
    (h : MultiUserStronglyUnforgeable scheme maxUsers maxSignings mode securityBits)
    (hle : maxSignings' ≤ maxSignings) :
    MultiUserStronglyUnforgeable scheme maxUsers maxSignings' mode securityBits := by
  intro u hu1 huLe q hq1 adv hsign hbound
  refine h u hu1 huLe q hq1 adv ?_ hbound
  have hsign' := (OracleComp.prEvent_eq_one_iff _ _).mp hsign
  exact (OracleComp.prEvent_eq_one_iff _ _).mpr fun r hr i ↦ (hsign' r hr i).trans hle

/-- Security in counting mode `mode` implies security in any larger mode `mode'`. -/
theorem MultiUserStronglyUnforgeable.mono_mode [DecidableEq Message] [DecidableEq Signature]
    {scheme : SignatureScheme Seed PublicKey SecretKey Message Signature}
    {maxUsers maxSignings : ℕ} {mode mode' : Finset QueryKind} {securityBits : ℕ}
    (h : MultiUserStronglyUnforgeable scheme maxUsers maxSignings mode securityBits)
    (hsub : mode ⊆ mode') :
    MultiUserStronglyUnforgeable scheme maxUsers maxSignings mode' securityBits := by
  intro u hu1 huLe q hq1 adv hsign hbound
  refine h u hu1 huLe q hq1 adv hsign ?_
  have hbound' := (OracleComp.prEvent_eq_one_iff _ _).mp hbound
  exact (OracleComp.prEvent_eq_one_iff _ _).mpr fun r hr ↦
    (Finset.sum_le_sum_of_subset hsub).trans (hbound' r hr)

/-- `securityBits` bits of multi-user security implies any smaller security level `securityBits'`. -/
theorem MultiUserStronglyUnforgeable.mono_bits [DecidableEq Message] [DecidableEq Signature]
    {scheme : SignatureScheme Seed PublicKey SecretKey Message Signature}
    {maxUsers maxSignings : ℕ} {mode : Finset QueryKind} {securityBits securityBits' : ℕ}
    (h : MultiUserStronglyUnforgeable scheme maxUsers maxSignings mode securityBits)
    (hle : securityBits' ≤ securityBits) :
    MultiUserStronglyUnforgeable scheme maxUsers maxSignings mode securityBits' := by
  intro u hu1 huLe q hq1 adv hsign hbound
  refine (h u hu1 huLe q hq1 adv hsign hbound).trans ?_
  have hp := pow_le_pow_of_le_one (a := (2 : ℝ≥0∞)⁻¹) (by positivity) (by norm_num) hle
  gcongr

section OneUser

private def toSingleUserOracles :
    QueryImpl (RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature))
      (OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)))
  | .inl t => liftM ((RandomPermutationOracles + (Message →ₒ Option Signature)).query (.inl t))
  | .inr req => liftM ((RandomPermutationOracles + (Message →ₒ Option Signature)).query (.inr req.2))

private def toSingleUserAdversary
    (adv1 : (Fin 1 → PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature))
        (Fin 1 × Message × Signature)) :
    PublicKey → OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature))
      (Message × Signature) := fun pk ↦ do
  let res ← simulateQ toSingleUserOracles (adv1 fun _ ↦ pk)
  return (res.2.1, res.2.2)

private def toOneUserOracles :
    QueryImpl (RandomPermutationOracles + (Message →ₒ Option Signature))
      (OracleComp (RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature)))
  | .inl t =>
      liftM ((RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature)).query (.inl t))
  | .inr msg =>
      liftM ((RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature)).query
        (.inr (0, msg)))

private def toOneUserAdversary
    (adv : PublicKey → OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature))
      (Message × Signature)) :
    (Fin 1 → PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature))
        (Fin 1 × Message × Signature) := fun pks ↦ do
  let res ← simulateQ toOneUserOracles (adv (pks 0))
  return (0, res.1, res.2)

private def mapLog1 (log₁ : QueryLog ((Fin 1 × Message) →ₒ Option Signature)) :
    QueryLog (Message →ₒ Option Signature) :=
  log₁.map fun entry ↦ ⟨entry.1.2, entry.2⟩

private theorem exists_mem_mapLog1_iff {log₁ : QueryLog ((Fin 1 × Message) →ₒ Option Signature)}
    {user : Fin 1} {msg : Message} {sig : Signature} :
    (∃ entry ∈ log₁, entry.1 = (user, msg) ∧ entry.2 = some sig) ↔
      ∃ entry ∈ mapLog1 log₁, entry.1 = msg ∧ entry.2 = some sig := by
  constructor
  · rintro ⟨⟨⟨u, m⟩, r⟩, hmem, h1, h2⟩
    exact ⟨⟨m, r⟩, List.mem_map.mpr ⟨⟨(u, m), r⟩, hmem, rfl⟩,
      congrArg Prod.snd h1, h2⟩
  · rintro ⟨⟨m, r⟩, hmem, h1, h2⟩
    rcases List.mem_map.mp hmem with ⟨⟨⟨u, m'⟩, r'⟩, hmem', heq⟩
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hu : u = user := Subsingleton.elim _ _
    subst hu
    exact ⟨⟨(u, m'), r'⟩, hmem', by simpa using h1, h2⟩

private theorem countP_fin1_eq_length (log₁ : QueryLog ((Fin 1 × Message) →ₒ Option Signature))
    (i : Fin 1) :
    (log₁.countP fun entry ↦ decide (entry.1.1 = i)) = log₁.length := by
  induction log₁ with
  | nil => rfl
  | cons hd tl ih =>
    have h : hd.1.1 = i := Subsingleton.elim _ _
    simp [h, ih]

private theorem multiUserCountedRun_pure {u : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (sks : Fin u → SecretKey) {α : Type} (a : α)
    (s : QueryLog ((Fin u × Message) →ₒ Option Signature) × QueryCounts) :
    (simulateQ (multiUserCountedOracles scheme sks) (pure a)).run s = pure (a, s) := by
  simp

private theorem multiUserCountedRun_query_bind_inl {u : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (sks : Fin u → SecretKey) {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t →
      OracleComp (RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature)) α)
    (L : QueryLog ((Fin u × Message) →ₒ Option Signature)) (C : QueryCounts) :
    (simulateQ (multiUserCountedOracles scheme sks)
      (liftM ((RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature)).query (.inl t)) >>= k)).run (L, C) =
      liftM (RandomPermutationOracles.query t) >>= fun a ↦
        (simulateQ (multiUserCountedOracles scheme sks) (k a)).run
          (L, C + QueryCounts.single .direct (permutationCallCost t)) := by
  simp [multiUserCountedOracles]

private theorem multiUserCountedRun_query_bind_inr {u : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (sks : Fin u → SecretKey) {α : Type} (req : Fin u × Message)
    (k : Option Signature →
      OracleComp (RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature)) α)
    (L : QueryLog ((Fin u × Message) →ₒ Option Signature)) (C : QueryCounts) :
    (simulateQ (multiUserCountedOracles scheme sks)
      (liftM ((RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature)).query (.inr req)) >>= k)).run (L, C) =
      withQueryCost permutationCallCost (scheme.sign (sks req.1) req.2) >>= fun r ↦
        (simulateQ (multiUserCountedOracles scheme sks) (k r.1)).run
          (L ++ [⟨req, r.1⟩], C + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2) := by
  simp [multiUserCountedOracles]

private theorem countedRun_query_bind_inl
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (sk : SecretKey) {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) α)
    (L : QueryLog (Message →ₒ Option Signature)) (C : QueryCounts) :
    (simulateQ (countedOracles scheme sk)
      (liftM ((RandomPermutationOracles + (Message →ₒ Option Signature)).query (.inl t)) >>= k)).run (L, C) =
      liftM (RandomPermutationOracles.query t) >>= fun a ↦
        (simulateQ (countedOracles scheme sk) (k a)).run
          (L, C + QueryCounts.single .direct (permutationCallCost t)) := by
  simp [countedOracles]

private theorem countedRun_query_bind_inr
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (sk : SecretKey) {α : Type} (m : Message)
    (k : Option Signature →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) α)
    (L : QueryLog (Message →ₒ Option Signature)) (C : QueryCounts) :
    (simulateQ (countedOracles scheme sk)
      (liftM ((RandomPermutationOracles + (Message →ₒ Option Signature)).query (.inr m)) >>= k)).run (L, C) =
      withQueryCost permutationCallCost (scheme.sign sk m) >>= fun r ↦
        (simulateQ (countedOracles scheme sk) (k r.1)).run
          (L ++ [⟨m, r.1⟩], C + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2) := by
  simp [countedOracles]

private theorem simulateQ_toSingleUserOracles
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (sk : SecretKey) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature)) α)
    (log₁ : QueryLog ((Fin 1 × Message) →ₒ Option Signature)) (counts : QueryCounts) :
    (fun r ↦ (r.1, mapLog1 r.2.1, r.2.2)) <$>
        (simulateQ (multiUserCountedOracles scheme (fun _ ↦ sk)) oa).run (log₁, counts) =
      (simulateQ (countedOracles scheme sk) (simulateQ toSingleUserOracles oa)).run
        (mapLog1 log₁, counts) := by
  induction oa using OracleComp.inductionOn generalizing log₁ counts with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | ⟨u, m⟩
    · rw [multiUserCountedRun_query_bind_inl, map_bind]
      have hsim : simulateQ toSingleUserOracles
          (liftM ((RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature)).query (.inl t)) >>= k) =
          liftM ((RandomPermutationOracles + (Message →ₒ Option Signature)).query (.inl t)) >>=
            fun r ↦ simulateQ toSingleUserOracles (k r) := by
        simp [toSingleUserOracles]
      rw [hsim, countedRun_query_bind_inl]
      exact bind_congr fun r ↦ ih r _ _
    · rw [multiUserCountedRun_query_bind_inr, map_bind]
      have hsim : simulateQ toSingleUserOracles
          (liftM ((RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature)).query (.inr (u, m))) >>= k) =
          liftM ((RandomPermutationOracles + (Message →ₒ Option Signature)).query (.inr m)) >>=
            fun r ↦ simulateQ toSingleUserOracles (k r) := by
        simp [toSingleUserOracles]
      rw [hsim, countedRun_query_bind_inr]
      refine bind_congr fun r ↦ ?_
      have h := ih r.1 (log₁ ++ [⟨(u, m), r.1⟩])
        (counts + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2)
      have hmap : mapLog1 (log₁ ++ [⟨(u, m), r.1⟩]) = mapLog1 log₁ ++ [⟨m, r.1⟩] := by
        simp [mapLog1]
      rw [hmap] at h
      exact h

private theorem simulateQ_toOneUserOracles
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (sk : SecretKey) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) α)
    (log₁ : QueryLog ((Fin 1 × Message) →ₒ Option Signature)) (counts : QueryCounts) :
    (fun r ↦ (r.1, mapLog1 r.2.1, r.2.2)) <$>
        (simulateQ (multiUserCountedOracles scheme (fun _ ↦ sk))
          (simulateQ toOneUserOracles oa)).run (log₁, counts) =
      (simulateQ (countedOracles scheme sk) oa).run (mapLog1 log₁, counts) := by
  induction oa using OracleComp.inductionOn generalizing log₁ counts with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | m
    · have hsim : simulateQ toOneUserOracles
          (liftM ((RandomPermutationOracles + (Message →ₒ Option Signature)).query (.inl t)) >>= k) =
          liftM ((RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature)).query (.inl t)) >>=
            fun r ↦ simulateQ toOneUserOracles (k r) := by
        simp [toOneUserOracles]
      rw [hsim, multiUserCountedRun_query_bind_inl, countedRun_query_bind_inl, map_bind]
      exact bind_congr fun r ↦ ih r _ _
    · have hsim : simulateQ toOneUserOracles
          (liftM ((RandomPermutationOracles + (Message →ₒ Option Signature)).query (.inr m)) >>= k) =
          liftM ((RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature)).query (.inr (0, m))) >>=
            fun r ↦ simulateQ toOneUserOracles (k r) := by
        simp [toOneUserOracles]
      rw [hsim, multiUserCountedRun_query_bind_inr, countedRun_query_bind_inr, map_bind]
      refine bind_congr fun r ↦ ?_
      have h := ih r.1 (log₁ ++ [⟨(0, m), r.1⟩])
        (counts + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2)
      have hmap : mapLog1 (log₁ ++ [⟨(0, m), r.1⟩]) = mapLog1 log₁ ++ [⟨m, r.1⟩] := by
        simp [mapLog1]
      rw [hmap] at h
      exact h

private theorem simulateQ_multiUserCountedOracles_len {u : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (sks : Fin u → SecretKey) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + ((Fin u × Message) →ₒ Option Signature)) α)
    (log : QueryLog ((Fin u × Message) →ₒ Option Signature)) (counts : QueryCounts)
    (hlen : log.length = counts .sign) :
    ∀ r ∈ support ((simulateQ (multiUserCountedOracles scheme sks) oa).run (log, counts)),
      r.2.1.length = r.2.2 .sign := by
  induction oa using OracleComp.inductionOn generalizing log counts with
  | pure a =>
    intro r hr
    rw [multiUserCountedRun_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact hlen
  | query_bind t k ih =>
    rcases t with t | req
    · intro r hr
      rw [multiUserCountedRun_query_bind_inl, mem_support_bind_iff] at hr
      rcases hr with ⟨a, _, ha⟩
      exact ih a _ _ (by simp [hlen, QueryCounts.single]) r ha
    · intro r hr
      rw [multiUserCountedRun_query_bind_inr, mem_support_bind_iff] at hr
      rcases hr with ⟨res, _, ha⟩
      exact ih res.1 _ _ (by simp [hlen, QueryCounts.single]) r ha

private theorem multiUserForgeryGame_one_eq_toSingleUser
    [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adv1 : (Fin 1 → PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature))
        (Fin 1 × Message × Signature)) :
    (fun r ↦ (r.1, r.2.2)) <$> multiUserForgeryGame scheme 1 adv1 =
      forgeryGame scheme (toSingleUserAdversary adv1) := by
  unfold multiUserForgeryGame forgeryGame toSingleUserAdversary
  simp only [Vector.ofFnM_succ, Vector.ofFnM_zero, pure_bind, bind_assoc, map_bind,
    Fin.sum_univ_one]
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  rcases keys with ⟨⟨pk, sk⟩, kcalls⟩
  have hget : ∀ i : Fin 1, (#v[].push ((pk, sk), kcalls)).get i = ((pk, sk), kcalls) := by
    intro i; have : i = 0 := Subsingleton.elim _ _; subst this; rfl
  simp only [hget, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    bind_assoc, pure_bind]
  have hsim := simulateQ_toSingleUserOracles scheme sk (adv1 fun _ ↦ pk) [] 0
  simp only [mapLog1, List.map_nil] at hsim
  rw [← hsim, bind_map_left]
  refine bind_congr fun res ↦ ?_
  rcases res with ⟨⟨user, msg, sig⟩, log₁, counts⟩
  simp only [map_pure]
  refine bind_congr fun ⟨verified, vcalls⟩ ↦ ?_
  have hu : user = 0 := Subsingleton.elim _ _
  subst hu
  congr 3
  exact decide_eq_decide.mpr (not_congr exists_mem_mapLog1_iff)

private theorem multiUserForgeryGame_toOneUser_eq
    [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adv : PublicKey → OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature))
      (Message × Signature)) :
    (fun r ↦ (r.1, r.2.2)) <$> multiUserForgeryGame scheme 1 (toOneUserAdversary adv) =
      forgeryGame scheme adv := by
  unfold multiUserForgeryGame forgeryGame toOneUserAdversary
  simp only [Vector.ofFnM_succ, Vector.ofFnM_zero, pure_bind, bind_assoc, map_bind,
    Fin.sum_univ_one]
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  rcases keys with ⟨⟨pk, sk⟩, kcalls⟩
  have hget : ∀ i : Fin 1, (#v[].push ((pk, sk), kcalls)).get i = ((pk, sk), kcalls) := by
    intro i; have : i = 0 := Subsingleton.elim _ _; subst this; rfl
  simp only [hget, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    bind_assoc, pure_bind]
  have hsim := simulateQ_toOneUserOracles scheme sk (adv pk) [] 0
  simp only [mapLog1, List.map_nil] at hsim
  rw [← hsim, bind_map_left]
  refine bind_congr fun res ↦ ?_
  rcases res with ⟨⟨msg, sig⟩, log₁, counts⟩
  simp only [map_pure]
  refine bind_congr fun ⟨verified, vcalls⟩ ↦ ?_
  congr 3
  exact decide_eq_decide.mpr (not_congr exists_mem_mapLog1_iff)

private theorem multiUserForgeryGame_one_signings_eq
    [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adv1 : (Fin 1 → PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin 1 × Message) →ₒ Option Signature))
        (Fin 1 × Message × Signature)) :
    ∀ r ∈ support (multiUserForgeryGame scheme 1 adv1), ∀ i : Fin 1, r.2.1 i = r.2.2 .sign := by
  intro r hr i
  unfold multiUserForgeryGame at hr
  simp only [Vector.ofFnM_succ, Vector.ofFnM_zero, pure_bind, bind_assoc, Fin.sum_univ_one] at hr
  rw [mem_support_bind_iff] at hr
  rcases hr with ⟨seed, _, hr⟩
  rw [mem_support_bind_iff] at hr
  rcases hr with ⟨keys, _, hr⟩
  rw [mem_support_bind_iff] at hr
  rcases hr with ⟨res, hres, hr⟩
  rw [mem_support_bind_iff] at hr
  rcases hr with ⟨ver, _, hr⟩
  rw [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  have hlen := simulateQ_multiUserCountedOracles_len scheme _ _ [] 0 rfl res hres
  simp [countP_fin1_eq_length, hlen, QueryCounts.single]

private theorem mem_support_simulateQ_lazyRandomPermutation {α : Type}
    (oa : OracleComp RandomPermutationOracles α) (E : PermutationEdges KeccakState) :
    ∀ z ∈ support ((simulateQ lazyRandomPermutationOracles oa).run E), z.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn generalizing E with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind t k ih =>
    intro z hz
    rcases t with n | q
    · simp only [simulateQ_bind, simulateQ_query, lazyRandomPermutationOracles,
        StateT.run_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨u, E'⟩, _, hz⟩
      rw [mem_support_bind_iff]
      exact ⟨u, by simp, ih u E' z hz⟩
    · simp only [simulateQ_bind, simulateQ_query, lazyRandomPermutationOracles,
        StateT.run_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨u, E'⟩, _, hz⟩
      rw [mem_support_bind_iff]
      exact ⟨u, by simp, ih u E' z hz⟩

/-- Every output in the support of `runWithRandomPermutation oa` lies in the support of `oa`. -/
theorem mem_support_runWithRandomPermutation {α : Type}
    (oa : OracleComp RandomPermutationOracles α) :
    ∀ a ∈ support (runWithRandomPermutation oa), a ∈ support oa := by
  intro a ha
  unfold runWithRandomPermutation StateT.run' at ha
  rw [support_map, Set.mem_image] at ha
  rcases ha with ⟨z, hz, rfl⟩
  exact mem_support_simulateQ_lazyRandomPermutation oa [] z hz

/-- Events that agree on `support oa` have the same probability under `runWithRandomPermutation`. -/
theorem prEvent_runWithRandomPermutation_support_congr {α : Type}
    (oa : OracleComp RandomPermutationOracles α) (p q : α → Prop)
    (hpq : ∀ a ∈ support oa, p a ↔ q a) :
    Pr{let a ← runWithRandomPermutation oa}[p a] =
      Pr{let a ← runWithRandomPermutation oa}[q a] :=
  prEvent_congr_of_support _ _ _ fun a ha ↦
    hpq a (mem_support_runWithRandomPermutation oa a ha)

private theorem runWithRandomPermutation_map {α β : Type} (f : α → β)
    (oa : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation (f <$> oa) = f <$> runWithRandomPermutation oa := by
  unfold runWithRandomPermutation
  rw [simulateQ_map]
  change (fun x : β × _ ↦ x.1) <$> (f <$> simulateQ lazyRandomPermutationOracles oa).run [] =
    f <$> ((fun x : α × _ ↦ x.1) <$> (simulateQ lazyRandomPermutationOracles oa).run [])
  rw [StateT.run_map, Functor.map_map, Functor.map_map]

/-- Single-user equivalence: `MultiUserStronglyUnforgeable` with `maxUsers := 1` holds if and
only if single-user `StronglyUnforgeable` holds (`Model/SufCma.lean`). -/
theorem multiUserStronglyUnforgeable_one_iff [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings : ℕ) (mode : Finset QueryKind) (securityBits : ℕ) :
    MultiUserStronglyUnforgeable scheme 1 maxSignings mode securityBits ↔
      StronglyUnforgeable scheme maxSignings mode securityBits := by
  constructor
  · intro hmu q hq1 adv hsign hbound
    have hadv : multiUserAdvantage scheme 1 (toOneUserAdversary adv) = advantage scheme adv := by
      unfold multiUserAdvantage advantage
      rw [← multiUserForgeryGame_toOneUser_eq scheme adv, runWithRandomPermutation_map, prEvent_map]
    rw [← hadv]
    refine hmu 1 le_rfl le_rfl q hq1 (toOneUserAdversary adv) ?_ ?_
    · unfold MultiUserWithinSigningLimit
      rw [prEvent_runWithRandomPermutation_support_congr _ _
        (fun r ↦ r.2.2 .sign ≤ maxSignings)
        (fun r hr ↦ ⟨fun h ↦ by simpa [multiUserForgeryGame_one_signings_eq scheme _ r hr 0] using h 0,
          fun h i ↦ by simpa [multiUserForgeryGame_one_signings_eq scheme _ r hr i] using h⟩)]
      have hsign' := hsign
      unfold WithinSigningLimit at hsign'
      rw [← multiUserForgeryGame_toOneUser_eq scheme adv, runWithRandomPermutation_map, prEvent_map] at hsign'
      exact hsign'
    · unfold MultiUserHasQueryBound
      have hbound' := hbound
      unfold HasQueryBound at hbound'
      rw [← multiUserForgeryGame_toOneUser_eq scheme adv, runWithRandomPermutation_map, prEvent_map] at hbound'
      exact hbound'
  · intro hsu u hu1 huLe q hq1 adv1 hsign hbound
    have hu : u = 1 := Nat.le_antisymm huLe hu1
    subst hu
    have hadv : multiUserAdvantage scheme 1 adv1 =
        advantage scheme (toSingleUserAdversary adv1) := by
      unfold multiUserAdvantage advantage
      rw [← multiUserForgeryGame_one_eq_toSingleUser scheme adv1, runWithRandomPermutation_map, prEvent_map]
    rw [hadv]
    refine hsu q hq1 (toSingleUserAdversary adv1) ?_ ?_
    · unfold WithinSigningLimit
      rw [← multiUserForgeryGame_one_eq_toSingleUser scheme adv1, runWithRandomPermutation_map, prEvent_map]
      change Pr{let r ← runWithRandomPermutation (multiUserForgeryGame scheme 1 adv1)}[
        r.2.2 .sign ≤ maxSignings] = 1
      rw [prEvent_runWithRandomPermutation_support_congr (multiUserForgeryGame scheme 1 adv1)
        (fun r ↦ r.2.2 .sign ≤ maxSignings)
        (fun r ↦ ∀ i : Fin 1, r.2.1 i ≤ maxSignings)
        (fun r hr ↦ ⟨fun h i ↦ by simpa [multiUserForgeryGame_one_signings_eq scheme _ r hr i] using h,
          fun h ↦ by simpa [multiUserForgeryGame_one_signings_eq scheme _ r hr 0] using h 0⟩)]
      exact hsign
    · unfold HasQueryBound
      rw [← multiUserForgeryGame_one_eq_toSingleUser scheme adv1, runWithRandomPermutation_map, prEvent_map]
      exact hbound

end OneUser

end leanSphincs.Model

end
