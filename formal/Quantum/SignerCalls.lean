module

public import Quantum.KeygenRounds

@[expose] public section

/-!
# The signer's message-independent calls

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7.5), part 13. The signer's tweakable
hashes do not depend on the message: once the randomizer walk lands at an index of the kept
subtree, the signer opens the FORS trees of that index and signs, at every layer on its path,
what the layer's one-time key signs (the root of the tree below, the FORS key at the bottom), with
a counter search that is a function of the key and the index alone. So all the tweakable calls
that signing any message can make are the calls of one **message-independent computation**:
for every landed index, the roots of its FORS trees (which make every call an opening makes)
and the signatures of every layer on its path, each layer whether or not the layers above it
succeed, so that the computation covers every structural slot of the kept subtree and every
trial of every reachable key, whatever the counter searches return (`indexCalls`,
`signerCalls`; the signer itself stops at the first failing layer, whose calls are among these,
`mem_queries_indexCalls_of_layers`). Key generation
followed by it (`honestCallsOf`) is a family of computations over the seed in the sense of
`Quantum/ComputationFraction.lean`, so its bad tables are at most an `n'² / 2^511` fraction,
`n'` its rounds added to the chain steps (`fraction_badTable_honest`), and on every other
table every query of signing any message at the honest key is the message's randomizer call,
a digest call of the message, or good (`goodQuery_sign_of_not_badTable`). The digest calls are
counted against the seed in `Quantum/SeedFibers.lean`, the randomizer calls by the exchange of
`Quantum/RandomizerExchange.lean`.

The number of rounds `honestRounds` is the maximum over the tables; its bound in the parameters
is not written here.

**Status.** This file states no security bound: it names a computation and the queries of
signing among its queries. No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum

variable [Params]

/-! ## The queries of the sequenced computations -/

section queries

variable (impl : QueryImpl SchemeHashSpec Id)

/-- A query of a dependent sequence is a query of one of its computations. -/
theorem mem_queries_sequenceDep :
    ∀ {n : ℕ} {α : Fin n → Type}
      (computation : (i : Fin n) → OracleComp SchemeHashSpec (Option (α i)))
      {t : SchemeHashSpec.Domain}, t ∈ queries impl (Concrete.sequenceDep computation) →
        ∃ i, t ∈ queries impl (computation i)
  | 0, _, _, _, h => absurd h List.not_mem_nil
  | n + 1, α, computation, t, h => by
    simp only [Concrete.sequenceDep, queries_bind, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · rcases hhead : (simulateQ impl (computation 0)).run with _ | head
      · rw [hhead] at h
        simp only [queries_pure, List.not_mem_nil] at h
      · rw [hhead] at h
        simp only [queries_bind, List.mem_append] at h
        rcases h with h | h
        · obtain ⟨i, hi⟩ := mem_queries_sequenceDep (fun i ↦ computation i.succ) h
          exact ⟨i.succ, hi⟩
        · rcases htail : (simulateQ impl (Concrete.sequenceDep fun i ↦ computation i.succ)).run
            with _ | tail
          · rw [htail] at h
            simp only [queries_pure, List.not_mem_nil] at h
          · rw [htail] at h
            simp only [queries_pure, List.not_mem_nil] at h

/-- A query of a sequence of computations is a query of one of them, and conversely. -/
theorem mem_queries_sequenceFin_iff {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp SchemeHashSpec α) (t : SchemeHashSpec.Domain),
      t ∈ queries impl (Concrete.sequenceFin computation) ↔ ∃ i, t ∈ queries impl (computation i)
  | 0, _, t => by
    simp only [Concrete.sequenceFin, queries_pure, List.not_mem_nil, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0
  | n + 1, computation, t => by
    simp only [Concrete.sequenceFin, queries_bind, queries_pure, List.append_nil, List.mem_append,
      mem_queries_sequenceFin_iff]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, h⟩
    · rintro ⟨i, h⟩
      cases i using Fin.cases with
      | zero => exact Or.inl h
      | succ i => exact Or.inr ⟨i, h⟩

/-- A query of a FORS node is a query of the node above it. -/
theorem mem_queries_forsNode_succ (parameter : PublicParameter) (index : Index) (κ : FTree)
    (secrets : FLeaf → Digest) (level node : ℕ) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries impl (Seeded.forsNode parameter index κ secrets level node :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries impl (Seeded.forsNode parameter index κ secrets (level + 1) (node / 2) :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsNode, queries_bind, List.mem_append]
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' node
  · rw [show node / 2 = k by omega]
    subst hk
    exact Or.inl ht
  · rw [show node / 2 = k by omega]
    subst hk
    exact Or.inr (Or.inl ht)

/-- A query of a FORS node is a query of the node `k` levels above it. -/
theorem mem_queries_forsNode_add (parameter : PublicParameter) (index : Index) (κ : FTree)
    (secrets : FLeaf → Digest) (level node : ℕ) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries impl (Seeded.forsNode parameter index κ secrets level node :
      OracleComp SchemeHashSpec _)) :
    ∀ k : ℕ, t ∈ queries impl (Seeded.forsNode parameter index κ secrets (level + k)
      (node / 2 ^ k) : OracleComp SchemeHashSpec _)
  | 0 => by simpa using ht
  | k + 1 => by
    have h := mem_queries_forsNode_succ impl parameter index κ secrets (level + k) (node / 2 ^ k)
      (mem_queries_forsNode_add parameter index κ secrets level node ht k)
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h
    exact h

/-- **The queries of a FORS opening are queries of the tree's root**: its secrets, and the
siblings on the path, which the root computes. -/
theorem mem_queries_treeOpen (parameter : PublicParameter) (index : Index) (κ : FTree)
    (leaf : FLeaf) (seed : MasterSeed) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries impl (Seeded.treeOpen parameter index κ leaf seed :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries impl (Seeded.forsRoot parameter index κ seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treeOpen, Seeded.forsRoot, queries_bind, queries_pure, List.append_nil,
    List.mem_append] at ht ⊢
  rcases ht with ht | ht
  · exact Or.inl ht
  · right
    rw [mem_queries_sequenceFin_iff] at ht
    obtain ⟨level, ht⟩ := ht
    have hdiv : Nat.xor (leaf.val / 2 ^ level.val) 1 / 2 ^ (forsHeight - level.val) = 0 := by
      refine Completeness.xor_one_div _ _ (by omega) ?_
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' level.isLt.le]
      exact Nat.div_eq_of_lt leaf.isLt
    have h := mem_queries_forsNode_add impl parameter index κ _ level.val _ ht
      (forsHeight - level.val)
    rw [Nat.add_sub_cancel' level.isLt.le, hdiv] at h
    exact h

end queries

/-! ## The message-independent computation -/

/-- The landed indices, enumerated. -/
def landedIndex (j : Fin (2 ^ subtreeHeight)) : Index :=
  ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right two_pos subtreeHeight_le_total)⟩

theorem landed_landedIndex (j : Fin (2 ^ subtreeHeight)) : Landed (landedIndex j) :=
  (landed_iff _).2 j.isLt

theorem landedIndex_of_landed {index : Index} (hland : Landed index) :
    landedIndex ⟨index.val, (landed_iff index).1 hland⟩ = index :=
  Fin.ext rfl

/-- **The signer's calls at a landed index**, message-independent: the roots of the index's FORS
trees (making every call of an opening) and the signatures of every layer on its path, each with
its counter search and its path, every layer run whether or not the layers above it succeed
(the signer stops at the first failing layer, `Concrete.sequenceLayers`; its calls are among
these). -/
def indexCalls (secretKey : Seeded.SecretKey) (index : Index) : OracleComp SchemeHashSpec Unit := do
  let _ ← Concrete.sequenceFin fun κ : FTree ↦
    Seeded.forsRoot secretKey.parameter index κ secretKey.seed
  let _ ← Concrete.sequenceFin fun lay : Layer ↦
    (fun _ ↦ ()) <$> (Seeded.signLayer secretKey index lay : OracleComp SchemeHashSpec _)
  return ()

/-- **The signer's calls**: those at every landed index. -/
def signerCalls (secretKey : Seeded.SecretKey) : OracleComp SchemeHashSpec Unit := do
  let _ ← Concrete.sequenceFin fun j : Fin (2 ^ subtreeHeight) ↦
    indexCalls secretKey (landedIndex j)
  return ()

/-- **The honest calls from the seed**: key generation, then the signer's calls at its key. -/
def honestCallsOf (seed : MasterSeed) : OracleComp SchemeHashSpec Unit := do
  let keys ← Seeded.keygenFromSeed seed
  signerCalls keys.2

section membership

variable (impl : QueryImpl SchemeHashSpec Id)

theorem mem_queries_signerCalls_of_landed (secretKey : Seeded.SecretKey) {index : Index}
    (hland : Landed index) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries impl (indexCalls secretKey index)) :
    t ∈ queries impl (signerCalls secretKey) := by
  simp only [signerCalls, queries_bind, queries_pure, List.append_nil]
  rw [mem_queries_sequenceFin_iff]
  exact ⟨⟨index.val, (landed_iff index).1 hland⟩, by rwa [landedIndex_of_landed hland]⟩

theorem mem_queries_indexCalls_of_forsOpen (secretKey : Seeded.SecretKey) (index : Index)
    (leaves : FTree → FLeaf) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries impl (Seeded.forsOpen secretKey.parameter index leaves secretKey.seed :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries impl (indexCalls secretKey index) := by
  simp only [indexCalls, queries_bind, queries_pure, List.append_nil, List.mem_append]
  left
  rw [Seeded.forsOpen, mem_queries_sequenceFin_iff] at ht
  rw [mem_queries_sequenceFin_iff]
  obtain ⟨κ, ht⟩ := ht
  exact ⟨κ, mem_queries_treeOpen impl _ _ _ _ _ ht⟩

/-- A query of a layer's signature at an index is a query of the index's calls. -/
theorem mem_queries_indexCalls_of_signLayer (secretKey : Seeded.SecretKey) (index : Index)
    (lay : Layer) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries impl (Seeded.signLayer secretKey index lay : OracleComp SchemeHashSpec _)) :
    t ∈ queries impl (indexCalls secretKey index) := by
  simp only [indexCalls, queries_bind, queries_pure, List.append_nil, List.mem_append]
  right
  rw [mem_queries_sequenceFin_iff]
  exact ⟨lay, by rwa [queries_map]⟩

theorem mem_queries_indexCalls_of_layers (secretKey : Seeded.SecretKey) (index : Index)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries impl (Concrete.sequenceLayers fun lay ↦ Seeded.signLayer secretKey index lay :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries impl (indexCalls secretKey index) := by
  obtain ⟨lay, hlay⟩ := mem_queries_sequenceDep impl _ ht
  exact mem_queries_indexCalls_of_signLayer impl secretKey index lay hlay

end membership

namespace SeededHashes

variable (L : SeededHashes) (m : Finset Message)

/-- The queries of the digest loop are digest calls of the message. -/
theorem mem_queries_signDigestLoop (message : Message) :
    ∀ (attempts : ℕ) (randomness : Randomness) {t : SchemeHashSpec.Domain},
      t ∈ queries L.hashes (Seeded.signDigestLoop L.secretKey message attempts randomness :
        OracleComp SchemeHashSpec _) →
        ∃ randomness', t = .inl (messageDigestInput L.parameter L.root message randomness')
  | 0, _, _, h => absurd h List.not_mem_nil
  | attempts + 1, randomness, t, h => by
    simp only [Seeded.signDigestLoop, queries_bind, List.mem_append] at h
    rw [show (simulateQ L.hashes (Seeded.signAttempt L.secretKey message randomness :
      OracleComp SchemeHashSpec _)).run = L.attemptIndex message randomness from
      L.run_signAttempt message randomness] at h
    rcases h with h | h
    · simp only [Seeded.signAttempt, Concrete.messageDigestCall, queries_bind, queries_oracleHash,
        queries_ite, queries_pure, ite_self, List.append_nil, List.mem_singleton] at h
      exact ⟨randomness, h⟩
    · cases hattempt : L.attemptIndex message randomness with
      | none =>
        rw [hattempt] at h
        exact mem_queries_signDigestLoop message attempts (randomness + 1) h
      | some index =>
        rw [hattempt] at h
        exact absurd h List.not_mem_nil

/-- The queries of the digest are digest calls of the message. -/
theorem mem_queries_messageDigest (message : Message) (randomness : Randomness)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Concrete.messageDigest L.parameter L.root message randomness :
      OracleComp SchemeHashSpec _)) :
    t = .inl (messageDigestInput L.parameter L.root message randomness) := by
  simp only [Concrete.messageDigest, queries_bind, queries_pure, List.append_nil,
    mem_queries_sequenceFin_iff, Concrete.messageDigestCall, queries_oracleHash,
    List.mem_singleton] at ht
  obtain ⟨_, ht⟩ := ht
  exact ht

/-- **Every query of signing is the message's randomizer call, a digest call of the message, or a
query of the signer's message-independent calls.** -/
theorem mem_queries_sign (message : Message) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.sign L.secretKey message : OracleComp SchemeHashSpec _)) :
    t = .inl (randomizerHashInput L.prf L.parameter message) ∨
      (∃ randomness, t = .inl (messageDigestInput L.parameter L.root message randomness)) ∨
      t ∈ queries L.hashes (signerCalls L.secretKey) := by
  simp only [Seeded.sign, queries_bind, List.mem_append] at ht
  rcases ht with ht | ht
  · left
    simp only [deriveRandomizer, queries_bind, queries_oracleHash, queries_pure, List.append_nil,
      List.mem_singleton] at ht
    exact ht
  rw [show (simulateQ L.hashes (Seeded.signDigestLoop L.secretKey message digestAttemptLimit
    (simulateQ L.hashes (deriveRandomizer L.secretKey.prf L.secretKey.parameter message :
      OracleComp SchemeHashSpec _)).run : OracleComp SchemeHashSpec _)).run =
    L.walkSearch message digestAttemptLimit _ from L.run_signDigestLoop message _ _] at ht
  rcases ht with ht | ht
  · exact Or.inr (Or.inl (L.mem_queries_signDigestLoop message _ _ ht))
  cases hwalk : L.walkSearch message digestAttemptLimit
    (simulateQ L.hashes (deriveRandomizer L.secretKey.prf L.secretKey.parameter message :
      OracleComp SchemeHashSpec _)).run with
  | none =>
    rw [hwalk] at ht
    exact absurd ht List.not_mem_nil
  | some landed =>
    rw [hwalk] at ht
    obtain ⟨randomness, landedIndex⟩ := landed
    have hland : Landed (L.index message randomness) := L.landed_of_walkSearch' message _ _ hwalk
    simp only [queries_bind, List.mem_append] at ht
    rw [show (simulateQ L.hashes (Concrete.messageDigest L.secretKey.parameter L.secretKey.root
      message randomness : OracleComp SchemeHashSpec _)).run = L.messageDigest message randomness
      from L.run_messageDigest message randomness] at ht
    rcases ht with ht | ht | ht | ht
    · exact Or.inr (Or.inl ⟨randomness, L.mem_queries_messageDigest message randomness ht⟩)
    · exact Or.inr (Or.inr (mem_queries_signerCalls_of_landed _ _ hland
        (mem_queries_indexCalls_of_forsOpen _ _ _ _ ht)))
    · exact Or.inr (Or.inr (mem_queries_signerCalls_of_landed _ _ hland
        (mem_queries_indexCalls_of_layers _ _ _ ht)))
    · split at ht <;> exact absurd ht List.not_mem_nil

/-- The queries of the honest calls: key generation's, then the signer's at the honest key. -/
theorem queries_honestCallsOf :
    queries L.hashes (honestCallsOf L.seed) =
      queries L.hashes (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _) ++
        queries L.hashes (signerCalls L.secretKey) := by
  rw [honestCallsOf, queries_bind, show (simulateQ L.hashes (Seeded.keygenFromSeed L.seed :
    OracleComp SchemeHashSpec _)).run = (L.publicKey, L.secretKey) from L.run_keygenFromSeed]

theorem shaped_indexCalls (index : Index) (hland : Landed index) :
    L.ShapedQueries m (indexCalls L.secretKey index) :=
  shaped_bind (shaped_sequenceFin fun κ ↦ L.shaped_forsRoot m index hland κ) fun _ ↦
    shaped_bind (shaped_sequenceFin fun lay ↦ shaped_map _ (L.shaped_signLayer m index hland lay))
      fun _ ↦ shaped_pure _

theorem shaped_signerCalls : L.ShapedQueries m (signerCalls L.secretKey) :=
  shaped_bind (shaped_sequenceFin fun j ↦ L.shaped_indexCalls m _ (landed_landedIndex j))
    fun _ ↦ shaped_pure _

/-- **Every query of the honest calls but the key derivation is shaped.** -/
theorem shaped_honestCallsOf_of_ne {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (honestCallsOf L.seed))
    (hkeys : t ≠ .inr (keygenHashInput keyTag .keys L.seed, .keys)) :
    QueryShape L.parameter L.seed L.prf m t := by
  rw [queries_honestCallsOf, List.mem_append] at ht
  rcases ht with ht | ht
  · exact L.shaped_keygenFromSeed_of_ne m ht hkeys
  · exact L.shaped_signerCalls m t ht

end SeededHashes

/-! ## The bad tables of the honest calls -/

/-- **The honest calls' first blocks are no staged cells.** -/
theorem noStagedFirstBlockAt_honest (θ : SlottedTable) :
    NoStagedFirstBlockAt θ (honestCallsOf θ.1.2.2) := by
  intro input hquery domain
  rw [← hashes_decomposedTable] at hquery
  have hshape := SeededHashes.shaped_honestCallsOf_of_ne (decomposedTable θ.1).toSeededHashes
    ∅ hquery Sum.inl_ne_inr
  exact firstBlock_ne_stagedCell_of_queryShape hshape _ _ _

/-- **The number of rounds of the honest calls**: its maximum over the tables. -/
noncomputable def honestRounds : ℕ :=
  univ.sup fun θ : SlottedTable ↦
    (roundsList (spongePerm θ.1.1 θ.1.2.1) (honestCallsOf θ.1.2.2)).length

theorem boundedComputations_honest : BoundedComputations honestCallsOf honestRounds :=
  ⟨noStagedFirstBlockAt_honest, fun θ ↦ by
    rw [honestRounds]
    exact le_sup_univ (fun θ : SlottedTable ↦
      (roundsList (spongePerm θ.1.1 θ.1.2.1) (honestCallsOf θ.1.2.2)).length) θ⟩

/-- **The bad fraction of the honest calls at Keccak's sizes**: the tables outside the good set of
the seed stage or with a Keccak-256 round of the honest calls at a hidden position are at most an
`n'² / 2^511` fraction, `n' = chainSteps + honestRounds ≤ 2^1599`. -/
theorem fraction_badTable_honest (hn : chainSteps + honestRounds ≤ 2 ^ 1599) :
    (#(univ.filter (BadTable honestCallsOf)) : ℝ≥0∞) / Fintype.card SlottedTable ≤
      ((chainSteps + honestRounds) * (chainSteps + honestRounds) : ℕ) / 2 ^ 511 :=
  fraction_badTable_keccak honestCallsOf boundedComputations_honest hn

/-- **On a table that is not bad, every query of the honest calls is good.** -/
theorem goodQuery_honest (θ : SlottedTable) (hθ : ¬ BadTable honestCallsOf θ) :
    ∀ t ∈ queries (decomposedTable θ.1).hashes (honestCallsOf θ.1.2.2), GoodQuery θ t := by
  rw [BadTable, not_or, not_not] at hθ
  obtain ⟨-, hbad⟩ := hθ
  intro t ht
  by_cases hkeys : t = .inr (keygenHashInput keyTag .keys θ.1.2.2, .keys)
  · subst hkeys
    exact goodQuery_derivation θ .keys reachable_keys .keys fun _ ↦ rfl
  · have hshape := SeededHashes.shaped_honestCallsOf_of_ne (decomposedTable θ.1).toSeededHashes
      ∅ ht hkeys
    refine goodQuery_of_queryShape θ hshape fun input hinput capacity hcapacity ↦ ?_
    by_contra hhidden
    refine hbad ⟨input, ?_, capacity, hcapacity, hhidden⟩
    rw [← hashes_decomposedTable, ← hinput]
    exact ht

/-- **On a table that is not bad, every query of signing any message at the honest key is the
message's randomizer call, a digest call of the message, or good.** -/
theorem goodQuery_sign_of_not_badTable (θ : SlottedTable) (hθ : ¬ BadTable honestCallsOf θ)
    (message : Message) :
    ∀ t ∈ queries (decomposedTable θ.1).hashes
      (Seeded.sign (decomposedTable θ.1).secretKey message : OracleComp SchemeHashSpec _),
      t = .inl (randomizerHashInput (decomposedTable θ.1).prf (decomposedTable θ.1).parameter
        message) ∨
      (∃ randomness, t = .inl (messageDigestInput (decomposedTable θ.1).parameter
        (decomposedTable θ.1).root message randomness)) ∨
      GoodQuery θ t := by
  intro t ht
  rcases SeededHashes.mem_queries_sign (decomposedTable θ.1).toSeededHashes message ht
    with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (goodQuery_honest θ hθ t ?_))
    show t ∈ queries (decomposedTable θ.1).toSeededHashes.hashes
      (honestCallsOf (decomposedTable θ.1).toSeededHashes.seed)
    rw [SeededHashes.queries_honestCallsOf, List.mem_append]
    exact Or.inr h

end leanSphincs.Quantum
