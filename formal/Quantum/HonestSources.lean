module

public import Quantum.HonestLazy

@[expose] public section

/-!
# The sources of the honest payloads

Slice S6 of `quantum-security/qrpm-design.md` (§3.4, §7.5), part 7. The count of the digest
entries (`Quantum/DigestEntryCount.lean`) charges a digest-shaped first block of a long honest
Keccak-256 call to the rounds that produced its payload digests, and resolves a round shared by two
long calls through their inputs being equal. Both need to know where the payloads of the honest
calls come from, which the shapes of `Quantum/HonestQueries.lean` do not record. This file
records it, against any answering `L`.

* **The answers.** `L.answers computation`: the digests the Keccak-256 calls of a computation
  return (the first `n` bytes of each output), in order; `answers_bind`, `mem_answers_bind_left`,
  `mem_answers_bind_right`, `mem_answers_sequenceFin`, `exists_of_mem_answers`.
* **The long domains.** `LongDomain`: a WOTS+C public key (`leaf`) or the FORS roots hash
  (`forsRoots`), the only tweakable calls whose payloads can span more than one block;
  `L.longDigests domain`: the honest payload digests at a long domain, the chain ends of the
  one-time key or the roots of the FORS trees as the honest algorithms compute them;
  `L.longPayload domain`, their bytes. `LongDomain.eq_of_tweakBytes_eq`: the address of a long
  domain determines it; `long_eq_of_take_eq`: two long honest inputs sharing a block are equal.
* **The sourced computations.** `L.Sourced K computation`: every Keccak-256 query of the
  computation is a tweakable hash at a domain that is not long, with a payload of whole digests
  or a digest and a counter, shorter than a block; or is the honest input of a long domain whose
  payload digests are known (`K`) or answered by the computation. The closure lemmas `sourced_pure`,
  `sourced_bind_of_run` (the continuation at the value returned, knowing the answers so far),
  `sourced_bind`, `sourced_map`, `sourced_ite`, `sourced_dite`, `sourced_sequenceFin`,
  `sourced_sequenceDep`, `sourced_sequenceLayers`, and the primitives: the short calls,
  `sourced_leafHash` and `sourced_forsRootsHash` at their honest payloads.
* **The honest algorithms are sourced**, one lemma per seeded algorithm in the order of
  `Quantum/HonestQueries.lean`, the chain ends and the FORS roots being answers of the
  computations that make them (`mem_answers_oneTimePublicKey`, `mem_answers_forsRoot`):
  **`sourced_honestCallsOf`**, key generation followed by the signer's message-independent
  calls, with nothing known in advance.

**Status.** This file states no security bound; it is deterministic bookkeeping of the honest
party.
-/

open OracleComp OracleSpec
open leanSphincs.Concrete (leafPayload rootsPayload nodePayload)
open leanSphincs.Keccak (rate)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The long domains -/

/-- **A long domain**: a WOTS+C public key or the FORS roots hash, the tweakable calls whose
honest payloads hold at least six digests. -/
inductive LongDomain : HashDomain → Prop
  | leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : LongDomain (.leaf lay tree leaf)
  | forsRoots (index : Index) : LongDomain (.forsRoots index)

/-- **The address of a long domain determines it.** -/
theorem LongDomain.eq_of_tweakBytes_eq {domain domain' : HashDomain} (hdomain : LongDomain domain)
    (hdomain' : LongDomain domain') (h : tweakBytes domain = tweakBytes domain') :
    domain = domain' := by
  have hfields := fieldBytes_injective h
  cases hdomain with
  | leaf lay tree leaf =>
    cases hdomain' with
    | leaf lay' tree' leaf' =>
      simp only [hashDomainFields, treeFields, TweakFields.mk.injEq] at hfields
      obtain ⟨hlay, htree, -, hleaf, -, -⟩ := hfields
      rw [layerAddress_ofNat_injective hlay, tree_ofNat_injective htree,
        leaf_ofNat_injective hleaf]
    | forsRoots index =>
      simp only [hashDomainFields, treeFields, instanceFields, TweakFields.mk.injEq] at hfields
      exact absurd hfields.2.2.1 (by decide)
  | forsRoots index =>
    cases hdomain' with
    | leaf lay' tree' leaf' =>
      simp only [hashDomainFields, treeFields, instanceFields, TweakFields.mk.injEq] at hfields
      exact absurd hfields.2.2.1 (by decide)
    | forsRoots index' =>
      simp only [hashDomainFields, treeFields, instanceFields, TweakFields.mk.injEq] at hfields
      obtain ⟨-, htree, -, hleaf, -, -⟩ := hfields
      rw [instance_injective (tree_ofNat_injective htree) (leaf_ofNat_injective hleaf)]

theorem length_tweakBytes (domain : HashDomain) : (tweakBytes domain).length = 22 :=
  fieldBytes_length _

namespace SeededHashes

variable (L : SeededHashes)

/-! ## The answers -/

/-- The digest a query answers: the first `n` bytes of a Keccak-256 output. -/
def answerDigest : SchemeHashSpec.Domain → Option Digest
  | .inl input => some (truncateHash (L.keccakValue input))
  | .inr _ => none

/-- **The digests the Keccak-256 calls of a computation return**, in order. -/
def answers {α : Type} (computation : OracleComp SchemeHashSpec α) : List Digest :=
  (queries L.hashes computation).filterMap L.answerDigest

theorem answers_pure {α : Type} (value : α) :
    L.answers (pure value : OracleComp SchemeHashSpec α) = [] :=
  rfl

theorem answers_bind {α β : Type} (computation : OracleComp SchemeHashSpec α)
    (continuation : α → OracleComp SchemeHashSpec β) :
    L.answers (computation >>= continuation) =
      L.answers computation ++ L.answers (continuation (L.run computation)) := by
  rw [answers, queries_bind, List.filterMap_append]
  rfl

theorem answers_map {α β : Type} (function : α → β) (computation : OracleComp SchemeHashSpec α) :
    L.answers (function <$> computation) = L.answers computation := by
  rw [answers, queries_map]
  rfl

theorem mem_answers_of_mem_queries {α : Type} {computation : OracleComp SchemeHashSpec α}
    {input : HashInput} (h : .inl input ∈ queries L.hashes computation) :
    truncateHash (L.keccakValue input) ∈ L.answers computation :=
  List.mem_filterMap.2 ⟨.inl input, h, rfl⟩

/-- An answer is the truncated Keccak-256 output of a query of the computation. -/
theorem exists_of_mem_answers {α : Type} {computation : OracleComp SchemeHashSpec α}
    {digest : Digest} (h : digest ∈ L.answers computation) :
    ∃ input, .inl input ∈ queries L.hashes computation ∧
      digest = truncateHash (L.keccakValue input) := by
  obtain ⟨t, ht, hdigest⟩ := List.mem_filterMap.1 h
  cases t with
  | inl input =>
    rw [answerDigest, Option.some_inj] at hdigest
    exact ⟨input, ht, hdigest.symm⟩
  | inr pair => exact absurd hdigest (Option.some_ne_none _).symm

theorem mem_answers_bind_left {α β : Type} {computation : OracleComp SchemeHashSpec α}
    {continuation : α → OracleComp SchemeHashSpec β} {digest : Digest}
    (h : digest ∈ L.answers computation) :
    digest ∈ L.answers (computation >>= continuation) := by
  rw [answers_bind]
  exact List.mem_append_left _ h

theorem mem_answers_bind_right {α β : Type} {computation : OracleComp SchemeHashSpec α}
    {continuation : α → OracleComp SchemeHashSpec β} {digest : Digest}
    (h : digest ∈ L.answers (continuation (L.run computation))) :
    digest ∈ L.answers (computation >>= continuation) := by
  rw [answers_bind]
  exact List.mem_append_right _ h

/-- The value of a bind is an answer of the bind when the continuation's value is one of its
answers. -/
theorem mem_answers_bind_of_run {α : Type} {computation : OracleComp SchemeHashSpec α}
    {continuation : α → OracleComp SchemeHashSpec Digest}
    (h : L.run (continuation (L.run computation)) ∈
      L.answers (continuation (L.run computation))) :
    L.run (computation >>= continuation) ∈ L.answers (computation >>= continuation) := by
  rw [run_bind]
  exact L.mem_answers_bind_right h

theorem mem_answers_sequenceFin {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp SchemeHashSpec α) (i : Fin n) {digest : Digest},
      digest ∈ L.answers (computation i) → digest ∈ L.answers (Concrete.sequenceFin computation)
  | 0, _, i, _, _ => i.elim0
  | n + 1, computation, i, digest, h => by
    simp only [Concrete.sequenceFin]
    refine Fin.cases ?_ (fun j ↦ ?_) i h
    · intro h
      exact L.mem_answers_bind_left h
    · intro h
      exact L.mem_answers_bind_right (L.mem_answers_bind_left
        (mem_answers_sequenceFin (fun index : Fin n ↦ computation index.succ) j h))

/-- A tweakable hash answers its value. -/
theorem mem_answers_tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    L.run (Concrete.tweakableHash parameter domain payload : OracleComp SchemeHashSpec Digest) ∈
      L.answers (Concrete.tweakableHash parameter domain payload :
        OracleComp SchemeHashSpec Digest) := by
  rw [run_tweakableHash]
  refine L.mem_answers_of_mem_queries ?_
  simp only [Concrete.tweakableHash, queries_bind, queries_oracleHash, queries_pure,
    List.append_nil, List.mem_singleton]

/-! ## The honest payloads of the long domains -/

/-- **The honest payload digests at a long domain**: the chain ends of the one-time key, the
roots of the FORS trees; none elsewhere. -/
def longDigests : HashDomain → List Digest
  | .leaf lay tree leaf =>
    List.ofFn (L.run (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
      OracleComp SchemeHashSpec _))
  | .forsRoots index =>
    List.ofFn fun κ ↦
      L.run (Seeded.forsRoot L.parameter index κ L.seed : OracleComp SchemeHashSpec _)
  | _ => []

/-- The bytes of the honest payload at a long domain. -/
def longPayload (domain : HashDomain) : HashInput :=
  (L.longDigests domain).flatMap (bytesLE hashBytes)

theorem length_flatMap_bytesLE :
    ∀ digests : List (BitVec (8 * hashBytes)),
      (digests.flatMap (bytesLE hashBytes)).length = digests.length * hashBytes
  | [] => by simp
  | digest :: digests => by
    rw [List.flatMap_cons, List.length_append, bytesLE_length, length_flatMap_bytesLE digests,
      List.length_cons]
    ring

theorem length_longPayload (domain : HashDomain) :
    (L.longPayload domain).length = (L.longDigests domain).length * hashBytes :=
  length_flatMap_bytesLE _

/-- **Two long honest inputs sharing their first block are equal.** -/
theorem long_eq_of_take_eq {parameter parameter' : PublicParameter} {domain domain' : HashDomain}
    (hdomain : LongDomain domain) (hdomain' : LongDomain domain')
    (h : (tweakableHashInput parameter domain (L.longPayload domain)).take rate =
      (tweakableHashInput parameter' domain' (L.longPayload domain')).take rate) :
    parameter = parameter' ∧ domain = domain' := by
  have hprefix : ∀ (parameter : PublicParameter) (domain : HashDomain),
      ((tweakableHashInput parameter domain (L.longPayload domain)).take rate).take
        (hashBytes + 22) = bytesLE hashBytes parameter ++ tweakBytes domain := by
    intro parameter domain
    rw [List.take_take, tweakableHashInput, List.take_left' (by
      rw [List.length_append, length_bytesLE_parameter, length_tweakBytes]
      rw [hashBytes_eq]
      rfl)]
  have h' := congrArg (List.take (hashBytes + 22)) h
  rw [hprefix, hprefix] at h'
  obtain ⟨hparameter, htweak⟩ := List.append_inj h' (by
    rw [length_bytesLE_parameter, length_bytesLE_parameter])
  exact ⟨bytesLE_injective hparameter, hdomain.eq_of_tweakBytes_eq hdomain' htweak⟩

/-! ## The sourced computations -/

/-- **A short honest input**: a tweakable hash at the parameter and a domain that is not long,
with a payload of whole digests or a digest and a counter, shorter than a block. -/
def ShortInput (parameter : PublicParameter) (input : HashInput) : Prop :=
  ∃ domain payload, ¬ LongDomain domain ∧
    (payload.length % hashBytes = 0 ∨ payload.length = hashBytes + 4) ∧
    input.length < rate ∧ input = tweakableHashInput parameter domain payload

/-- **A sourced computation** with the known digests `K`: every Keccak-256 query it makes is a
short honest input, or is the honest input of a long domain whose payload digests are known or
answered by the computation. -/
def Sourced (K : Digest → Prop) {α : Type} (computation : OracleComp SchemeHashSpec α) : Prop :=
  ∀ input, .inl input ∈ queries L.hashes computation →
    ShortInput L.parameter input ∨ ∃ domain, LongDomain domain ∧
      input = tweakableHashInput L.parameter domain (L.longPayload domain) ∧
      ∀ digest ∈ L.longDigests domain, K digest ∨ digest ∈ L.answers computation

variable {L}
variable {K : Digest → Prop}

theorem sourced_pure {α : Type} (value : α) :
    L.Sourced K (pure value : OracleComp SchemeHashSpec α) :=
  fun _ h ↦ absurd h List.not_mem_nil

theorem Sourced.mono {K' : Digest → Prop} (hK : ∀ digest, K digest → K' digest) {α : Type}
    {computation : OracleComp SchemeHashSpec α} (h : L.Sourced K computation) :
    L.Sourced K' computation := by
  intro input hinput
  rcases h input hinput with hshort | ⟨domain, hlong, rfl, hdigests⟩
  · exact Or.inl hshort
  · exact Or.inr ⟨domain, hlong, rfl, fun digest hdigest ↦
      (hdigests digest hdigest).imp_left (hK digest)⟩

/-- A computation whose Keccak-256 queries are all short honest inputs is sourced. -/
theorem sourced_of_short {α : Type} {computation : OracleComp SchemeHashSpec α}
    (h : ∀ input, .inl input ∈ queries L.hashes computation → ShortInput L.parameter input) :
    L.Sourced K computation :=
  fun input hinput ↦ Or.inl (h input hinput)

theorem sourced_bind_of_run {α β : Type} {computation : OracleComp SchemeHashSpec α}
    {continuation : α → OracleComp SchemeHashSpec β} (h : L.Sourced K computation)
    (h' : L.Sourced (fun digest ↦ K digest ∨ digest ∈ L.answers computation)
      (continuation (L.run computation))) :
    L.Sourced K (computation >>= continuation) := by
  intro input hinput
  rw [queries_bind, List.mem_append] at hinput
  rcases hinput with hinput | hinput
  · rcases h input hinput with hshort | ⟨domain, hlong, rfl, hdigests⟩
    · exact Or.inl hshort
    · exact Or.inr ⟨domain, hlong, rfl, fun digest hdigest ↦
        (hdigests digest hdigest).imp_right fun hmem ↦ L.mem_answers_bind_left hmem⟩
  · rcases h' input hinput with hshort | ⟨domain, hlong, rfl, hdigests⟩
    · exact Or.inl hshort
    · refine Or.inr ⟨domain, hlong, rfl, fun digest hdigest ↦ ?_⟩
      rcases hdigests digest hdigest with (hK | hmem) | hmem
      · exact Or.inl hK
      · exact Or.inr (L.mem_answers_bind_left hmem)
      · exact Or.inr (L.mem_answers_bind_right hmem)

theorem sourced_bind {α β : Type} {computation : OracleComp SchemeHashSpec α}
    {continuation : α → OracleComp SchemeHashSpec β} (h : L.Sourced K computation)
    (h' : ∀ value, L.Sourced K (continuation value)) :
    L.Sourced K (computation >>= continuation) :=
  sourced_bind_of_run h ((h' _).mono fun _ ↦ Or.inl)

theorem sourced_map {α β : Type} (function : α → β) {computation : OracleComp SchemeHashSpec α}
    (h : L.Sourced K computation) : L.Sourced K (function <$> computation) := by
  intro input hinput
  rw [queries_map] at hinput
  rw [answers_map]
  exact h input hinput

theorem sourced_ite {α : Type} (condition : Prop) [Decidable condition]
    {computation computation' : OracleComp SchemeHashSpec α}
    (h : condition → L.Sourced K computation) (h' : ¬ condition → L.Sourced K computation') :
    L.Sourced K (if condition then computation else computation') := by
  split_ifs with hcondition
  · exact h hcondition
  · exact h' hcondition

theorem sourced_dite {α : Type} (condition : Prop) [Decidable condition]
    {computation : condition → OracleComp SchemeHashSpec α}
    {computation' : ¬ condition → OracleComp SchemeHashSpec α}
    (h : ∀ hcondition, L.Sourced K (computation hcondition))
    (h' : ∀ hcondition, L.Sourced K (computation' hcondition)) :
    L.Sourced K (if hcondition : condition then computation hcondition
      else computation' hcondition) := by
  split_ifs with hcondition
  · exact h hcondition
  · exact h' hcondition

theorem sourced_sequenceFin {α : Type} :
    ∀ {n : ℕ} {computation : Fin n → OracleComp SchemeHashSpec α},
      (∀ i, L.Sourced K (computation i)) → L.Sourced K (Concrete.sequenceFin computation)
  | 0, _, _ => sourced_pure _
  | n + 1, computation, h => by
    simp only [Concrete.sequenceFin]
    exact sourced_bind (h 0) fun _ ↦
      sourced_bind (sourced_sequenceFin fun i : Fin n ↦ h i.succ) fun _ ↦ sourced_pure _

theorem sourced_sequenceDep :
    ∀ {n : ℕ} {α : Fin n → Type}
      {computation : (i : Fin n) → OracleComp SchemeHashSpec (Option (α i))},
      (∀ i, L.Sourced K (computation i)) → L.Sourced K (Concrete.sequenceDep computation)
  | 0, _, _, _ => sourced_pure _
  | n + 1, α, computation, h => by
    simp only [Concrete.sequenceDep]
    refine sourced_bind (h 0) fun head ↦ ?_
    cases head with
    | none => exact sourced_pure _
    | some head =>
      refine sourced_bind (sourced_sequenceDep fun i ↦ h i.succ) fun tail ↦ ?_
      cases tail <;> exact sourced_pure _

theorem sourced_sequenceLayers {α : Layer → Type}
    {computation : (lay : Layer) → OracleComp SchemeHashSpec (Option (α lay))}
    (h : ∀ lay, L.Sourced K (computation lay)) :
    L.Sourced K (Concrete.sequenceLayers computation) :=
  sourced_sequenceDep h

/-! ### The primitives -/

/-- A Keccak-256 call of a short honest input is sourced. -/
theorem sourced_oracleHash {domain : HashDomain} {payload : HashInput}
    (hdomain : ¬ LongDomain domain)
    (hpayload : payload.length % hashBytes = 0 ∨ payload.length = hashBytes + 4)
    (hlength : hashBytes + 22 + payload.length < rate) :
    L.Sourced K (Concrete.oracleHash (tweakableHashInput L.parameter domain payload) :
      OracleComp SchemeHashSpec HashOutput) :=
  sourced_of_short fun input' hinput ↦ by
    rw [queries_oracleHash, List.mem_singleton, Sum.inl.injEq] at hinput
    exact ⟨domain, payload, hdomain, hpayload,
      by rw [hinput, length_tweakableHashInput]; exact hlength, hinput⟩

theorem sourced_deriveSecrets {read : ShakeRead} {parameter : PublicParameter}
    {domain : KeygenDomain} {seed : MasterSeed} :
    L.Sourced K
      (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) :=
  sourced_of_short fun _ hinput ↦ by
    rw [queries_deriveSecrets, List.mem_singleton] at hinput
    exact absurd hinput (by simp)

/-- A tweakable hash at a domain that is not long, with a shaped payload shorter than
`rate - n - 22` bytes, is sourced. -/
theorem sourced_tweakableHash {domain : HashDomain} {payload : HashInput}
    (hdomain : ¬ LongDomain domain)
    (hpayload : payload.length % hashBytes = 0 ∨ payload.length = hashBytes + 4)
    (hlength : hashBytes + 22 + payload.length < rate) :
    L.Sourced K (Concrete.tweakableHash L.parameter domain payload :
      OracleComp SchemeHashSpec Digest) := by
  simp only [Concrete.tweakableHash]
  exact sourced_bind (sourced_oracleHash hdomain hpayload hlength) fun _ ↦ sourced_pure _

/-- A tweakable hash of one digest at a domain that is not long is sourced. -/
theorem sourced_tweakableHash_digest {domain : HashDomain} (hdomain : ¬ LongDomain domain)
    (digest : Digest) :
    L.Sourced K (Concrete.tweakableHash L.parameter domain (bytesLE hashBytes digest) :
      OracleComp SchemeHashSpec Digest) :=
  sourced_tweakableHash hdomain (length_mod_of_digest digest)
    (by rw [length_bytesLE_digest, hashBytes_eq]; decide)

/-- A tweakable hash of two digests at a domain that is not long is sourced. -/
theorem sourced_tweakableHash_node {domain : HashDomain} (hdomain : ¬ LongDomain domain)
    (left right : Digest) :
    L.Sourced K (Concrete.tweakableHash L.parameter domain (nodePayload left right) :
      OracleComp SchemeHashSpec Digest) :=
  sourced_tweakableHash hdomain (length_mod_nodePayload left right)
    (by rw [SeededHashes.length_nodePayload, hashBytes_eq]; decide)

/-- **The WOTS+C public key hash at the honest chain ends is sourced** when the chain ends are
known. -/
theorem sourced_leafHash (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hK : ∀ i, K (L.run (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
      OracleComp SchemeHashSpec _) i)) :
    L.Sourced K (Concrete.leafHash L.parameter lay tree leaf
      (L.run (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
        OracleComp SchemeHashSpec _)) : OracleComp SchemeHashSpec Digest) := by
  intro input hinput
  simp only [Concrete.leafHash, Concrete.tweakableHash, queries_bind, queries_oracleHash,
    queries_pure, List.append_nil, List.mem_singleton, Sum.inl.injEq] at hinput
  subst hinput
  refine Or.inr ⟨.leaf lay tree leaf, .leaf lay tree leaf, rfl, fun digest hdigest ↦ Or.inl ?_⟩
  rw [longDigests, List.mem_ofFn] at hdigest
  obtain ⟨i, rfl⟩ := hdigest
  exact hK i

/-- **The FORS roots hash at the honest roots is sourced** when the roots are known. -/
theorem sourced_forsRootsHash (index : Index)
    (hK : ∀ κ, K (L.run (Seeded.forsRoot L.parameter index κ L.seed :
      OracleComp SchemeHashSpec _))) :
    L.Sourced K (Concrete.forsRootsHash L.parameter index fun κ ↦
      L.run (Seeded.forsRoot L.parameter index κ L.seed : OracleComp SchemeHashSpec _) :
      OracleComp SchemeHashSpec ForsKey) := by
  intro input hinput
  simp only [Concrete.forsRootsHash, Concrete.tweakableHash, queries_bind, queries_oracleHash,
    queries_pure, List.append_nil, List.mem_singleton, Sum.inl.injEq] at hinput
  subst hinput
  refine Or.inr ⟨.forsRoots index, .forsRoots index, rfl, fun digest hdigest ↦ Or.inl ?_⟩
  rw [longDigests, List.mem_ofFn] at hdigest
  obtain ⟨κ, rfl⟩ := hdigest
  exact hK κ

/-! ## The honest algorithms are sourced -/

variable (L)

theorem sourced_otsSecrets (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.Sourced K
      (Seeded.otsSecrets L.parameter lay tree leaf L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.otsSecrets]
  exact sourced_bind sourced_deriveSecrets fun _ ↦ sourced_pure _

theorem sourced_chainWalk (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) :
    ∀ (start steps : ℕ) (value : Digest),
      L.Sourced K (Concrete.chainWalk L.parameter lay tree leaf chain start steps value :
        OracleComp SchemeHashSpec Digest)
  | _, 0, _ => sourced_pure _
  | start, steps + 1, value => by
    simp only [Concrete.chainWalk]
    refine sourced_bind (sourced_chainWalk lay tree leaf chain start steps value)
      fun previous ↦ ?_
    exact sourced_dite _ (fun _ ↦ sourced_tweakableHash_digest (by exact nofun) _)
      fun _ ↦ sourced_pure _

/-- A chain walk of at least one step within the chain answers its value. -/
theorem mem_answers_chainWalk (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (start : ℕ) :
    ∀ (steps : ℕ) (value : Digest), 0 < steps → start + (steps - 1) < chainLength - 1 →
      L.run (Concrete.chainWalk L.parameter lay tree leaf chain start steps value :
        OracleComp SchemeHashSpec Digest) ∈
      L.answers (Concrete.chainWalk L.parameter lay tree leaf chain start steps value :
        OracleComp SchemeHashSpec Digest)
  | 0, _, hsteps, _ => absurd hsteps (Nat.lt_irrefl 0)
  | steps + 1, value, _, hstep => by
    simp only [Concrete.chainWalk]
    refine L.mem_answers_bind_of_run ?_
    rw [dite_eq_left (by rw [Nat.add_sub_cancel] at hstep; exact hstep)]
    exact L.mem_answers_tweakableHash _ _ _

theorem sourced_oneTimePublicKey (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.Sourced K (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.oneTimePublicKey]
  exact sourced_bind (L.sourced_otsSecrets lay tree leaf) fun _ ↦
    sourced_sequenceFin fun _ ↦ L.sourced_chainWalk lay tree leaf _ _ _ _

/-- **The chain ends of a one-time key are answers of its computation.** -/
theorem mem_answers_oneTimePublicKey (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (i : ChainIndex) :
    L.run (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
      OracleComp SchemeHashSpec _) i ∈
      L.answers (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
        OracleComp SchemeHashSpec _) := by
  simp only [Seeded.oneTimePublicKey]
  rw [run_bind, run_sequenceFin]
  refine L.mem_answers_bind_right (L.mem_answers_sequenceFin _ i ?_)
  exact L.mem_answers_chainWalk lay tree leaf i 0 _ _ (by rw [chainLength_eq]; decide)
    (by rw [chainLength_eq]; decide)

theorem sourced_encode (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) {message : HashInput}
    (hmessage : message.length = hashBytes) (counter : Counter) :
    L.Sourced K (Concrete.encode L.parameter lay tree leaf message counter :
      OracleComp SchemeHashSpec _) := by
  simp only [Concrete.encode]
  refine sourced_bind
    (sourced_oracleHash (by exact nofun) (length_mod_encoding hmessage counter) ?_)
    fun _ ↦ sourced_pure _
  rw [List.length_append, hmessage, length_bytesBE_counter, hashBytes_eq]
  decide

theorem sourced_otsSignFrom (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    {message : HashInput} (hmessage : message.length = hashBytes) :
    ∀ attempts counter : ℕ,
      L.Sourced K (Seeded.otsSignFrom L.parameter lay tree leaf L.seed message attempts counter :
        OracleComp SchemeHashSpec _)
  | 0, _ => sourced_pure _
  | attempts + 1, counter => by
    simp only [Seeded.otsSignFrom]
    refine sourced_bind (L.sourced_encode lay tree leaf hmessage _) fun encoded ↦ ?_
    cases encoded with
    | none => exact sourced_otsSignFrom lay tree leaf hmessage attempts (counter + 1)
    | some encoding =>
      exact sourced_bind (L.sourced_otsSecrets lay tree leaf) fun _ ↦
        sourced_bind (sourced_sequenceFin fun _ ↦ L.sourced_chainWalk lay tree leaf _ _ _ _)
          fun _ ↦ sourced_pure _

theorem sourced_otsSign (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) {message : HashInput}
    (hmessage : message.length = hashBytes) :
    L.Sourced K (Seeded.otsSign L.parameter lay tree leaf L.seed message :
      OracleComp SchemeHashSpec _) :=
  L.sourced_otsSignFrom lay tree leaf hmessage _ _

theorem sourced_treeNode (lay : Layer) (tree : TreeIndex) :
    ∀ level nodeIdx : ℕ,
      L.Sourced K (Seeded.treeNode L.parameter lay tree L.seed level nodeIdx :
        OracleComp SchemeHashSpec _)
  | 0, nodeIdx => by
    simp only [Seeded.treeNode]
    exact sourced_bind_of_run (L.sourced_oneTimePublicKey lay tree _)
      (sourced_leafHash lay tree _ fun i ↦ Or.inr (L.mem_answers_oneTimePublicKey lay tree _ i))
  | level + 1, nodeIdx => by
    simp only [Seeded.treeNode]
    exact sourced_bind (sourced_treeNode lay tree level (2 * nodeIdx)) fun _ ↦
      sourced_bind (sourced_treeNode lay tree level (2 * nodeIdx + 1)) fun _ ↦
        sourced_tweakableHash_node (by exact nofun) _ _

theorem sourced_treeNodes (lay : Layer) (tree : TreeIndex) :
    ∀ level nodeIdx : ℕ,
      L.Sourced K (Seeded.treeNodes L.parameter lay tree L.seed level nodeIdx :
        OracleComp SchemeHashSpec _)
  | 0, nodeIdx => by
    simp only [Seeded.treeNodes]
    exact sourced_bind_of_run (L.sourced_oneTimePublicKey lay tree _)
      (sourced_bind (sourced_leafHash lay tree _ fun i ↦
        Or.inr (L.mem_answers_oneTimePublicKey lay tree _ i)) fun _ ↦ sourced_pure _)
  | level + 1, nodeIdx => by
    simp only [Seeded.treeNodes]
    exact sourced_bind (sourced_treeNodes lay tree level (2 * nodeIdx)) fun _ ↦
      sourced_bind (sourced_treeNodes lay tree level (2 * nodeIdx + 1)) fun _ ↦
        sourced_bind (sourced_tweakableHash_node (by exact nofun) _ _) fun _ ↦ sourced_pure _

theorem sourced_surrogates (lay : Layer) :
    L.Sourced K (Seeded.surrogates L.parameter L.seed lay : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.surrogates]
  exact sourced_ite _ (fun _ ↦ sourced_bind sourced_deriveSecrets fun _ ↦ sourced_pure _)
    fun _ ↦ sourced_pure _

theorem sourced_spineNode (lay : Layer) (tree : TreeIndex) (sibling : ℕ → Digest)
    (keptRoot : Digest) :
    ∀ steps : ℕ,
      L.Sourced K (Seeded.spineNode L.parameter lay tree sibling keptRoot steps :
        OracleComp SchemeHashSpec _)
  | 0 => sourced_pure _
  | steps + 1 => by
    simp only [Seeded.spineNode]
    exact sourced_bind (sourced_spineNode lay tree sibling keptRoot steps) fun _ ↦
      sourced_tweakableHash_node (by exact nofun) _ _

theorem sourced_treeRoot (lay : Layer) (tree : TreeIndex) :
    L.Sourced K (Seeded.treeRoot L.parameter lay tree L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treeRoot]
  exact sourced_bind (L.sourced_surrogates lay) fun _ ↦
    sourced_bind (L.sourced_treeNode lay tree _ 0) fun _ ↦ L.sourced_spineNode lay tree _ _ _

theorem sourced_treePath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.Sourced K
      (Seeded.treePath L.parameter lay tree L.seed leaf : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treePath]
  exact sourced_bind (L.sourced_surrogates lay) fun _ ↦
    sourced_sequenceFin fun level ↦
      sourced_ite _ (fun _ ↦ L.sourced_treeNode lay tree level.val _) fun _ ↦ sourced_pure _

theorem sourced_layerPath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.Sourced K (Seeded.layerPath L.secretKey lay tree leaf : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.layerPath]
  exact sourced_ite _ (fun _ ↦ sourced_pure _) fun _ ↦ L.sourced_treePath lay tree leaf

/-- **The rest of key generation is sourced**, at any `SK.prf` stored. -/
theorem sourced_keygenRest (prf : HashOutput) :
    L.Sourced K (keygenRest L.parameter L.seed prf) := by
  simp only [keygenRest]
  exact sourced_bind (L.sourced_surrogates topLayer) fun _ ↦
    sourced_bind (L.sourced_treeNodes topLayer Concrete.rootTree _ 0) fun _ ↦
      sourced_bind (L.sourced_spineNode topLayer Concrete.rootTree _ _ _) fun _ ↦ sourced_pure _

/-- **Key generation is sourced**: the key derivation answers no digest and the rest runs at the
parameter it derives. -/
theorem sourced_keygenFromSeed :
    L.Sourced K (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _) := by
  rw [keygenFromSeed_eq]
  refine sourced_bind_of_run sourced_deriveSecrets ?_
  exact (L.sourced_keygenRest (keyPrf (L.run (deriveKeys L.seed)))).mono fun _ ↦ Or.inl

theorem sourced_forsSecrets (index : Index) (κ : FTree) :
    L.Sourced K
      (Seeded.forsSecrets L.parameter index κ L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsSecrets]
  exact sourced_bind sourced_deriveSecrets fun _ ↦ sourced_pure _

theorem sourced_forsNode (index : Index) (κ : FTree) (secrets : FLeaf → Digest) :
    ∀ level node : ℕ,
      L.Sourced K (Seeded.forsNode L.parameter index κ secrets level node :
        OracleComp SchemeHashSpec _)
  | 0, node => by
    simp only [Seeded.forsNode, Concrete.forsLeafHash]
    exact sourced_tweakableHash_digest (by exact nofun) _
  | level + 1, node => by
    simp only [Seeded.forsNode]
    exact sourced_bind (sourced_forsNode index κ secrets level (2 * node)) fun _ ↦
      sourced_bind (sourced_forsNode index κ secrets level (2 * node + 1)) fun _ ↦
        sourced_dite _ (fun _ ↦ sourced_tweakableHash_node (by exact nofun) _ _)
          fun _ ↦ sourced_pure _

/-- A FORS node above the leaves answers its value. -/
theorem mem_answers_forsNode (index : Index) (κ : FTree) (secrets : FLeaf → Digest) :
    ∀ (level node : ℕ), 0 < level → level ≤ forsHeight →
      L.run (Seeded.forsNode L.parameter index κ secrets level node :
        OracleComp SchemeHashSpec _) ∈
      L.answers (Seeded.forsNode L.parameter index κ secrets level node :
        OracleComp SchemeHashSpec _)
  | 0, _, hlevel, _ => absurd hlevel (Nat.lt_irrefl 0)
  | level + 1, node, _, hlevel => by
    simp only [Seeded.forsNode]
    refine L.mem_answers_bind_of_run ?_
    refine L.mem_answers_bind_of_run ?_
    rw [dite_eq_left (Nat.lt_of_succ_le hlevel)]
    exact L.mem_answers_tweakableHash _ _ _

theorem sourced_forsRoot (index : Index) (κ : FTree) :
    L.Sourced K
      (Seeded.forsRoot L.parameter index κ L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsRoot]
  exact sourced_bind (L.sourced_forsSecrets index κ) fun _ ↦
    L.sourced_forsNode index κ _ _ _

/-- **The root of a FORS tree is an answer of its computation.** -/
theorem mem_answers_forsRoot (index : Index) (κ : FTree) :
    L.run (Seeded.forsRoot L.parameter index κ L.seed : OracleComp SchemeHashSpec _) ∈
      L.answers (Seeded.forsRoot L.parameter index κ L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsRoot]
  exact L.mem_answers_bind_of_run
    (L.mem_answers_forsNode index κ _ forsHeight 0 forsHeight_pos le_rfl)

theorem sourced_forsKey (index : Index) :
    L.Sourced K (Seeded.forsKey L.parameter index L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsKey]
  refine sourced_bind_of_run (sourced_sequenceFin fun κ ↦ L.sourced_forsRoot index κ) ?_
  rw [run_sequenceFin]
  exact sourced_forsRootsHash index fun κ ↦
    Or.inr (L.mem_answers_sequenceFin _ κ (L.mem_answers_forsRoot index κ))

theorem sourced_keyMessage (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.Sourced K
      (Seeded.keyMessage L.parameter L.seed lay tree leaf : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.keyMessage]
  refine sourced_dite _ (fun hbelow ↦ ?_) fun hbelow ↦ ?_
  · exact sourced_bind (L.sourced_treeRoot _ _) fun _ ↦ sourced_pure _
  · exact sourced_bind (L.sourced_forsKey _) fun _ ↦ sourced_pure _

theorem sourced_layerMessage (index : Index) (lay : Layer) :
    L.Sourced K
      (Seeded.layerMessage L.secretKey index lay : OracleComp SchemeHashSpec _) :=
  L.sourced_keyMessage lay _ _

theorem sourced_signLayer (index : Index) (lay : Layer) :
    L.Sourced K (Seeded.signLayer L.secretKey index lay : OracleComp SchemeHashSpec _) := by
  have hmessage :
      (L.run (Seeded.layerMessage L.secretKey index lay : OracleComp SchemeHashSpec _)).length =
        hashBytes := by
    rw [run_layerMessage]
    exact L.length_layerMessage index lay
  simp only [Seeded.signLayer]
  refine sourced_bind_of_run (L.sourced_layerMessage index lay) ?_
  refine sourced_bind ((L.sourced_otsSign lay _ _ hmessage).mono fun _ ↦ Or.inl)
    fun opened ↦ ?_
  cases opened with
  | none => exact sourced_pure _
  | some opened =>
    obtain ⟨counter, values⟩ := opened
    exact sourced_bind ((L.sourced_layerPath lay _ _).mono fun _ ↦ Or.inl) fun _ ↦
      sourced_pure _

theorem sourced_indexCalls (index : Index) : L.Sourced K (indexCalls L.secretKey index) :=
  sourced_bind (sourced_sequenceFin fun κ ↦ L.sourced_forsRoot index κ) fun _ ↦
    sourced_bind (sourced_sequenceFin fun lay ↦ sourced_map _ (L.sourced_signLayer index lay))
      fun _ ↦ sourced_pure _

theorem sourced_signerCalls : L.Sourced K (signerCalls L.secretKey) :=
  sourced_bind (sourced_sequenceFin fun j ↦ L.sourced_indexCalls (landedIndex j)) fun _ ↦
    sourced_pure _

/-- **The honest calls are sourced with nothing known in advance**: every long Keccak-256 call
of key generation and of the signer's message-independent calls is the honest input of a long
domain whose payload digests the honest calls answer. -/
theorem sourced_honestCallsOf : L.Sourced (fun _ ↦ False) (honestCallsOf L.seed) := by
  rw [honestCallsOf]
  refine sourced_bind_of_run L.sourced_keygenFromSeed ?_
  rw [run_keygenFromSeed]
  exact L.sourced_signerCalls.mono fun _ ↦ Or.inl

end SeededHashes

end leanSphincs.Quantum
