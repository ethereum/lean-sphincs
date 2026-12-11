module

public import Quantum.CoinValues

@[expose] public section

/-!
# The honest queries at two seeds

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, towards the head cells): the honest calls at
two seeds make the same queries up to the seed they carry. Every SHAKE256 call of the honest
calls is a seed derivation, whose input ends in the seed; a Keccak-256 call never carries the
seed. Stripping the seed from every query (`unseedDomain`, the implementation `unseedImpl` and
the computation `unseedRun`) gives, for every honest computation, the same program at any two
seeds (`unseedRun_honestCallsOf_seed`, by the route of `Quantum/SignerSeed.lean`), and the
queries of the unseeded computation are the unseeded queries of the original
(`queries_unseedRun`). Under the ideal answers, which answer a derivation alike at any seed
(`coinHashes_keygenHashInput_seed`), the honest query lists at two seeds are therefore equal
once unseeded (`map_unseedDomain_queries_honestCallsOf`), and so are the honest pools
(`honestPool_coinSeeded_seed`) and the honest SHAKE256 calls with their values
(`honestShakes_coinSeeded_seed`).

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)
open leanSphincs.Concrete (sequenceFin)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## Stripping the seeds of the queries -/

/-- A query with its seed stripped: a SHAKE256 input loses its last 32 bytes, a Keccak-256 input
is untouched. -/
def unseedDomain : SchemeHashSpec.Domain → SchemeHashSpec.Domain
  | .inl input => .inl input
  | .inr (input, read) => .inr (unseed input, read)

theorem keccakInputOf_unseedDomain (t : SchemeHashSpec.Domain) :
    keccakInputOf (unseedDomain t) = keccakInputOf t := by
  rcases t with input | ⟨input, read⟩ <;> rfl

/-- The implementation that strips the seed of every query and asks it. -/
def unseedImpl : QueryImpl SchemeHashSpec (OracleComp SchemeHashSpec)
  | .inl input => liftM (SchemeHashSpec.query (.inl input))
  | .inr (input, read) => liftM (SchemeHashSpec.query (.inr (unseed input, read)))

/-- **A computation with the seeds of its queries stripped.** -/
def unseedRun {α : Type} (x : OracleComp SchemeHashSpec α) : OracleComp SchemeHashSpec α :=
  simulateQ unseedImpl x

theorem unseedRun_pure {α : Type} (value : α) :
    unseedRun (pure value : OracleComp SchemeHashSpec α) = pure value :=
  simulateQ_pure _ _

theorem unseedRun_bind {α β : Type} (x : OracleComp SchemeHashSpec α)
    (continuation : α → OracleComp SchemeHashSpec β) :
    unseedRun (x >>= continuation) = unseedRun x >>= fun a ↦ unseedRun (continuation a) :=
  simulateQ_bind _ _ _

theorem unseedRun_map {α β : Type} (f : α → β) (x : OracleComp SchemeHashSpec α) :
    unseedRun (f <$> x) = f <$> unseedRun x := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, unseedRun_bind]
  rfl

theorem unseedRun_ite {α : Type} (condition : Prop) [Decidable condition]
    (x x' : OracleComp SchemeHashSpec α) :
    unseedRun (if condition then x else x') =
      if condition then unseedRun x else unseedRun x' := by
  split_ifs <;> rfl

theorem unseedRun_dite {α : Type} (condition : Prop) [Decidable condition]
    (x : condition → OracleComp SchemeHashSpec α) (x' : ¬ condition → OracleComp SchemeHashSpec α) :
    unseedRun (if h : condition then x h else x' h) =
      if h : condition then unseedRun (x h) else unseedRun (x' h) := by
  split_ifs <;> rfl

theorem unseedRun_sequenceFin {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp SchemeHashSpec α),
      unseedRun (sequenceFin computation) = sequenceFin fun i ↦ unseedRun (computation i)
  | 0, _ => unseedRun_pure _
  | n + 1, computation => by
    simp only [sequenceFin, unseedRun_bind, unseedRun_pure,
      unseedRun_sequenceFin fun index : Fin n ↦ computation index.succ]

/-- A derivation unseeded asks the derivation's input without its seed. -/
theorem unseedRun_deriveSecrets (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    unseedRun (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) =
      liftM (SchemeHashSpec.query (.inr (unseed (keygenHashInput parameter domain seed), read))) :=
  rfl

/-- **A derivation unseeded is the same at any seed.** -/
theorem unseedRun_deriveSecrets_seed (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed seed' : MasterSeed) :
    unseedRun (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) =
      unseedRun (deriveSecrets read parameter domain seed') := by
  rw [unseedRun_deriveSecrets, unseedRun_deriveSecrets, unseed_keygenHashInput,
    unseed_keygenHashInput]

/-- The key derivation unseeded is the same at any seed. -/
theorem unseedRun_deriveKeys_seed (seed seed' : MasterSeed) :
    unseedRun (deriveKeys seed : OracleComp SchemeHashSpec ShakeOutput) =
      unseedRun (deriveKeys seed') :=
  unseedRun_deriveSecrets_seed .keys keyTag .keys seed seed'

/-! ## The honest computations unseeded are the same at any seed -/

section seeds

variable (parameter : PublicParameter) (seed seed' : MasterSeed)

theorem unseedRun_otsSecrets_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    unseedRun (Seeded.otsSecrets parameter lay tree leaf seed) =
      unseedRun (Seeded.otsSecrets parameter lay tree leaf seed') := by
  simp only [Seeded.otsSecrets, unseedRun_bind, unseedRun_deriveSecrets_seed _ _ _ seed seed']

theorem unseedRun_oneTimePublicKey_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    unseedRun (Seeded.oneTimePublicKey parameter lay tree leaf seed) =
      unseedRun (Seeded.oneTimePublicKey parameter lay tree leaf seed') := by
  simp only [Seeded.oneTimePublicKey, unseedRun_bind,
    unseedRun_otsSecrets_seed parameter seed seed']

theorem unseedRun_otsSignFrom_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) : ∀ attempts counter : ℕ,
      unseedRun (Seeded.otsSignFrom parameter lay tree leaf seed message attempts counter) =
        unseedRun (Seeded.otsSignFrom parameter lay tree leaf seed' message attempts counter)
  | 0, _ => rfl
  | attempts + 1, counter => by
    simp only [Seeded.otsSignFrom, unseedRun_bind]
    congr 1
    funext encoding
    cases encoding with
    | none => exact unseedRun_otsSignFrom_seed lay tree leaf message attempts (counter + 1)
    | some encoding =>
      simp only [unseedRun_bind, unseedRun_otsSecrets_seed parameter seed seed']

theorem unseedRun_otsSign_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) :
    unseedRun (Seeded.otsSign parameter lay tree leaf seed message) =
      unseedRun (Seeded.otsSign parameter lay tree leaf seed' message) :=
  unseedRun_otsSignFrom_seed parameter seed seed' lay tree leaf message encodingAttemptLimit 0

theorem unseedRun_treeNode_seed (lay : Layer) (tree : TreeIndex) : ∀ level nodeIdx : ℕ,
    unseedRun (Seeded.treeNode parameter lay tree seed level nodeIdx) =
      unseedRun (Seeded.treeNode parameter lay tree seed' level nodeIdx)
  | 0, nodeIdx => by
    simp only [Seeded.treeNode, unseedRun_bind,
      unseedRun_oneTimePublicKey_seed parameter seed seed']
  | level + 1, nodeIdx => by
    simp only [Seeded.treeNode, unseedRun_bind, unseedRun_treeNode_seed lay tree level]

theorem unseedRun_treeNodes_seed (lay : Layer) (tree : TreeIndex) : ∀ level nodeIdx : ℕ,
    unseedRun (Seeded.treeNodes parameter lay tree seed level nodeIdx) =
      unseedRun (Seeded.treeNodes parameter lay tree seed' level nodeIdx)
  | 0, nodeIdx => by
    simp only [Seeded.treeNodes, unseedRun_bind,
      unseedRun_oneTimePublicKey_seed parameter seed seed']
  | level + 1, nodeIdx => by
    simp only [Seeded.treeNodes, unseedRun_bind, unseedRun_treeNodes_seed lay tree level]

theorem unseedRun_surrogates_seed (lay : Layer) :
    unseedRun (Seeded.surrogates parameter seed lay) =
      unseedRun (Seeded.surrogates parameter seed' lay) := by
  unfold Seeded.surrogates
  split_ifs
  · simp only [unseedRun_bind, unseedRun_deriveSecrets_seed _ _ _ seed seed']
  · rfl

theorem unseedRun_treeRoot_seed (lay : Layer) (tree : TreeIndex) :
    unseedRun (Seeded.treeRoot parameter lay tree seed) =
      unseedRun (Seeded.treeRoot parameter lay tree seed') := by
  simp only [Seeded.treeRoot, unseedRun_bind, unseedRun_surrogates_seed parameter seed seed',
    unseedRun_treeNode_seed parameter seed seed']

theorem unseedRun_treePath_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    unseedRun (Seeded.treePath parameter lay tree seed leaf) =
      unseedRun (Seeded.treePath parameter lay tree seed' leaf) := by
  simp only [Seeded.treePath, unseedRun_bind, unseedRun_surrogates_seed parameter seed seed',
    unseedRun_sequenceFin, unseedRun_ite, unseedRun_treeNode_seed parameter seed seed']

theorem unseedRun_forsSecrets_seed (index : Index) (κ : FTree) :
    unseedRun (Seeded.forsSecrets parameter index κ seed) =
      unseedRun (Seeded.forsSecrets parameter index κ seed') := by
  simp only [Seeded.forsSecrets, unseedRun_bind, unseedRun_deriveSecrets_seed _ _ _ seed seed']

theorem unseedRun_forsRoot_seed (index : Index) (κ : FTree) :
    unseedRun (Seeded.forsRoot parameter index κ seed) =
      unseedRun (Seeded.forsRoot parameter index κ seed') := by
  simp only [Seeded.forsRoot, unseedRun_bind, unseedRun_forsSecrets_seed parameter seed seed']

theorem unseedRun_forsKey_seed (index : Index) :
    unseedRun (Seeded.forsKey parameter index seed) =
      unseedRun (Seeded.forsKey parameter index seed') := by
  simp only [Seeded.forsKey, unseedRun_bind, unseedRun_sequenceFin,
    unseedRun_forsRoot_seed parameter seed seed']

theorem unseedRun_keyMessage_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    unseedRun (Seeded.keyMessage parameter seed lay tree leaf) =
      unseedRun (Seeded.keyMessage parameter seed' lay tree leaf) := by
  unfold Seeded.keyMessage
  split_ifs
  · simp only [unseedRun_bind, unseedRun_treeRoot_seed parameter seed seed']
  · simp only [unseedRun_bind, unseedRun_forsKey_seed parameter seed seed']

variable (root : Digest) (prf : HashOutput) (kept : ℕ → ℕ → Digest) (surrogates : ℕ → Digest)

theorem unseedRun_layerPath_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    unseedRun (Seeded.layerPath ⟨seed, parameter, root, prf, kept, surrogates⟩ lay tree leaf) =
      unseedRun (Seeded.layerPath ⟨seed', parameter, root, prf, kept, surrogates⟩ lay tree
        leaf) := by
  unfold Seeded.layerPath
  split_ifs
  · rfl
  · exact unseedRun_treePath_seed parameter seed seed' lay tree leaf

theorem unseedRun_layerMessage_seed (index : Index) (lay : Layer) :
    unseedRun (Seeded.layerMessage ⟨seed, parameter, root, prf, kept, surrogates⟩ index lay) =
      unseedRun (Seeded.layerMessage ⟨seed', parameter, root, prf, kept, surrogates⟩ index lay) :=
  unseedRun_keyMessage_seed parameter seed seed' lay _ _

theorem unseedRun_signLayer_seed (index : Index) (lay : Layer) :
    unseedRun (Seeded.signLayer ⟨seed, parameter, root, prf, kept, surrogates⟩ index lay) =
      unseedRun (Seeded.signLayer ⟨seed', parameter, root, prf, kept, surrogates⟩ index lay) := by
  simp only [Seeded.signLayer, unseedRun_bind,
    unseedRun_layerMessage_seed parameter seed seed' root prf kept surrogates]
  congr 1
  funext message
  simp only [unseedRun_otsSign_seed parameter seed seed']
  congr 1
  funext opened
  cases opened with
  | none => rfl
  | some opened =>
    obtain ⟨counter, values⟩ := opened
    simp only [unseedRun_bind,
      unseedRun_layerPath_seed parameter seed seed' root prf kept surrogates]

theorem unseedRun_indexCalls_seed (index : Index) :
    unseedRun (indexCalls ⟨seed, parameter, root, prf, kept, surrogates⟩ index) =
      unseedRun (indexCalls ⟨seed', parameter, root, prf, kept, surrogates⟩ index) := by
  simp only [indexCalls, unseedRun_bind, unseedRun_sequenceFin, unseedRun_map,
    unseedRun_forsRoot_seed parameter seed seed',
    unseedRun_signLayer_seed parameter seed seed' root prf kept surrogates]

theorem unseedRun_signerCalls_seed :
    unseedRun (signerCalls ⟨seed, parameter, root, prf, kept, surrogates⟩) =
      unseedRun (signerCalls ⟨seed', parameter, root, prf, kept, surrogates⟩) := by
  simp only [signerCalls, unseedRun_bind, unseedRun_sequenceFin,
    unseedRun_indexCalls_seed parameter seed seed' root prf kept surrogates]

end seeds

/-- **The honest calls unseeded are the same at any seed.** -/
theorem unseedRun_honestCallsOf_seed (seed seed' : MasterSeed) :
    unseedRun (honestCallsOf seed) = unseedRun (honestCallsOf seed') := by
  simp only [honestCallsOf, Seeded.keygenFromSeed, bind_assoc, pure_bind, unseedRun_bind,
    unseedRun_deriveKeys_seed seed seed']
  congr 1
  funext keys
  simp only [unseedRun_surrogates_seed _ seed seed']
  congr 1
  funext sibling
  simp only [unseedRun_treeNodes_seed _ seed seed']
  congr 1
  funext nodes
  congr 1
  funext root
  exact unseedRun_signerCalls_seed _ seed seed' root _ _ _

/-! ## The queries of an unseeded computation -/

/-- An implementation answers the unseeded query as another answers the query. -/
def UnseedAgree (impl impl' : QueryImpl SchemeHashSpec Id) : SchemeHashSpec.Domain → Prop
  | .inl input => impl' (.inl input) = impl (.inl input)
  | .inr (input, read) => impl' (.inr (unseed input, read)) = impl (.inr (input, read))

/-- **The queries of an unseeded computation are the unseeded queries**, under an
implementation answering an unseeded query as the original answers the query. -/
theorem queries_unseedRun (impl impl' : QueryImpl SchemeHashSpec Id) {α : Type}
    (x : OracleComp SchemeHashSpec α) (h : ∀ t ∈ queries impl x, UnseedAgree impl impl' t) :
    queries impl' (unseedRun x) = (queries impl x).map unseedDomain := by
  induction x using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind t next ih =>
    rw [queries_query_bind] at h
    rw [unseedRun, simulateQ_bind, simulateQ_spec_query, queries_query_bind, List.map_cons]
    have ht := h t (List.mem_cons_self ..)
    rcases t with input | ⟨input, read⟩
    · change impl' (.inl input) = impl (.inl input) at ht
      change queries impl' (liftM (SchemeHashSpec.query (.inl input)) >>= _) = _
      rw [queries_query_bind]
      refine congrArg (List.cons _) ?_
      change queries impl' (unseedRun (next (impl' (.inl input)).run)) = _
      rw [show (impl' (.inl input)).run = (impl (.inl input)).run from congrArg Id.run ht]
      exact ih _ fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')
    · change impl' (.inr (unseed input, read)) = impl (.inr (input, read)) at ht
      change queries impl' (liftM (SchemeHashSpec.query (.inr (unseed input, read))) >>= _) = _
      rw [queries_query_bind]
      refine congrArg (List.cons _) ?_
      change queries impl' (unseedRun (next (impl' (.inr (unseed input, read))).run)) = _
      rw [show (impl' (.inr (unseed input, read))).run = (impl (.inr (input, read))).run from
        congrArg Id.run ht]
      exact ih _ fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')

/-! ## The ideal answers at two seeds -/

section coins

variable (coins : Coins)

/-- The ideal state of a round depends on the input through its address fields and occurrence
alone. -/
theorem idealState_congr {input input' : HashInput} (hfields : slotFields input = slotFields input')
    (hocc : occurrenceOf input = occurrenceOf input') (round : ℕ) :
    idealState coins input round = idealState coins input' round := by
  unfold idealState
  split_ifs with h
  · simp only [idealStateAfter, coinIndexOf]
    rw [hfields, hocc]
  · rfl

/-- **The ideal answers at two SHAKE256 inputs with the same fields, occurrence and length.** -/
theorem coinHashes_inr_congr {input input' : HashInput} (read : ShakeRead)
    (hfields : slotFields input = slotFields input')
    (hocc : occurrenceOf input = occurrenceOf input')
    (hlength : (blocks shakePadFirst input).length = (blocks shakePadFirst input').length) :
    coinHashes coins (.inr (input, read)) = coinHashes coins (.inr (input', read)) := by
  simp only [coinHashes, idealStates_eq_map, hlength]
  refine congrArg (fun states ↦ pure (squeezeStates states _ read.bytes))
    (List.map_congr_left fun round _ ↦ ?_)
  exact idealState_congr coins hfields hocc round

/-- **The ideal answers answer a derivation alike at any seed.** -/
theorem coinHashes_keygenHashInput_seed (parameter : PublicParameter) (domain : KeygenDomain)
    (seed seed' : MasterSeed) (read : ShakeRead) :
    coinHashes coins (.inr (keygenHashInput parameter domain seed, read)) =
      coinHashes coins (.inr (keygenHashInput parameter domain seed', read)) :=
  coinHashes_inr_congr coins read
    (by rw [slotFields_keygenHashInput, slotFields_keygenHashInput])
    (by rw [occurrenceOf_keygenHashInput, occurrenceOf_keygenHashInput])
    (by rw [length_blocks_keygenHashInput, length_blocks_keygenHashInput])

/-- Every SHAKE256 query of the honest calls under the ideal answers is a derivation at the
seed. -/
theorem exists_keygenHashInput_of_mem_queries (seed : MasterSeed) {input : HashInput}
    {read : ShakeRead}
    (h : (.inr (input, read) : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed)) :
    ∃ (parameter : PublicParameter) (domain : KeygenDomain),
      input = keygenHashInput parameter domain seed := by
  by_cases hkeys : (.inr (input, read) : SchemeHashSpec.Domain) =
      .inr (keygenHashInput keyTag .keys seed, .keys)
  · exact ⟨keyTag, .keys, (Prod.mk.inj (Sum.inr.inj hkeys)).1⟩
  · have hshape := (coinSeeded seed coins).shaped_honestCallsOf_of_ne (m := ∅) h hkeys
    cases hshape with
    | derivation read' domain _ _ => exact ⟨_, domain, rfl⟩

/-- **The ideal answers at an honest SHAKE256 input unseeded, with a seed appended**, are the
ideal answers at the input. -/
theorem coinHashes_appendSeed (seed₀ seed : MasterSeed) {input : HashInput} {read : ShakeRead}
    (ht : (.inr (input, read) : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed)) :
    coinHashes coins (.inr (unseed input ++ bytesLE 32 seed₀, read)) =
      coinHashes coins (.inr (input, read)) := by
  obtain ⟨parameter, domain, rfl⟩ := exists_keygenHashInput_of_mem_queries coins seed ht
  change coinHashes coins (.inr (reseed seed₀ (keygenHashInput parameter domain seed), read)) = _
  rw [reseed_keygenHashInput]
  exact coinHashes_keygenHashInput_seed coins parameter domain seed₀ seed read

/-- The ideal answers with the seed `seed₀` appended to every SHAKE256 input. -/
def appendSeedImpl (seed₀ : MasterSeed) : QueryImpl SchemeHashSpec Id
  | .inl input => coinHashes coins (.inl input)
  | .inr (input, read) => coinHashes coins (.inr (input ++ bytesLE 32 seed₀, read))

theorem unseedAgree_appendSeedImpl (seed₀ seed : MasterSeed) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) :
    UnseedAgree (coinHashes coins) (appendSeedImpl coins seed₀) t := by
  rcases t with input | ⟨input, read⟩
  · rfl
  · exact coinHashes_appendSeed coins seed₀ seed ht

/-- **The honest queries at two seeds are equal once unseeded.** -/
theorem map_unseedDomain_queries_honestCallsOf (seed seed' : MasterSeed) :
    (queries (coinHashes coins) (honestCallsOf seed)).map unseedDomain =
      (queries (coinHashes coins) (honestCallsOf seed')).map unseedDomain := by
  rw [← queries_unseedRun (coinHashes coins) (appendSeedImpl coins 0) (honestCallsOf seed)
      (fun t ht ↦ unseedAgree_appendSeedImpl coins 0 seed ht),
    ← queries_unseedRun (coinHashes coins) (appendSeedImpl coins 0) (honestCallsOf seed')
      (fun t ht ↦ unseedAgree_appendSeedImpl coins 0 seed' ht),
    unseedRun_honestCallsOf_seed seed seed']

/-- **The honest pools at two seeds are equal.** -/
theorem honestPool_coinSeeded_seed (seed seed' : MasterSeed) :
    honestPool (coinSeeded seed coins) = honestPool (coinSeeded seed' coins) := by
  have h : ∀ seed, honestPool (coinSeeded seed coins) =
      ((queries (coinHashes coins) (honestCallsOf seed)).map unseedDomain).filterMap
        keccakInputOf := fun seed ↦ by
    unfold honestPool
    rw [List.filterMap_map]
    exact List.filterMap_congr fun t _ ↦ (keccakInputOf_unseedDomain t).symm
  rw [h seed, h seed', map_unseedDomain_queries_honestCallsOf coins seed seed']

/-- A SHAKE256 call of the honest calls with its value, from the unseeded call. -/
theorem honestShakes_coinSeeded_eq (seed : MasterSeed) :
    honestShakes (coinSeeded seed coins) =
      (((queries (coinHashes coins) (honestCallsOf seed)).map unseedDomain).filterMap
        shakeCallOf).map fun call ↦
          (call, (coinHashes coins (.inr (call.1 ++ bytesLE 32 0, call.2))).run) := by
  unfold honestShakes
  rw [List.map_filterMap, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun t ht ↦ ?_
  rcases t with input | ⟨input, read⟩
  · rfl
  · show some ((unseed input, read), (coinSeeded seed coins).shakeValue input read) =
      some ((unseed input, read),
        (coinHashes coins (.inr (unseed input ++ bytesLE 32 0, read))).run)
    rw [coinHashes_appendSeed coins 0 seed ht]
    rfl

/-- **The honest SHAKE256 calls with their values at two seeds are equal.** -/
theorem honestShakes_coinSeeded_seed (seed seed' : MasterSeed) :
    honestShakes (coinSeeded seed coins) = honestShakes (coinSeeded seed' coins) := by
  rw [honestShakes_coinSeeded_eq, honestShakes_coinSeeded_eq,
    map_unseedDomain_queries_honestCallsOf coins seed seed']

end coins

end leanSphincs.Quantum
