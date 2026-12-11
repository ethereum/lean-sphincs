module

public import Quantum.HardwiredGame

@[expose] public section

/-!
# The disclosure schedule at the honest answers alone

Slice S7 of `quantum-security/qrpm-design.md`. The hardwired data read the disclosure schedule
off `honestSeeded L`, the two hashes answering the honest queries as `L` and every other query
with zero (`Quantum/HardwiredGame.lean`). This file shows that the values the schedule uses are
`L`'s: the two hashes agree on the honest queries, every honest value is computed from honest
queries alone, and so the batches, the trial counts, the selections and the disclosed positions
of `honestSeeded L` are those of `L`.

* **The agreement on the honest queries.** `keccakValue_honestSeeded`, `shakeValue_honestSeeded`,
  `hash_honestSeeded`, `secrets_honestSeeded`: at an honest query the two hashes agree;
  `keysOutput_honestSeeded`, `parameter_honestSeeded`, `prf_honestSeeded`: the keys agree.
* **The derivations are honest queries.** `mem_queries_honestCallsOf_keys`,
  `mem_queries_honestCallsOf_otsSecrets` (a kept key of a reachable tree),
  `mem_queries_honestCallsOf_forsSecrets` (a landed index), and the surrogates through the top
  tree's root (`mem_queries_treeRoot_surrogates`).
* **The values agree.** `chainValue_honestSeeded`, `treeValue_honestSeeded` (the kept part),
  `spineValue_honestSeeded`, `treeRoot_honestSeeded`, `root_honestSeeded`,
  `publicKey_honestSeeded`, `forsValue_honestSeeded`, `forsKey_honestSeeded`,
  `keyMessage_honestSeeded`, `encoding_honestSeeded` (at a trial), `trialCount_honestSeeded`,
  `payloadIn_honestSeeded` and `slotInput_honestSeeded` (the values at the payload positions of
  a structural slot), `layerSelect_honestSeeded` (a landed index).
* **The schedule agrees.** `batchInputs_honestSeeded`, `disclosedAt_honestSeeded`,
  `disclosedOf_honestSeeded`, `disclosedLog_honestSeeded`, `batchPortsOf_honestSeeded`: the
  batches and the disclosed positions of `honestSeeded L` are those of `L`.

**Status.** Deterministic bookkeeping of the honest party; no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Concrete (leafPayload rootsPayload nodePayload treeIndexAt leafIndexAt childTree
  leafOfNat)

namespace leanSphincs.Quantum

variable [Params]

open SufCma

/-- Doubling a node index below `2 ^ (k - 1)` stays below `2 ^ k`. -/
theorem two_mul_add_one_lt_pow {n k : ℕ} (hk : 1 ≤ k) (h : n < 2 ^ (k - 1)) :
    2 * n + 1 < 2 ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel] at h
  rw [pow_succ]
  omega

namespace SeededHashes

variable (L : SeededHashes)

/-! ## The agreement on the honest queries -/

theorem keccakValue_honestSeeded {input : HashInput}
    (h : .inl input ∈ queries L.hashes (honestCallsOf L.seed)) :
    (honestSeeded L).keccakValue input = L.keccakValue input := by
  unfold keccakValue
  rw [honestSeeded_hashes_of_mem L h]

theorem shakeValue_honestSeeded {input : HashInput} {read : ShakeRead}
    (h : .inr (input, read) ∈ queries L.hashes (honestCallsOf L.seed)) :
    (honestSeeded L).shakeValue input read = L.shakeValue input read := by
  unfold shakeValue
  rw [honestSeeded_hashes_of_mem L h]

/-- The key derivation is the first honest call. -/
theorem mem_queries_honestCallsOf_keys :
    .inr (keygenHashInput keyTag .keys L.seed, .keys) ∈ queries L.hashes (honestCallsOf L.seed) :=
  L.mem_queries_honestCallsOf_of_keygenFromSeed
    (by rw [queries_keygenFromSeed]; exact List.mem_cons.2 (Or.inl rfl))

theorem keysOutput_honestSeeded : (honestSeeded L).keysOutput = L.keysOutput := by
  unfold keysOutput
  rw [honestSeeded_seed, shakeValue_honestSeeded L L.mem_queries_honestCallsOf_keys]

theorem parameter_honestSeeded : (honestSeeded L).parameter = L.parameter := by
  unfold parameter
  rw [keysOutput_honestSeeded]

theorem prf_honestSeeded : (honestSeeded L).prf = L.prf := by
  unfold prf
  rw [keysOutput_honestSeeded]

theorem hash_honestSeeded {domain : HashDomain} {payload : HashInput}
    (h : .inl (tweakableHashInput L.parameter domain payload) ∈
      queries L.hashes (honestCallsOf L.seed)) :
    (honestSeeded L).hash domain payload = L.hash domain payload := by
  unfold hash
  rw [parameter_honestSeeded, keccakValue_honestSeeded L h]

theorem secrets_honestSeeded {read : ShakeRead} {domain : KeygenDomain}
    (h : .inr (keygenHashInput L.parameter domain L.seed, read) ∈
      queries L.hashes (honestCallsOf L.seed)) :
    (honestSeeded L).secrets read domain = L.secrets read domain := by
  unfold secrets
  rw [parameter_honestSeeded, honestSeeded_seed, shakeValue_honestSeeded L h]

/-! ## The derivations are honest queries -/

/-- A one-time key's derivation is a query of its public key. -/
theorem mem_queries_oneTimePublicKey_secrets (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    .inr (keygenHashInput L.parameter (.ots lay tree leaf) L.seed, .chains) ∈
      queries L.hashes (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
        OracleComp SchemeHashSpec _) := by
  simp only [Seeded.oneTimePublicKey, Seeded.otsSecrets, queries_bind, queries_deriveSecrets,
    queries_pure, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, true_or]

/-- A tree node queries the derivation of every key below it. -/
theorem mem_queries_treeNode_secrets (lay : Layer) (tree : TreeIndex) :
    ∀ (level nodeIdx j : ℕ), j < 2 ^ level →
      .inr (keygenHashInput L.parameter (.ots lay tree (leafOfNat (nodeIdx * 2 ^ level + j)))
        L.seed, .chains) ∈
        queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level nodeIdx :
          OracleComp SchemeHashSpec _)
  | 0, nodeIdx, j, hj => by
    obtain rfl : j = 0 := by simpa using hj
    simp only [Seeded.treeNode, queries_bind, List.mem_append, pow_zero, Nat.mul_one,
      Nat.add_zero]
    exact Or.inl (L.mem_queries_oneTimePublicKey_secrets lay tree _)
  | level + 1, nodeIdx, j, hj => by
    simp only [Seeded.treeNode, queries_bind, List.mem_append]
    rcases Nat.lt_or_ge j (2 ^ level) with hlt | hge
    · left
      have h := mem_queries_treeNode_secrets lay tree level (2 * nodeIdx) j hlt
      rwa [show 2 * nodeIdx * 2 ^ level + j = nodeIdx * 2 ^ (level + 1) + j by ring] at h
    · right; left
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      have h := mem_queries_treeNode_secrets lay tree level (2 * nodeIdx + 1) k
        (by rw [pow_succ] at hj; omega)
      rwa [show (2 * nodeIdx + 1) * 2 ^ level + k = nodeIdx * 2 ^ (level + 1) + (2 ^ level + k)
        by ring] at h

/-- The honest calls derive every kept key of every reachable tree. -/
theorem mem_queries_honestCallsOf_otsSecrets (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf) :
    .inr (keygenHashInput L.parameter (.ots lay tree leaf) L.seed, .chains) ∈
      queries L.hashes (honestCallsOf L.seed) := by
  refine L.mem_queries_honestCallsOf_of_treeRoot lay htree
    (L.mem_queries_treeRoot_of_treeNode lay tree ?_)
  have h := L.mem_queries_treeNode_secrets lay tree (keptHeight lay) 0 leaf.val
    (lt_of_kept lay hkept)
  rwa [leafOfNat_kept] at h

/-- The root of a pruned tree queries the surrogates. -/
theorem mem_queries_treeRoot_surrogates (lay : Layer) (tree : TreeIndex)
    (h : keptHeight lay < layerHeight lay) :
    .inr (keygenHashInput L.parameter .surrogates L.seed, .surrogates) ∈
      queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
        OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treeRoot, Seeded.surrogates, h, ite_true, queries_bind, queries_deriveSecrets,
    queries_pure, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, true_or]

/-- A FORS root queries the derivation of its tree's secrets. -/
theorem mem_queries_forsRoot_secrets (index : Index) (κ : FTree) :
    .inr (keygenHashInput L.parameter (.fors index κ) L.seed, .leaves) ∈
      queries L.hashes (Seeded.forsRoot L.parameter index κ L.seed :
        OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsRoot, Seeded.forsSecrets, queries_bind, queries_deriveSecrets,
    queries_pure, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, true_or]

/-- The honest calls derive the FORS secrets of every landed index. -/
theorem mem_queries_honestCallsOf_forsSecrets {index : Index} (hland : Landed index) (κ : FTree) :
    .inr (keygenHashInput L.parameter (.fors index κ) L.seed, .leaves) ∈
      queries L.hashes (honestCallsOf L.seed) :=
  L.mem_queries_honestCallsOf_of_forsRoot hland κ (L.mem_queries_forsRoot_secrets index κ)

/-! ## The values agree -/

theorem chainStart_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf)
    (chain : ChainIndex) :
    (honestSeeded L).chainStart lay tree leaf chain = L.chainStart lay tree leaf chain := by
  unfold chainStart
  rw [secrets_honestSeeded L (L.mem_queries_honestCallsOf_otsSecrets lay htree hkept)]

theorem chainValue_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf)
    (chain : ChainIndex) :
    ∀ steps : ℕ,
      (honestSeeded L).chainValue lay tree leaf chain steps = L.chainValue lay tree leaf chain steps
  | 0 => by
    simp only [chainValue, chainFrom]
    exact chainStart_honestSeeded L lay htree hkept chain
  | steps + 1 => by
    have ih := chainValue_honestSeeded lay htree hkept chain steps
    simp only [chainValue] at ih ⊢
    simp only [chainFrom]
    split_ifs with hstep
    · rw [ih]
      refine hash_honestSeeded L ?_
      have h := L.mem_queries_honestCallsOf_of_inTable
        (domain := .chain lay tree leaf chain ⟨0 + steps, hstep⟩) ⟨htree, hkept⟩
      simpa only [slotInput, payload_chain, chainValue, Nat.zero_add] using h
    · rfl

theorem endpoints_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf) :
    (honestSeeded L).endpoints lay tree leaf = L.endpoints lay tree leaf :=
  funext fun chain ↦ chainValue_honestSeeded L lay htree hkept chain _

theorem treeValue_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) :
    ∀ level nodeIdx : ℕ, level ≤ keptHeight lay → nodeIdx < 2 ^ (keptHeight lay - level) →
      (honestSeeded L).treeValue lay tree level nodeIdx = L.treeValue lay tree level nodeIdx
  | 0, nodeIdx, _, hnode => by
    have hkept : Kept lay (leafOfNat nodeIdx) := kept_leafOfNat_of_lt lay (by simpa using hnode)
    simp only [treeValue]
    rw [endpoints_honestSeeded L lay htree hkept]
    refine hash_honestSeeded L ?_
    simpa only [slotInput, payload_leaf] using
      L.mem_queries_honestCallsOf_of_inTable (domain := .leaf lay tree (leafOfNat nodeIdx))
        ⟨htree, hkept⟩
  | level + 1, nodeIdx, hlevel, hnode => by
    have h2 : 2 * nodeIdx + 1 < 2 ^ (keptHeight lay - level) :=
      two_mul_add_one_lt_pow (by omega)
        (by rwa [show keptHeight lay - level - 1 = keptHeight lay - (level + 1) by omega])
    simp only [treeValue]
    rw [treeValue_honestSeeded lay htree level (2 * nodeIdx) (by omega) (by omega),
      treeValue_honestSeeded lay htree level (2 * nodeIdx + 1) (by omega) h2]
    refine hash_honestSeeded L ?_
    have hs : InTable (.hash (.node lay tree (level + 1) nodeIdx)) :=
      ⟨htree, by omega, by have := Completeness.keptHeight_le lay; omega, fun _ ↦ hnode,
        fun h ↦ absurd hlevel (Nat.not_le.mpr h)⟩
    simpa only [slotInput, L.payload_node_kept lay tree hlevel hnode] using
      L.mem_queries_honestCallsOf_of_inTable hs

theorem surrogates_honestSeeded (lay : Layer) :
    (honestSeeded L).surrogates lay = L.surrogates lay := by
  unfold surrogates
  by_cases h : keptHeight lay < layerHeight lay
  · rw [ite_eq_left h, ite_eq_left h]
    have hlay : lay = topLayer := by
      by_contra hne
      rw [Completeness.keptHeight_of_ne_top lay fun h0 ↦ hne (Fin.ext h0)] at h
      exact lt_irrefl _ h
    subst hlay
    rw [secrets_honestSeeded L (L.mem_queries_honestCallsOf_of_treeRoot topLayer
      (rootTree_lt_treeBits topLayer)
      (L.mem_queries_treeRoot_surrogates topLayer Concrete.rootTree h))]
  · rw [ite_eq_right h, ite_eq_right h]

theorem spineValue_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) :
    ∀ steps : ℕ, keptHeight lay + steps ≤ layerHeight lay →
      (honestSeeded L).spineValue lay tree steps = L.spineValue lay tree steps
  | 0, _ => by
    simp only [spineValue]
    exact treeValue_honestSeeded L lay htree _ 0 le_rfl (by simp)
  | steps + 1, hsteps => by
    have hlay : lay = topLayer := by
      by_contra hne
      rw [Completeness.keptHeight_of_ne_top lay fun h0 ↦ hne (Fin.ext h0)] at hsteps
      omega
    subst hlay
    simp only [spineValue]
    rw [spineValue_honestSeeded topLayer htree steps (by omega), surrogates_honestSeeded]
    refine hash_honestSeeded L ?_
    have hs : InTable (.hash (.node topLayer tree (keptHeight topLayer + steps + 1) 0)) :=
      ⟨htree, by omega, by omega, fun h ↦ absurd h (by omega), fun _ ↦ rfl⟩
    have hpayload := L.payload_node_spine topLayer tree (level := keptHeight topLayer + steps)
      (by omega) (by have := layerHeight_le topLayer; omega)
    rw [Nat.add_sub_cancel_left] at hpayload
    simpa only [slotInput, hpayload, surrogate] using L.mem_queries_honestCallsOf_of_inTable hs

theorem treeRoot_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) :
    (honestSeeded L).treeRoot lay tree = L.treeRoot lay tree :=
  spineValue_honestSeeded L lay htree _ (by have := Completeness.keptHeight_le lay; omega)

theorem root_honestSeeded : (honestSeeded L).root = L.root :=
  treeRoot_honestSeeded L topLayer (rootTree_lt_treeBits topLayer)

theorem publicKey_honestSeeded : (honestSeeded L).publicKey = L.publicKey := by
  unfold publicKey
  rw [root_honestSeeded, parameter_honestSeeded]

theorem forsSecret_honestSeeded {index : Index} (hland : Landed index) (κ : FTree) (leaf : FLeaf) :
    (honestSeeded L).forsSecret index κ leaf = L.forsSecret index κ leaf := by
  unfold forsSecret
  rw [secrets_honestSeeded L (L.mem_queries_honestCallsOf_forsSecrets hland κ)]

theorem forsValue_honestSeeded {index : Index} (hland : Landed index) (κ : FTree) :
    ∀ level node : ℕ, level ≤ forsHeight → node < 2 ^ (forsHeight - level) →
      (honestSeeded L).forsValue index κ level node = L.forsValue index κ level node
  | 0, node, _, _ => by
    simp only [forsValue]
    rw [forsSecret_honestSeeded L hland]
    refine hash_honestSeeded L ?_
    simpa only [slotInput, payload_forsLeaf] using
      L.mem_queries_honestCallsOf_of_inTable
        (domain := .forsLeaf index κ ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
        hland
  | level + 1, node, hlevel, hnode => by
    have hlt : level < forsHeight := by omega
    have h2 : 2 * node + 1 < 2 ^ (forsHeight - level) :=
      two_mul_add_one_lt_pow (by omega)
        (by rwa [show forsHeight - level - 1 = forsHeight - (level + 1) by omega])
    have hmod : node % 2 ^ forsHeight = node :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hnode (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    simp only [forsValue]
    rw [dite_eq_left hlt, dite_eq_left hlt,
      forsValue_honestSeeded hland κ level (2 * node) hlt.le (by omega),
      forsValue_honestSeeded hland κ level (2 * node + 1) hlt.le h2]
    refine hash_honestSeeded L ?_
    have hs : InTable (.hash (.forsNode index κ ⟨level, hlt⟩
        ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)) :=
      ⟨hland, by simpa only [hmod] using hnode⟩
    have hpayload := L.payload_forsNode index κ ⟨level, hlt⟩
      (node := ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
      (by simpa only [hmod] using hnode)
    have h := L.mem_queries_honestCallsOf_of_inTable hs
    simp only [slotInput, hpayload] at h
    simpa only [hmod] using h

theorem forsRoot_honestSeeded {index : Index} (hland : Landed index) (κ : FTree) :
    (honestSeeded L).forsRoot index κ = L.forsRoot index κ :=
  forsValue_honestSeeded L hland κ forsHeight 0 le_rfl (by simp)

theorem forsKey_honestSeeded {index : Index} (hland : Landed index) :
    (honestSeeded L).forsKey index = L.forsKey index := by
  unfold forsKey
  rw [show (honestSeeded L).forsRoot index = L.forsRoot index from
    funext fun κ ↦ forsRoot_honestSeeded L hland κ]
  refine hash_honestSeeded L ?_
  simpa only [slotInput, payload_forsRoots] using
    L.mem_queries_honestCallsOf_of_inTable (domain := .forsRoots index) hland

theorem keyMessage_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf) :
    (honestSeeded L).keyMessage lay tree leaf = L.keyMessage lay tree leaf := by
  unfold keyMessage
  split_ifs with hbelow
  · rw [treeRoot_honestSeeded L _ (childTree_lt_treeBits hbelow htree hkept)]
  · have hbottom : lay = bottomLayer := Fin.ext (by
      show lay.val = numLayers - 1
      have := lay.isLt
      omega)
    subst hbottom
    rw [forsKey_honestSeeded L (landed_childTree_bottom htree hkept)]

theorem layerMessage_honestSeeded {index : Index} (hland : Landed index) (lay : Layer) :
    (honestSeeded L).layerMessage index lay = L.layerMessage index lay :=
  keyMessage_honestSeeded L lay (treeIndexAt_lt_of_landed hland lay)
    (Completeness.kept_leafIndexAt index hland lay)

/-- An encoding at a trial of a reachable key agrees. -/
theorem encoding_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf)
    {counter : ℕ} (hc : counter < L.trialCount lay tree leaf) :
    (honestSeeded L).encoding lay tree leaf (L.keyMessage lay tree leaf)
        (BitVec.ofNat counterBits counter) =
      L.encoding lay tree leaf (L.keyMessage lay tree leaf) (BitVec.ofNat counterBits counter) := by
  have h := L.mem_queries_honestCallsOf_trial lay htree hkept hc
  rw [trialInput] at h
  unfold encoding
  rw [parameter_honestSeeded, keccakValue_honestSeeded L h]

/-- The trial counts agree once the encodings at the trials do. -/
theorem trialsFrom_honestSeeded (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) :
    ∀ attempts counter : ℕ,
      (∀ k < L.trialsFrom lay tree leaf message attempts counter,
        (honestSeeded L).encoding lay tree leaf message (BitVec.ofNat counterBits (counter + k)) =
          L.encoding lay tree leaf message (BitVec.ofNat counterBits (counter + k))) →
      (honestSeeded L).trialsFrom lay tree leaf message attempts counter =
        L.trialsFrom lay tree leaf message attempts counter
  | 0, _, _ => rfl
  | attempts + 1, counter, h => by
    have h0 := h 0 (by simp only [trialsFrom]; split_ifs <;> omega)
    rw [Nat.add_zero] at h0
    simp only [trialsFrom, h0]
    split_ifs with hsome
    · rfl
    · rw [trialsFrom_honestSeeded lay tree leaf message attempts (counter + 1) fun k hk ↦ by
        have := h (k + 1) (by simp only [trialsFrom, hsome, Bool.false_eq_true, ite_false]; omega)
        rwa [Nat.add_comm k 1, ← Nat.add_assoc] at this]

theorem trialCount_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf) :
    (honestSeeded L).trialCount lay tree leaf = L.trialCount lay tree leaf := by
  unfold trialCount
  rw [keyMessage_honestSeeded L lay htree hkept]
  exact trialsFrom_honestSeeded L lay tree leaf _ encodingAttemptLimit 0 fun k hk ↦ by
    rw [Nat.zero_add]
    exact encoding_honestSeeded L lay htree hkept hk

theorem trialInput_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf)
    (counter : ℕ) :
    (honestSeeded L).trialInput lay tree leaf counter = L.trialInput lay tree leaf counter := by
  unfold trialInput
  rw [parameter_honestSeeded, keyMessage_honestSeeded L lay htree hkept]

theorem keyTrials_honestSeeded (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf) :
    (honestSeeded L).keyTrials lay tree leaf = L.keyTrials lay tree leaf := by
  unfold keyTrials
  rw [trialCount_honestSeeded L lay htree hkept]
  exact List.map_congr_left fun counter _ ↦ trialInput_honestSeeded L lay htree hkept counter

theorem layerTrials_honestSeeded (D D' : Set ValuePosition) (lay : Layer) :
    (honestSeeded L).layerTrials D D' lay = L.layerTrials D D' lay := by
  unfold layerTrials
  refine List.flatMap_congr fun tree htree ↦ List.flatMap_congr fun leaf hleaf ↦ ?_
  rw [mem_treeList_iff] at htree
  rw [mem_keptLeafList_iff] at hleaf
  split_ifs
  · exact keyTrials_honestSeeded L lay htree hleaf
  · rfl

/-- The values at the payload positions of a structural slot agree. -/
theorem payloadIn_honestSeeded {s : Slot} (hs : InTable s) :
    PayloadIn (fun p ↦ (honestSeeded L).valueAt p = L.valueAt p) s := by
  have hchain : ∀ step < chainLength, ∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
      (chain : ChainIndex), tree.val < 2 ^ treeBits lay → Kept lay leaf →
      (honestSeeded L).valueAt (chainPosition lay tree leaf chain step) =
        L.valueAt (chainPosition lay tree leaf chain step) := by
    intro step hstep lay tree leaf chain htree hkept
    rw [valueAt_chainPosition _ lay tree leaf chain hstep,
      valueAt_chainPosition _ lay tree leaf chain hstep]
    exact chainValue_honestSeeded L lay htree hkept chain step
  cases s with
  | hash domain =>
    cases domain with
    | chain lay tree leaf chain step =>
      obtain ⟨htree, hkept⟩ := hs
      exact hchain step.val (by have := chainStep_lt step; omega) lay tree leaf chain htree hkept
    | leaf lay tree leaf =>
      obtain ⟨htree, hkept⟩ := hs
      exact fun chain ↦ hchain _ (by have := chainLength_pos; omega) lay tree leaf chain htree hkept
    | node lay tree level nodeIdx =>
      obtain ⟨htree, hone, hlayer, hkeptNode, hspine⟩ := hs
      simp only [PayloadIn]
      split_ifs with hle
      · have hnode := hkeptNode hle
        have h2 : 2 * nodeIdx + 1 < 2 ^ (keptHeight lay - (level - 1)) :=
          two_mul_add_one_lt_pow (by omega)
            (by rwa [show keptHeight lay - (level - 1) - 1 = keptHeight lay - level by omega])
        have hmax : 2 * nodeIdx + 1 < 2 ^ maxLayerHeight :=
          lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide)
            (le_trans (Nat.sub_le _ _) (le_trans (Completeness.keptHeight_le lay)
              (layerHeight_le lay))))
        refine ⟨?_, ?_⟩
        · rw [valueAt_treePosition_kept _ lay tree (by omega) (by omega),
            valueAt_treePosition_kept _ lay tree (by omega) (by omega)]
          exact treeValue_honestSeeded L lay htree _ _ (by omega) (by omega)
        · rw [valueAt_treePosition_kept _ lay tree (by omega) hmax,
            valueAt_treePosition_kept _ lay tree (by omega) hmax]
          exact treeValue_honestSeeded L lay htree _ _ (by omega) h2
      · have hlt := Nat.not_le.mp hle
        obtain rfl := hspine hlt
        have hmax : level ≤ maxLayerHeight := le_trans hlayer (layerHeight_le lay)
        refine ⟨?_, ?_⟩
        · rcases Nat.lt_or_ge (keptHeight lay) (level - 1) with hlt' | hge
          · rw [valueAt_treePosition_spine _ lay tree hlt' (by omega),
              valueAt_treePosition_spine _ lay tree hlt' (by omega)]
            exact spineValue_honestSeeded L lay htree _ (by omega)
          · have heq : level - 1 = keptHeight lay := by omega
            rw [heq, valueAt_treePosition_kept _ lay tree le_rfl (Nat.two_pow_pos _),
              valueAt_treePosition_kept _ lay tree le_rfl (Nat.two_pow_pos _)]
            exact treeValue_honestSeeded L lay htree _ 0 le_rfl (by simp)
        · rw [valueAt_surrogatePosition _ (by omega), valueAt_surrogatePosition _ (by omega)]
          exact congrFun (surrogates_honestSeeded L topLayer) _
    | encoding => exact hs.elim
    | forsLeaf index κ leaf =>
      show (honestSeeded L).forsSecret index κ leaf = L.forsSecret index κ leaf
      exact forsSecret_honestSeeded L hs κ leaf
    | forsNode index κ level node =>
      obtain ⟨hland, hnode⟩ := hs
      have h2 : 2 * node.val + 1 < 2 ^ (forsHeight - level.val) :=
        two_mul_add_one_lt_pow (by have := level.isLt; omega)
          (by rwa [show forsHeight - level.val - 1 = forsHeight - (level.val + 1) by omega])
      have hfh : 2 * node.val + 1 < 2 ^ forsHeight :=
        lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      simp only [PayloadIn]
      refine ⟨?_, ?_⟩
      · rw [valueAt_forsPosition _ index κ level.isLt.le (by omega),
          valueAt_forsPosition _ index κ level.isLt.le (by omega)]
        exact forsValue_honestSeeded L hland κ _ _ level.isLt.le (by omega)
      · rw [valueAt_forsPosition _ index κ level.isLt.le hfh,
          valueAt_forsPosition _ index κ level.isLt.le hfh]
        exact forsValue_honestSeeded L hland κ _ _ level.isLt.le h2
    | forsRoots index =>
      intro κ
      rw [valueAt_forsPosition _ index κ le_rfl (Nat.two_pow_pos _),
        valueAt_forsPosition _ index κ le_rfl (Nat.two_pow_pos _)]
      exact forsValue_honestSeeded L hs κ forsHeight 0 le_rfl (by simp)
  | keygen => exact hs.elim
  | randomizer => exact hs.elim
  | digest => exact hs.elim

theorem slotInput_honestSeeded {s : Slot} (hs : InTable s) :
    slotInput (honestSeeded L).parameter (honestSeeded L).valueAt s =
      slotInput L.parameter L.valueAt s := by
  rw [parameter_honestSeeded]
  exact slotInput_congr L.parameter (payloadIn_honestSeeded L hs)

/-! ## The schedule agrees -/

theorem batchInputs_honestSeeded (D D' : Set ValuePosition) :
    (honestSeeded L).batchInputs D D' = L.batchInputs D D' := by
  unfold batchInputs
  congr 1
  · exact List.flatMap_congr fun lay _ ↦ layerTrials_honestSeeded L D D' lay
  · refine List.map_congr_left fun s hs ↦ ?_
    have hs' : s ∈ Public D' ∧ s ∉ Public D := by simpa using (List.mem_filter.1 hs).2
    exact slotInput_honestSeeded L hs'.1.1

/-- The counter selection agrees once the encodings at the trials do. -/
theorem counterSelect_honestSeeded (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) :
    ∀ attempts counter : ℕ,
      (∀ k < L.trialsFrom lay tree leaf message attempts counter,
        (honestSeeded L).encoding lay tree leaf message (BitVec.ofNat counterBits (counter + k)) =
          L.encoding lay tree leaf message (BitVec.ofNat counterBits (counter + k))) →
      (honestSeeded L).counterSelect lay tree leaf message attempts counter =
        L.counterSelect lay tree leaf message attempts counter
  | 0, _, _ => rfl
  | attempts + 1, counter, h => by
    have h0 := h 0 (by simp only [trialsFrom]; split_ifs <;> omega)
    rw [Nat.add_zero] at h0
    simp only [counterSelect, h0]
    cases hsome : L.encoding lay tree leaf message (BitVec.ofNat counterBits counter) with
    | some digits => rfl
    | none =>
      exact counterSelect_honestSeeded lay tree leaf message attempts (counter + 1) fun k hk ↦ by
        have := h (k + 1) (by
          simp only [trialsFrom, hsome, Option.isSome_none, Bool.false_eq_true, ite_false]
          omega)
        rwa [Nat.add_comm k 1, ← Nat.add_assoc] at this

theorem layerSelect_honestSeeded {index : Index} (hland : Landed index) (lay : Layer) :
    (honestSeeded L).layerSelect index lay = L.layerSelect index lay := by
  unfold layerSelect otsSelect
  rw [layerMessage_honestSeeded L hland lay]
  have htree := treeIndexAt_lt_of_landed hland lay
  have hkept := Completeness.kept_leafIndexAt index hland lay
  exact counterSelect_honestSeeded L _ _ _ _ encodingAttemptLimit 0 fun k hk ↦ by
    rw [Nat.zero_add]
    exact encoding_honestSeeded L lay htree hkept hk

theorem disclosedAt_honestSeeded {index : Index} (hland : Landed index) (leaves : FTree → FLeaf) :
    disclosedAt (honestSeeded L) index leaves = disclosedAt L index leaves := by
  unfold disclosedAt
  simp only [layerSelect_honestSeeded L hland]

theorem disclosedOf_honestSeeded (answer : SigningAnswer) :
    disclosedOf (honestSeeded L) answer = disclosedOf L answer := by
  obtain ⟨sig, _ | digest⟩ := answer
  · rfl
  · simp only [disclosedOf]
    split_ifs with h
    · rw [disclosedAt_honestSeeded L h.2]
    · rfl

theorem disclosedLog_honestSeeded (log : SigningLog Message SigningAnswer) :
    disclosedLog (honestSeeded L) log = disclosedLog L log := by
  unfold disclosedLog
  simp only [disclosedOf_honestSeeded]

theorem batchPortsOf_honestSeeded (ports : HashInput → List (ProgramPort RateBits CapacityBits))
    (log : SigningLog Message SigningAnswer) (message : Message) (answer : SigningAnswer) :
    batchPortsOf (honestSeeded L) ports log message answer =
      batchPortsOf L ports log message answer := by
  unfold batchPortsOf
  rw [disclosedLog_honestSeeded, disclosedLog_honestSeeded, batchInputs_honestSeeded]

end SeededHashes

end leanSphincs.Quantum
