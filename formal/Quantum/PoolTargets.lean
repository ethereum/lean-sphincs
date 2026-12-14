module

public import Quantum.CoinLabels

@[expose] public section

/-!
# The targets at the pool positions do not depend on the read log

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the route of
`quantum-security/OPEN-DECISIONS.md` §2). Every FORS instance is a position of the canonical
graph, but only the landed ones are computed by the honest calls: the canonical inputs of the
others are not in the honest pool, so the coin view answers them from the read log. The single
hits of the classification never use them: a FORS exception is at a landed index, and the other
hits are at chain, leaf and tree positions. This file restricts the targets to the pool
positions and shows that the restricted targets of a classified outcome are the coins':

* `poolTable`, `poolTargets`: the structural table with the active positions narrowed to the
  pool-active ones (`PoolActive`). At an input whose address is a position with `ForsLanded`
  the targets are those of the full table (`targets_poolTable_eq`).
* `graphLabels_congr_pool`, `poolTable_congr`: two answer functions agreeing on the canonical
  inputs of the pool-active positions have the same labels at the positions with `ForsLanded`
  and the same restricted table.
* `poolTargets_coinView`: at the coin view of any read log, with the SHAKE256 table of the
  coins, the restricted targets are those of the coin hash (`keccakAnswer` of the coins), since
  the canonical inputs of the pool-active positions are honest slot inputs
  (`answerInput_eq_slotInput`, `Quantum/CoinLabels.lean`), hence in the honest pool
  (`answerInput_mem_honestPool`).
* The single hits as restricted target hits: `treeHit_poolTarget`,
  `forsException_poolTarget` (at a landed index), `leafOutputMatch_poolTarget`,
  `forwardMatch_poolTarget`; and the cases of a classified outcome with the coins' restricted
  targets (`classifiedOutcome_cases_pool`).

**Status.** Deterministic; reading the hit as an event of the read log's databases is a later
part. No security bound is proved here.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum

open Security Security.Graph Security.PrunedGraph Security.TargetAssignment
open Concrete (treeIndexAt leafIndexAt nodePayload leafPayload rootsPayload rootTree)

open SufCma

variable [Params]

/-! ## The restricted table -/

section table

variable [ShakeTable] (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
  (seed : MasterSeed) (labels : CanonicalGraphLabels)

/-- **The structural table at the pool-active positions** (and the surrogate boundary). -/
noncomputable def poolTable : Table :=
  referenceTable parameter (GraphCorrectness.otsSecrets f parameter seed)
    (GraphCorrectness.ftsSecrets f parameter seed) PoolActive
    (boundary (GraphCorrectness.surrogates parameter seed)) labels

/-- **The restricted targets of an input** in the table of the labels read off `f`. -/
noncomputable def poolTargets (pk : PublicKey) (input : HashInput) : Finset Digest :=
  targets pk.parameter (poolTable f pk.parameter seed (graphLabels f pk.parameter seed)) input

/-- **At the address of a position with `ForsLanded`, the restricted targets are the targets.** -/
theorem targets_poolTable_eq {domain : HashDomain} (position : Position)
    (hdomain : position.domain = domain) (hlanded : ForsLanded position) (payload : HashInput)
    (hlen : payload.length ≠ 2 * hashBytes + 56) :
    targets parameter (poolTable f parameter seed labels)
        (tweakableHashInput parameter domain payload) =
      targets parameter (HiddenBridge.graphTable f parameter seed labels)
        (tweakableHashInput parameter domain payload) := by
  subst hdomain
  simp only [targets, parseFields_tweakable _ _ _ hlen]
  unfold poolTable HiddenBridge.graphTable referenceTable
  rw [(positionAt_some_iff _ position).2 rfl]
  dsimp only
  by_cases hactive : active position
  · simp only [show PoolActive position from ⟨hactive, hlanded⟩, hactive, ↓reduceIte]
  · simp only [show ¬PoolActive position from fun h ↦ hactive h.1, hactive, ↓reduceIte]

/-- **An active hit at a position with `ForsLanded` is a restricted target hit.** -/
theorem pool_active_hit (position : Position) (hactive : active position)
    (hlanded : ForsLanded position) (input : HashInput)
    (hdom : ∃ payload, input = tweakableHashInput parameter position.domain payload)
    (hlen : input.length ≠ 3 * hashBytes + 78)
    (hne : input ≠ canonicalGraphInput parameter (GraphCorrectness.otsSecrets f parameter seed)
      (GraphCorrectness.ftsSecrets f parameter seed) position labels)
    (hout : truncateHash (f input) = truncateHash (labels position)) :
    truncateHash (f input) ∈ targets parameter (poolTable f parameter seed labels) input := by
  obtain ⟨payload, rfl⟩ := hdom
  rw [tweakableHashInput_length'] at hlen
  rw [targets_poolTable_eq f parameter seed labels position rfl hlanded payload (by omega)]
  exact HiddenBridge.active_hit f parameter seed labels position hactive payload (by omega) hne
    hout

/-- **An active hit at the address of a position with `ForsLanded` is a restricted target
hit**, with the payload given. -/
theorem pool_hit (position : Position) (hactive : active position)
    (hlanded : ForsLanded position) (payload : HashInput)
    (hlen : payload.length ≠ 2 * hashBytes + 56)
    (hne : tweakableHashInput parameter position.domain payload ≠
      canonicalGraphInput parameter (GraphCorrectness.otsSecrets f parameter seed)
        (GraphCorrectness.ftsSecrets f parameter seed) position labels)
    (hout : truncateHash (f (tweakableHashInput parameter position.domain payload)) =
      truncateHash (labels position)) :
    truncateHash (f (tweakableHashInput parameter position.domain payload)) ∈
      targets parameter (poolTable f parameter seed labels)
        (tweakableHashInput parameter position.domain payload) := by
  rw [targets_poolTable_eq f parameter seed labels position rfl hlanded payload hlen]
  exact HiddenBridge.active_hit f parameter seed labels position hactive payload hlen hne hout

end table

/-! ## Congruence -/

section congr

variable [ShakeTable] (f g : QueryImpl HashSpec Id) (parameter : PublicParameter)
  (seed : MasterSeed)

/-- The canonical input of a position under the labels of `g`. -/
noncomputable abbrev graphInput (position : Position) : HashInput :=
  canonicalGraphInput parameter (GraphCorrectness.otsSecrets g parameter seed)
    (GraphCorrectness.ftsSecrets g parameter seed) position (graphLabels g parameter seed)

variable {f g parameter seed}

/-- **Labels of two answer functions agreeing on the canonical inputs of the pool-active
positions agree at the positions with `ForsLanded`.** -/
theorem graphLabels_congr_pool
    (h : ∀ position, PoolActive position →
      f (graphInput g parameter seed position) = g (graphInput g parameter seed position)) :
    ∀ position, ForsLanded position →
      graphLabels f parameter seed position = graphLabels g parameter seed position := by
  intro position
  induction hk : position.depth using Nat.strong_induction_on generalizing position with
  | _ k ih =>
    intro hlanded
    unfold graphLabels
    by_cases hactive : active position
    · rw [answerLabels_of_active _ _ _ _ _ hactive, answerLabels_of_active _ _ _ _ _ hactive,
        otsSecrets_eq f parameter seed g, ftsSecrets_eq f parameter seed g]
      have hin : canonicalGraphInput parameter (GraphCorrectness.otsSecrets g parameter seed)
          (GraphCorrectness.ftsSecrets g parameter seed) position
          (answerLabels f parameter (GraphCorrectness.otsSecrets g parameter seed)
            (GraphCorrectness.ftsSecrets g parameter seed)
            (initialLabels (GraphCorrectness.surrogates parameter seed))) =
          graphInput g parameter seed position := by
        refine canonicalGraphInput_congr parameter _ _ position _ _ fun child hchild ↦ ?_
        have hlt := Position.depth_lt_of_mem_children hchild
        have hc := ih child.depth (hk ▸ hlt) child rfl
          (forsLanded_of_mem_children hlanded hchild)
        unfold graphLabels at hc
        rw [otsSecrets_eq f parameter seed g, ftsSecrets_eq f parameter seed g] at hc
        exact congrArg truncateHash hc
      rw [hin]
      exact h position ⟨hactive, hlanded⟩
    · rw [answerLabels_of_not_active _ _ _ _ _ hactive,
        answerLabels_of_not_active _ _ _ _ _ hactive]

/-- **The restricted tables of two answer functions agreeing on the canonical inputs of the
pool-active positions agree.** -/
theorem poolTable_congr
    (h : ∀ position, PoolActive position →
      f (graphInput g parameter seed position) = g (graphInput g parameter seed position)) :
    poolTable f parameter seed (graphLabels f parameter seed) =
      poolTable g parameter seed (graphLabels g parameter seed) := by
  have hlabels := graphLabels_congr_pool h
  funext fields
  unfold poolTable referenceTable
  rw [otsSecrets_eq f parameter seed g, ftsSecrets_eq f parameter seed g]
  split
  · rfl
  · rename_i position _
    split_ifs with hpool
    · have hin : canonicalGraphInput parameter (GraphCorrectness.otsSecrets g parameter seed)
          (GraphCorrectness.ftsSecrets g parameter seed) position (graphLabels f parameter seed) =
          graphInput g parameter seed position :=
        canonicalGraphInput_congr parameter _ _ position _ _ fun child hchild ↦ by
          rw [hlabels child (forsLanded_of_mem_children hpool.2 hchild)]
      rw [hin, hlabels position hpool.2]
    · rfl

end congr

/-! ## The single hits as restricted target hits -/

section hits

open Security.SignatureWitness Concrete Completeness

set_option backward.isDefEq.respectTransparency false

variable [ShakeTable] (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
  (seed : MasterSeed)

/-- **A WOTS+C leaf output match at an active key is a restricted target hit.** -/
theorem leafOutput_poolHit (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive lay tree leaf) (trace : List HashInput)
    (h : Wots.LeafOutputMatch f parameter lay tree leaf
      (Completeness.otsSecret f parameter lay tree leaf seed) trace) :
    ∃ input ∈ trace, truncateHash (f input) ∈
      targets parameter (poolTable f parameter seed (graphLabels f parameter seed)) input := by
  have hconsistent := consistent_graphLabels f parameter seed
  obtain ⟨endpoints, hne, hmem, hout⟩ := h
  refine ⟨_, hmem, pool_hit f parameter seed _ (.leaf lay tree leaf) hactive trivial _
    (by rw [leafPayload, Short.flatMap_bytes_length]; exact hashBytes_mul_ne _) ?_ ?_⟩
  · rw [GraphCorrectness.leaf_input f parameter seed _ hconsistent lay tree leaf hactive]
    intro heq
    exact hne (tweakableInput_injective heq).2.2
  · change truncateHash (f (tweakableHashInput parameter (.leaf lay tree leaf)
      (leafPayload endpoints))) = _
    rw [hout, GraphCorrectness.leaf_value f parameter seed _ hconsistent lay tree leaf hactive,
      SignatureWitness.canonical_wots_leaf]

/-- **A chain output match at an active key is a restricted target hit.** -/
theorem chainOutput_poolHit (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive lay tree leaf) (trace : List HashInput)
    (h : Wots.ChainOutputMatch f parameter lay tree leaf
      (Completeness.otsSecret f parameter lay tree leaf seed) trace) :
    ∃ input ∈ trace, truncateHash (f input) ∈
      targets parameter (poolTable f parameter seed (graphLabels f parameter seed)) input := by
  have hconsistent := consistent_graphLabels f parameter seed
  obtain ⟨index, step, payload, hmem, hne, hout⟩ := h
  refine ⟨_, hmem, pool_hit f parameter seed _ (.chain lay tree leaf index step) hactive trivial
    _ (by rw [bytesLE_length]; omega) ?_ ?_⟩
  · rw [GraphCorrectness.chain_input f parameter seed _ hconsistent lay tree leaf hactive index
      step]
    intro heq
    exact hne (bytesLE_injective (tweakableInput_injective heq).2.2)
  · change truncateHash (f (tweakableHashInput parameter (.chain lay tree leaf index step)
      (bytesLE hashBytes payload))) = _
    rw [hout, GraphCorrectness.chain_value f parameter seed _ hconsistent lay tree leaf hactive
      index step]
    rfl

/-- **A FORS exception at a landed index is a restricted target hit** in the recovery's
queries. -/
theorem forsException_poolHit {index : Index} (hland : Landed index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening) (h : Fors.Exception f parameter index seed leaves opening) :
    ∃ input ∈ queriedInputs f
        (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey),
      truncateHash (f input) ∈
        targets parameter (poolTable f parameter seed (graphLabels f parameter seed)) input := by
  have hconsistent := consistent_graphLabels f parameter seed
  have hcanon : ∀ κ (leaf : FLeaf), Fors.leafValue f parameter index κ leaf
      (Completeness.forsSecretValue f parameter index κ seed leaf) =
        Completeness.forsLeafValue f parameter index κ seed leaf := fun κ leaf => by
    rw [Fors.leafValue_canonical, Completeness.forsNodeValue_zero]
  rcases h with ⟨κ, hne, heq⟩ | ⟨κ, level, hlevel, -, hneq, hout⟩ | hroots
  · refine ⟨_, Fors.leafInput_mem f parameter index leaves opening κ,
      pool_hit f parameter seed _ (.fleaf index κ (leaves κ)) trivial hland _
        (by rw [bytesLE_length]; omega) ?_ ?_⟩
    · rw [GraphCorrectness.fleaf_input f parameter seed _ index κ (leaves κ)]
      intro hinput
      exact hne (bytesLE_injective (tweakableInput_injective hinput).2.2)
    · rw [GraphCorrectness.fleaf_value f parameter seed _ hconsistent, ← hcanon, ← heq]
      simp only [Fors.leafValue, forsLeafHash, Completeness.eval_tweakableHash]
      rfl
  · have hl1 : level + 1 ≤ forsHeight := hlevel
    rw [hcanon] at hneq hout
    refine ⟨_, Fors.nodeInput_mem f parameter index leaves opening κ level hlevel,
      pool_active_hit f parameter seed _ (GraphCorrectness.forsPosition index κ (level + 1) hl1
        ⟨(leaves κ).val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt (leaves κ).isLt⟩)
        trivial (forsLanded_forsPosition hland ..) _ ?_ ?_ ?_ ?_⟩
    · exact ⟨_, by rw [GraphCorrectness.fors_path_domain index κ (leaves κ) level hlevel]; rfl⟩
    · unfold merkleInput orderedPayload
      split <;> (simp only [tweakableHashInput_length', nodePayload, List.length_append,
        bytesLE_length]; omega)
    · rw [GraphCorrectness.fors_path_input f parameter seed _ hconsistent index κ _ level hlevel]
      exact hneq
    · rw [GraphCorrectness.fors_path_value f parameter seed _ hconsistent index κ _ (level + 1)
        hl1]
      exact hout
  · refine ⟨_, Fors.rootsInput_mem f parameter index leaves opening,
      pool_active_hit f parameter seed _ (.froots index) trivial hland _ ⟨_, rfl⟩
        (by
          rw [Fors.rootsInput, tweakableHashInput_length', rootsPayload,
            Short.flatMap_bytes_length]
          have := hashBytes_mul_ne forsTrees
          omega) ?_ ?_⟩
    · rw [GraphCorrectness.froots_input_canonical f parameter seed _ hconsistent index]
      exact hroots.input_ne
    · rw [GraphCorrectness.froots_value f parameter seed _ hconsistent index]
      exact hroots.2

/-- **A tree hit is a restricted target hit** in the verifier's trace. -/
theorem treeHit_poolHit (pk : PublicKey) (message : Message) (signature : Signature) (j : ℕ)
    (h : SignatureWitness.TreeHit f pk seed message signature j) :
    ∃ input ∈ SignatureWitness.trace f pk message signature, truncateHash (f input) ∈
      targets pk.parameter
        (poolTable f pk.parameter seed (graphLabels f pk.parameter seed)) input := by
  have hconsistent := consistent_graphLabels f pk.parameter seed
  have hboundary := boundaryCorrect_graphLabels f pk.parameter seed
  obtain ⟨-, value, -, hrun, hcase⟩ := h
  generalize hlay : layerUp j = lay at hrun hcase
  generalize htree : SignatureWitness.keyTree (SignatureWitness.index f pk message signature)
    lay = tree at hrun hcase
  generalize hleaf : SignatureWitness.keyLeaf (SignatureWitness.index f pk message signature)
    lay = leaf at hrun hcase
  generalize hpath : signaturePath signature lay = path at hrun hcase
  have hmem : ∀ level, level < layerHeight lay →
      merkleInput f pk.parameter (fun height index => .node lay tree height index) leaf.val path
        value level ∈ SignatureWitness.trace f pk message signature := by
    intro level hlevel
    apply hrun
    rw [← merkleFold_treeFold]
    exact merkleInput_mem f pk.parameter _ leaf.val path value (layerHeight lay) level hlevel
  rcases hcase with ⟨reference, hreference, level, hlevel, hparent, hne, hout⟩ |
    ⟨hlaytop, level, hlevel, ⟨hlower, hpositive, hsurrogate⟩, haddress⟩
  · refine ⟨_, hmem level hlevel, ?_⟩
    have hlen : (orderedPayload (leaf.val.testBit level)
        (merkleValue f pk.parameter (fun height index => .node lay tree height index) leaf.val
          path value level) (path level)).length ≠ 2 * hashBytes + 56 := by
      unfold orderedPayload
      split <;> (simp only [nodePayload, List.length_append, bytesLE_length]; omega)
    have hpos := pool_hit f pk.parameter seed _
      (GraphCorrectness.treePosition lay tree (level + 1) (hlevel.trans_le (layerHeight_le lay))
        ⟨reference.val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt reference.isLt⟩)
      (GraphCorrectness.tree_path_active lay tree reference hreference (level + 1) hlevel)
      (forsLanded_treePosition ..)
      (orderedPayload (leaf.val.testBit level)
        (merkleValue f pk.parameter (fun height index => .node lay tree height index) leaf.val
          path value level) (path level))
      hlen
      (by
        rw [GraphCorrectness.tree_path_input f pk.parameter seed _ hconsistent hboundary lay tree
          reference hreference level hlevel]
        intro heq
        apply hne
        unfold merkleInput
        rw [hparent]
        exact heq)
      (by
        rw [GraphCorrectness.tree_path_value f pk.parameter seed _ hconsistent hboundary lay tree
          reference hreference (level + 1) hlevel]
        change truncateHash (f (tweakableHashInput pk.parameter
          (.node lay tree (level + 1) (reference.val / 2 ^ (level + 1))) _)) = _
        rw [← hparent]
        exact hout)
    unfold merkleInput
    rw [hparent]
    exact hpos
  · subst hlaytop
    have htop : tree = rootTree := by
      rw [← htree]; exact Completeness.treeIndexAt_top _
    subst htop
    refine ⟨_, hmem (level - 1) (by omega), ?_⟩
    have hlevel' : level < maxLayerHeight := hlevel.trans_le (layerHeight_le _)
    have hentry := PrunedGraph.referenceTable_surrogate pk.parameter
      (GraphCorrectness.otsSecrets f pk.parameter seed)
      (GraphCorrectness.ftsSecrets f pk.parameter seed)
      (GraphCorrectness.surrogates pk.parameter seed) (graphLabels f pk.parameter seed) topLayer
      rootTree ⟨level, hlevel'⟩ hpositive rfl rfl hlower
    have hinput : merkleInput f pk.parameter
        (fun height index => .node topLayer rootTree height index)
        leaf.val path value (level - 1) =
        tweakableHashInput pk.parameter (.node topLayer rootTree level (boundaryIndex level))
          (orderedPayload (leaf.val.testBit (level - 1))
            (merkleValue f pk.parameter
              (fun height index => .node topLayer rootTree height index)
              leaf.val path value (level - 1)) (path (level - 1))) := by
      simp only [merkleInput, Nat.sub_add_cancel hpositive, haddress]
    have hlen : (orderedPayload (leaf.val.testBit (level - 1))
        (merkleValue f pk.parameter (fun height index => .node topLayer rootTree height index)
          leaf.val path value (level - 1)) (path (level - 1))).length ≠
        2 * hashBytes + 56 := by
      unfold orderedPayload
      split <;> (simp only [nodePayload, List.length_append, bytesLE_length]; omega)
    rw [hinput, targets_poolTable_eq f pk.parameter seed _
      (boundaryPosition topLayer rootTree ⟨level, hlevel'⟩ hpositive)
      (boundaryPosition_domain topLayer rootTree ⟨level, hlevel'⟩ hpositive) trivial _ hlen]
    unfold HiddenBridge.graphTable
    rw [targets_at_entry _ _ _ _ hlen _ hentry]
    simp only [reduceCtorEq, ↓reduceIte, Finset.mem_singleton]
    rw [← hinput]
    exact hsurrogate

end hits

/-! ## The cases of the classification -/

section cases

open Security.SignatureWitness

variable [ShakeTable] {f : QueryImpl HashSpec Id} {pk : PublicKey} {seed : MasterSeed}
  {message : Message} {signature : Signature}

/-- **A WOTS+C exception at a key of a landed index is a restricted target hit or paired.** -/
theorem wotsException_cases_pool (hland : Landed (index f pk message signature)) {lay : Layer}
    (h : WotsException f pk seed message signature lay) :
    (∃ input ∈ trace f pk message signature,
      truncateHash (f input) ∈ poolTargets f seed pk input) ∨
      PairedWots f pk seed message signature lay := by
  have hkey : KeyActive lay (keyTree (index f pk message signature) lay)
      (keyLeaf (index f pk message signature) lay) := ⟨_, hland, rfl, rfl⟩
  rcases h with henc | hleaf | (⟨chain, hforward⟩ | htwo | hcontact | hmarker)
  · exact Or.inr (Or.inl henc)
  · exact Or.inl (leafOutput_poolHit f pk.parameter seed lay _ _ hkey _ hleaf)
  · obtain ⟨step, payload, -, hmem, hhit⟩ := hforward
    exact Or.inl (chainOutput_poolHit f pk.parameter seed lay _ _ hkey _
      ⟨chain, step, payload, hmem, hhit⟩)
  · exact Or.inr (Or.inr (Or.inl htwo))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hcontact)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hmarker)))

/-- **The cases of the classification with the restricted targets**: a restricted target hit in
the verifier's trace, the canonical opening, or a landed index with a paired WOTS+C case. -/
theorem classified_cases_pool
    (h : (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay =
        some (counter lay)) ∧
      CanonicalOpening f pk seed message signature counter
        (chosenWord f pk.parameter seed (index f pk message signature))) ∨
    (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
    (Landed (index f pk message signature) ∧
      ((∃ lay, WotsException f pk seed message signature lay) ∨
        ForsException f pk seed message signature))) :
    (∃ input ∈ trace f pk message signature,
      truncateHash (f input) ∈ poolTargets f seed pk input) ∨
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay =
        some (counter lay)) ∧
      CanonicalOpening f pk seed message signature counter
        (chosenWord f pk.parameter seed (index f pk message signature))) ∨
    (Landed (index f pk message signature) ∧
      ∃ lay, PairedWots f pk seed message signature lay) := by
  rcases h with hcanon | ⟨j, -, htree⟩ | ⟨hland, ⟨lay, hwots⟩ | hfors⟩
  · exact Or.inr (Or.inl hcanon)
  · exact Or.inl (treeHit_poolHit f seed pk message signature j htree)
  · rcases wotsException_cases_pool hland hwots with hhit | hpaired
    · exact Or.inl hhit
    · exact Or.inr (Or.inr ⟨hland, lay, hpaired⟩)
  · obtain ⟨input, hin, hout⟩ := forsException_poolHit f pk.parameter seed hland _ _ hfors.1
    exact Or.inl ⟨input, verification_fors_run f pk message signature input hin, hout⟩

end cases

/-! ## The restricted targets at the coin view -/

section coin

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **The canonical input of a pool-active position under the coins' labels is in the honest
pool.** -/
theorem answerInput_mem_honestPool {position : Position} (h : PoolActive position) :
    letI : ShakeTable := coinShakeTable coins
    (coinSeeded seed coins).answerInput position ∈ honestPool (coinSeeded 0 coins) := by
  let _ : ShakeTable := coinShakeTable coins
  rw [(coinSeeded seed coins).answerInput_eq_slotInput (shakePrefix_coinShakeTable seed coins)
    position h, ← honestPool_coinSeeded_seed coins seed 0]
  exact List.mem_filterMap.2
    ⟨_, (coinSeeded seed coins).mem_queries_honestCallsOf_of_inTable (inTable_of_poolActive h),
      rfl⟩

/-- **The restricted targets at the coin view of any read log are the coins'.** -/
theorem poolTargets_coinView (log : ReadLog) :
    letI : ShakeTable := coinShakeTable coins
    poolTargets (coinView π coins log) seed (coinData π seed coins).publicKey =
      poolTargets (coinSeeded seed coins).keccakAnswer seed (coinData π seed coins).publicKey := by
  let _ : ShakeTable := coinShakeTable coins
  have h : poolTable (coinView π coins log) (coinSeeded seed coins).parameter seed
      (graphLabels (coinView π coins log) (coinSeeded seed coins).parameter seed) =
      poolTable (coinSeeded seed coins).keccakAnswer (coinSeeded seed coins).parameter seed
        (graphLabels (coinSeeded seed coins).keccakAnswer (coinSeeded seed coins).parameter
          seed) := by
    refine poolTable_congr fun position hpool ↦ ?_
    have hmem : graphInput (coinSeeded seed coins).keccakAnswer (coinSeeded seed coins).parameter
        seed position ∈ honestPool (coinSeeded 0 coins) :=
      answerInput_mem_honestPool seed coins hpool
    unfold coinView
    rw [ite_eq_left hmem]
    rfl
  funext input
  exact congrArg (fun table ↦ targets (coinSeeded seed coins).parameter table input) h

/-- **The cases of a classified outcome with the coins' restricted targets**: a hit in the
verifier's trace at the coin view of the read log on a target that the coins fix, the canonical
opening, or a landed index with a paired WOTS+C case. -/
theorem classifiedOutcome_cases_pool {o : OutcomeValue}
    (h : ClassifiedOutcome π seed coins o) :
    letI : ShakeTable := coinShakeTable coins
    (∃ input ∈ SignatureWitness.trace (coinView π coins o.2.2.1)
        (coinData π seed coins).publicKey o.1.1.1 o.1.1.2,
      truncateHash (coinView π coins o.2.2.1 input) ∈
        poolTargets (coinSeeded seed coins).keccakAnswer seed (coinData π seed coins).publicKey
          input) ∨
    (∃ counter : Layer → Counter,
      (∀ lay, SignatureWitness.chosenCounter (coinView π coins o.2.2.1)
        (coinData π seed coins).publicKey.parameter seed
        (SignatureWitness.index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey
          o.1.1.1 o.1.1.2) lay = some (counter lay)) ∧
      SignatureWitness.CanonicalOpening (coinView π coins o.2.2.1)
        (coinData π seed coins).publicKey seed o.1.1.1 o.1.1.2 counter
        (SignatureWitness.chosenWord (coinView π coins o.2.2.1)
          (coinData π seed coins).publicKey.parameter seed
          (SignatureWitness.index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey
            o.1.1.1 o.1.1.2))) ∨
    (Landed (SignatureWitness.index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey
        o.1.1.1 o.1.1.2) ∧
      ∃ lay, PairedWots (coinView π coins o.2.2.1) (coinData π seed coins).publicKey seed
        o.1.1.1 o.1.1.2 lay) := by
  let _ : ShakeTable := coinShakeTable coins
  rw [← poolTargets_coinView π seed coins o.2.2.1]
  exact classified_cases_pool h

end coin

end leanSphincs.Quantum

end
