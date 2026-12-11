module

public import Proof.Classification.Hidden
public import Proof.GraphView.Signer
public import Proof.Reduction.ShortInputs

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Classification of an accepted signature, walking down the layers of the path of a landed index:
at each layer a tree hit, a WOTS+C exception, or the canonical message (at the bottom, the FORS key). -/

open OracleComp OracleSpec

namespace leanSphincs.Security.SignatureWitness
open Concrete PrunedGraph

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode

variable [Params] [ShakeTable]

/-- The three WOTS exceptions at the key of layer `lay` of the forgery's path. -/
def WotsException (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (lay : Layer) : Prop :=
  let leaf := index f pk message signature
  let inputs := trace f pk message signature
  ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (canonicalMessage f pk.parameter seed leaf lay) inputs ∨
  Wots.LeafOutputMatch f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed) inputs ∨
  Wots.ChainException f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (chosenWord f pk.parameter seed leaf lay)
    (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed) inputs

/-- A canonical WOTS and tree opening at every layer, with FORS openings that recover the FORS key. -/
def RecoveredOpening (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (referenceCounter : Layer → Counter) : Prop :=
  let leaf := index f pk message signature
  Landed leaf ∧
    (∀ lay, CanonicalLayer f pk seed leaf signature lay (referenceCounter lay)
      (chosenWord f pk.parameter seed leaf lay)) ∧
    verificationFors f pk message signature = canonicalFors f pk.parameter seed leaf

omit [ShakeTable] in
theorem crossing_boundary (leaf reference : LeafIndex)
    (hreference : Kept topLayer reference) (level : Nat) (hlower : keptHeight topLayer ≤ level)
    (hparent : leaf.val / 2 ^ (level + 1) = reference.val / 2 ^ (level + 1))
    (hbit : leaf.val.testBit level ≠ reference.val.testBit level) :
    leaf.val / 2 ^ level = boundaryIndex level := by
  have hspine : reference.val / 2 ^ level = spineIndex level := by
    have hsum : keptHeight topLayer + (level - keptHeight topLayer) = level := Nat.add_sub_of_le hlower
    rw [← hsum, Completeness.kept_div topLayer reference hreference]
    simp only [spineIndex, Nat.add_sub_cancel_left]
  unfold boundaryIndex
  rw [← hspine]
  have hl : (leaf.val / 2 ^ level) / 2 = (reference.val / 2 ^ level) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    exact hparent
  have hbl : (leaf.val / 2 ^ level) % 2 ≠ (reference.val / 2 ^ level) % 2 := by
    intro heq
    apply hbit
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, heq]
  apply Nat.eq_of_testBit_eq
  intro bit
  show (leaf.val / 2 ^ level).testBit bit = ((reference.val / 2 ^ level) ^^^ 1).testBit bit
  rw [Nat.testBit_xor]
  cases bit with
  | zero =>
      simp only [Nat.testBit_zero]
      have h1 := Nat.mod_two_eq_zero_or_one (leaf.val / 2 ^ level)
      have h2 := Nat.mod_two_eq_zero_or_one (reference.val / 2 ^ level)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
  | succ bit =>
      rw [Nat.testBit_succ, Nat.testBit_succ, hl]
      simp [Nat.testBit_succ]

theorem outside_witness_address (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf reference : LeafIndex) (path : Nat → Digest) (value : Digest)
    (hb : 0 < keptHeight topLayer) (hreference : Kept topLayer reference)
    (houtside : ¬Kept topLayer leaf) (hleaf : leaf.val < 2 ^ layerHeight topLayer)
    (hrange : reference.val < 2 ^ layerHeight topLayer)
    (hfold : evalWithAnswerFn f (treeFold parameter topLayer rootTree leaf path (layerHeight topLayer) value :
      OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.treeRoot parameter topLayer rootTree seed : OracleComp HashSpec Digest)) :
    (∃ level, level < layerHeight topLayer ∧
      MerkleMatch f parameter (fun height index => .node topLayer rootTree height index)
        leaf.val reference.val path (canonicalTreePath f parameter topLayer rootTree seed reference)
        value (Completeness.node f parameter topLayer rootTree seed 0 reference.val) level) ∨
    ∃ level, level < layerHeight topLayer ∧
      SurrogatePreimage f parameter topLayer rootTree seed leaf path value level ∧
      leaf.val / 2 ^ level = boundaryIndex level := by
  have hparent : leaf.val / 2 ^ layerHeight topLayer = reference.val / 2 ^ layerHeight topLayer := by
    rw [Nat.div_eq_of_lt hleaf, Nat.div_eq_of_lt hrange]
  have hroot := canonicalTreePath_root f parameter topLayer rootTree seed reference hreference
  have hfold' : merkleValue f parameter (fun height index => .node topLayer rootTree height index)
      leaf.val path value (layerHeight topLayer) =
      merkleValue f parameter (fun height index => .node topLayer rootTree height index)
        reference.val (canonicalTreePath f parameter topLayer rootTree seed reference)
        (Completeness.node f parameter topLayer rootTree seed 0 reference.val) (layerHeight topLayer) := by
    rw [hroot, merkleValue, merkleFold_treeFold]
    exact hfold
  rcases merkleFold_classification f parameter (fun height index => .node topLayer rootTree height index)
    leaf.val reference.val path (canonicalTreePath f parameter topLayer rootTree seed reference)
    value (Completeness.node f parameter topLayer rootTree seed 0 reference.val) (layerHeight topLayer)
    hparent hfold' with hgood | ⟨level, hlevel, hparent, hbit, hcross⟩ | hmatch
  · have heq : leaf = reference := Fin.ext hgood.1
    exact False.elim (houtside (heq ▸ hreference))
  · have hlower : keptHeight topLayer ≤ level := by
      by_contra hnot
      have hle : level + 1 ≤ keptHeight topLayer := by omega
      have hquot := quotient_eq_above hle hparent
      apply houtside
      unfold Kept
      exact hquot.trans hreference
    have hpositive : 0 < level := lt_of_lt_of_le hb hlower
    refine Or.inr ⟨level, hlevel, ⟨hlower, hpositive, ?_⟩,
      crossing_boundary leaf reference hreference level hlower hparent hbit⟩
    rw [← merkleValue_succ, Nat.sub_add_cancel (by omega : 1 ≤ level), hcross,
      canonicalTreePath_surrogate f parameter topLayer rootTree seed reference level hlower hlevel]
  · exact Or.inl hmatch

/-- The verifier's tree exception at the layer `j` steps above the bottom: a match against the
honest tree at a kept reference leaf, or at the top layer a surrogate preimage at its boundary address. -/
def TreeHit (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (j : Nat) : Prop :=
  let leaf := index f pk message signature
  let lay := layerUp j
  TreeActive lay (keyTree leaf lay) ∧
  ∃ value, layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j) =
      some value ∧
    ContainsRun f (trace f pk message signature)
      (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) (signaturePath signature lay)
        (layerHeight lay) value) ∧
    ((∃ reference : LeafIndex, KeyActive lay (keyTree leaf lay) reference ∧
        ∃ level, level < layerHeight lay ∧
      MerkleMatch f pk.parameter (fun height index => .node lay (keyTree leaf lay) height index)
        (keyLeaf leaf lay).val reference.val (signaturePath signature lay)
        (canonicalTreePath f pk.parameter lay (keyTree leaf lay) seed reference)
        value (Completeness.node f pk.parameter lay (keyTree leaf lay) seed 0 reference.val) level) ∨
    (lay = topLayer ∧ ∃ level, level < layerHeight lay ∧
      SurrogatePreimage f pk.parameter lay (keyTree leaf lay) seed (keyLeaf leaf lay)
        (signaturePath signature lay) value level ∧
      (keyLeaf leaf lay).val / 2 ^ level = boundaryIndex level))

/-- The canonical opening of one layer with its chosen counter. -/
def ChosenLayer (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (lay : Layer) : Prop :=
  let leaf := index f pk message signature
  ∃ counter, chosenCounter f pk.parameter seed leaf lay = some counter ∧
    CanonicalLayer f pk seed leaf signature lay counter (chosenWord f pk.parameter seed leaf lay)

/-- One layer of the walk of a landed index: if its fold is the honest root of its tree, the layer
and its key's message are canonical, or the layer has a tree hit or a WOTS exception. -/
theorem layer_step (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true)
    (hland : Landed (index f pk message signature)) (j : Nat) (hj : j < numLayers)
    (hfold : walkFold f pk.parameter (index f pk message signature) signature
        (verificationFors f pk message signature) j =
      evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
        (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest)) :
    (ChosenLayer f pk seed message signature (layerUp j) ∧
        verificationMessage f pk message signature j =
          canonicalMessage f pk.parameter seed (index f pk message signature) (layerUp j)) ∨
      TreeHit f pk seed message signature j ∨
      WotsException f pk seed message signature (layerUp j) := by
  obtain ⟨-, hlayers⟩ := verified_layers f pk message signature hverified
  have hidx : verificationIndex f pk message signature = index f pk message signature := rfl
  simp only [hidx] at hlayers
  obtain ⟨⟨value, hvalue⟩, hrunLeaf, hrunFold⟩ := hlayers j hj
  set leaf := index f pk message signature with hleafdef
  set lay := layerUp j with hlaydef
  change layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j) =
    some value at hvalue
  have hfold' : evalWithAnswerFn f (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
      (signaturePath signature lay) (layerHeight lay) value : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.treeRoot pk.parameter lay (keyTree leaf lay) seed :
        OracleComp HashSpec Digest) := by
    rw [← hfold]
    change _ = layerFold f pk.parameter leaf signature lay
      ((layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j)).getD 0)
    rw [hvalue, Option.getD_some]
    rfl
  have hrunFold' : ContainsRun f (trace f pk message signature)
      (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) (signaturePath signature lay)
        (layerHeight lay) value) := by
    have h := hrunFold
    change ContainsRun f _ (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
      (signaturePath signature lay) (layerHeight lay)
      ((layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j)).getD 0)) at h
    rwa [hvalue, Option.getD_some] at h
  have hkept : Kept lay (keyLeaf leaf lay) :=
    Completeness.kept_leafIndexAt leaf hland lay
  have hactive : KeyActive lay (keyTree leaf lay) (keyLeaf leaf lay) := ⟨leaf, hland, rfl, rfl⟩
  rcases inside_subtree_treeFold_witness f pk.parameter lay (keyTree leaf lay) seed (keyLeaf leaf lay)
      (signaturePath signature lay) value hkept hfold' with hopen | hmatch
  · have hcanonical : evalWithAnswerFn f (otsLeaf pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
        (verificationMessage f pk message signature j) (signature.layers lay).counter
        (signature.layers lay).chainValues : OracleComp HashSpec (Option Digest)) =
        some (Wots.canonicalLeaf f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
          (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed)) :=
      hvalue.trans (congrArg some (hopen.1.trans (canonical_wots_leaf f pk.parameter seed _ _ _)))
    obtain ⟨candidate, hencode⟩ : ∃ candidate, evalWithAnswerFn f
        (encode pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
          (verificationMessage f pk message signature j) (signature.layers lay).counter :
          OracleComp HashSpec (Option Encoding)) = some candidate := by
      cases henc : evalWithAnswerFn f
          (encode pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
            (verificationMessage f pk message signature j) (signature.layers lay).counter :
            OracleComp HashSpec (Option Encoding)) with
      | none =>
          simp only [otsLeaf, evalWithAnswerFn_bind, henc, evalWithAnswerFn_pure,
            reduceCtorEq] at hcanonical
      | some candidate => exact ⟨candidate, rfl⟩
    rcases ReferenceChoice.otsLeaf_classification f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
        (canonicalMessage f pk.parameter seed leaf lay)
        (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed)
        (verificationMessage f pk message signature j)
        (by unfold verificationMessage walkMessage; cases j <;> simp [rootPayload, bytesLE_length])
        (signature.layers lay).counter
        (signature.layers lay).chainValues candidate (trace f pk message signature)
        hencode hrunLeaf hcanonical with
      ⟨counter, hselected, hmsg, hcounter, hvalues⟩ | hencoding | hleafMatch | hchain
    · refine Or.inl ⟨⟨counter, ?_, hcounter, funext hvalues, ?_⟩, hmsg⟩
      · simp only [chosenCounter, ← hleafdef, hselected, Option.map_some]
      · funext level
        have hp := hopen.2 level.val level.isLt
        simpa only [signaturePath, canonicalTreePath, dite_eq_left level.isLt] using hp
    · exact Or.inr (Or.inr (Or.inl hencoding))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hleafMatch)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hchain)))
  · exact Or.inr (Or.inl ⟨⟨leaf, hland, rfl⟩, value, hvalue, hrunFold',
      Or.inl ⟨keyLeaf leaf lay, hactive, hmatch⟩⟩)

/-- The walk down the layers: under the hypothesis of `layer_step`, the layers up to `j` are canonical
and the FORS key is recovered, or some layer up to `j` has a tree hit or a WOTS exception. -/
theorem walk_classification (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true)
    (hland : Landed (index f pk message signature)) :
    ∀ j, j < numLayers →
      walkFold f pk.parameter (index f pk message signature) signature
          (verificationFors f pk message signature) j =
        evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
          (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest) →
      ((∀ j', j' ≤ j → ChosenLayer f pk seed message signature (layerUp j')) ∧
          verificationFors f pk message signature = canonicalFors f pk.parameter seed
            (index f pk message signature)) ∨
        (∃ j', j' ≤ j ∧ TreeHit f pk seed message signature j') ∨
        (∃ j', j' ≤ j ∧ WotsException f pk seed message signature (layerUp j')) := by
  intro j
  induction j with
  | zero =>
      intro hj hfold
      rcases layer_step f pk seed message signature hverified hland 0 hj hfold with
        ⟨hchosen, hmsg⟩ | htree | hwots
      · left
        refine ⟨fun j' hj' => by rw [Nat.le_zero.mp hj']; exact hchosen, ?_⟩
        rw [canonicalMessage_bottom] at hmsg
        exact bytesLE_injective hmsg
      · exact Or.inr (Or.inl ⟨0, le_rfl, htree⟩)
      · exact Or.inr (Or.inr ⟨0, le_rfl, hwots⟩)
  | succ j ih =>
      intro hj hfold
      rcases layer_step f pk seed message signature hverified hland (j + 1) hj hfold with
        ⟨hchosen, hmsg⟩ | htree | hwots
      · rw [canonicalMessage_succ f pk.parameter seed _ j hj] at hmsg
        have hbelow : walkFold f pk.parameter (index f pk message signature) signature
            (verificationFors f pk message signature) j =
            evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
              (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest) := by
          have h : rootPayload (walkFold f pk.parameter (index f pk message signature) signature
              (verificationFors f pk message signature) j) = _ := hmsg
          exact bytesLE_injective h
        rcases ih (by omega) hbelow with ⟨hall, hfors⟩ | ⟨j', hj', htree⟩ | ⟨j', hj', hwots⟩
        · refine Or.inl ⟨fun j' hj' => ?_, hfors⟩
          rcases Nat.lt_or_ge j' (j + 1) with hlt | hge
          · exact hall j' (by omega)
          · rw [show j' = j + 1 by omega]; exact hchosen
        · exact Or.inr (Or.inl ⟨j', by omega, htree⟩)
        · exact Or.inr (Or.inr ⟨j', by omega, hwots⟩)
      · exact Or.inr (Or.inl ⟨j + 1, le_rfl, htree⟩)
      · exact Or.inr (Or.inr ⟨j + 1, le_rfl, hwots⟩)

/-- An accepted signature has a recovered opening, a tree hit, or a WOTS exception. -/
theorem accepted_recovered_classification (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (seed : MasterSeed) (message : Message) (signature : Signature) (hb : 0 < keptHeight topLayer)
    (hroot : pk.root = evalWithAnswerFn f
      (Seeded.treeRoot pk.parameter topLayer rootTree seed : OracleComp HashSpec Digest))
    (hverified : evalWithAnswerFn f
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true) :
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay = some (counter lay)) ∧
      RecoveredOpening f pk seed message signature counter) ∨
    (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
    (Landed (index f pk message signature) ∧
      ∃ lay, WotsException f pk seed message signature lay) := by
  obtain ⟨hpk, hlayers⟩ := verified_layers f pk message signature hverified
  have hidx : verificationIndex f pk message signature = index f pk message signature := rfl
  simp only [hidx] at hlayers hpk
  set leaf := index f pk message signature with hleafdef
  have htop : layerUp (numLayers - 1) = topLayer := layerUp_top
  have hd : numLayers - 1 < numLayers := Nat.sub_lt numLayers_pos Nat.one_pos
  have hfoldTop : walkFold f pk.parameter leaf signature (verificationFors f pk message signature)
      (numLayers - 1) = evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp (numLayers - 1))
        (keyTree leaf (layerUp (numLayers - 1))) seed : OracleComp HashSpec Digest) := by
    rw [htop]
    simp only [keyTree, Completeness.treeIndexAt_top, ← hroot]
    exact hpk
  by_cases hland : Landed leaf
  · rcases walk_classification f pk seed message signature hverified hland (numLayers - 1) hd hfoldTop with
      ⟨hall, hfors⟩ | ⟨j, hj, htree⟩ | ⟨j, hj, hwots⟩
    · have hchosen : ∀ lay, ChosenLayer f pk seed message signature lay := by
        intro lay
        have hlay : layerUp (numLayers - 1 - lay.val) = lay := by
          apply Fin.ext; simp only [layerUp]; have := lay.isLt; omega
        rw [← hlay]
        exact hall _ (by omega)
      choose counter hcounter hcanon using hchosen
      exact Or.inl ⟨counter, hcounter, hland, hcanon, hfors⟩
    · exact Or.inr (Or.inl ⟨j, by omega, htree⟩)
    · exact Or.inr (Or.inr ⟨hland, layerUp j, hwots⟩)
  · obtain ⟨⟨value, hvalue⟩, -, hrunFold⟩ := hlayers (numLayers - 1) hd
    obtain ⟨landed, hlanded⟩ := exists_landed
    rw [htop] at hvalue hrunFold
    have hfold' : evalWithAnswerFn f (treeFold pk.parameter topLayer rootTree (keyLeaf leaf topLayer)
        (signaturePath signature topLayer) (layerHeight topLayer) value : OracleComp HashSpec Digest) =
        evalWithAnswerFn f (Seeded.treeRoot pk.parameter topLayer rootTree seed :
          OracleComp HashSpec Digest) := by
      rw [← hroot, ← hpk]
      unfold walkFold
      rw [htop]
      change _ = layerFold f pk.parameter leaf signature topLayer
        ((layerLeaf f pk.parameter leaf signature topLayer
          (verificationMessage f pk message signature (numLayers - 1))).getD 0)
      rw [hvalue, Option.getD_some]
      unfold layerFold
      rw [Completeness.treeIndexAt_top]
    have hrunFold' : ContainsRun f (trace f pk message signature)
        (treeFold pk.parameter topLayer rootTree (keyLeaf leaf topLayer) (signaturePath signature topLayer)
          (layerHeight topLayer) value) := by
      have h := hrunFold
      rw [hvalue, Option.getD_some, Completeness.treeIndexAt_top] at h
      exact h
    have houtside : ¬Kept topLayer (keyLeaf leaf topLayer) :=
      fun h => hland (Completeness.landed_of_kept_top leaf h)
    have hhit : TreeHit f pk seed message signature (numLayers - 1) := by
      unfold TreeHit
      simp only [keyTree, keyLeaf]
      rw [htop, Completeness.treeIndexAt_top]
      refine ⟨treeActive_rootTree, value, hvalue, hrunFold', ?_⟩
      rcases outside_witness_address f pk.parameter seed (keyLeaf leaf topLayer)
          (leafIndexAt landed topLayer) (signaturePath signature topLayer) value hb
          (Completeness.kept_leafIndexAt landed hlanded topLayer) houtside
          (Completeness.leafIndexAt_lt leaf topLayer) (Completeness.leafIndexAt_lt landed topLayer)
          hfold' with hmatch | hsurrogate
      · exact Or.inl ⟨leafIndexAt landed topLayer,
          ⟨landed, hlanded, by rw [Completeness.treeIndexAt_top], rfl⟩, hmatch⟩
      · exact Or.inr ⟨rfl, hsurrogate⟩
    exact Or.inr (Or.inl ⟨numLayers - 1, hd, hhit⟩)

/-- An accepted signature has a canonical opening, a tree hit, or a WOTS or FORS exception. -/
theorem accepted_full_classification (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (seed : MasterSeed) (message : Message) (signature : Signature) (hb : 0 < keptHeight topLayer)
    (hroot : pk.root = evalWithAnswerFn f
      (Seeded.treeRoot pk.parameter topLayer rootTree seed : OracleComp HashSpec Digest))
    (hverified : evalWithAnswerFn f
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true) :
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay = some (counter lay)) ∧
      CanonicalOpening f pk seed message signature counter
        (chosenWord f pk.parameter seed (index f pk message signature))) ∨
    (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
    (Landed (index f pk message signature) ∧
      ((∃ lay, WotsException f pk seed message signature lay) ∨ ForsException f pk seed message signature)) := by
  rcases accepted_recovered_classification f pk seed message signature hb hroot hverified with
    ⟨counter, hcounter, hland, hlayers, hfors⟩ | htree | ⟨hland, hwots⟩
  · rcases Fors.recover_classification f pk.parameter (index f pk message signature) seed
        (digestLeaves (verificationDigest f pk message signature)) signature.fors
        hfors with hforsOpening | hforsException
    · exact Or.inl ⟨counter, hcounter, hland, hlayers, hforsOpening⟩
    · refine Or.inr (Or.inr ⟨hland, Or.inr ⟨hforsException, ?_⟩⟩)
      obtain ⟨input, canonicalInput, hinput, hne, hout⟩ :=
        Fors.Exception.queried_output_match f pk.parameter (index f pk message signature) seed
          (digestLeaves (verificationDigest f pk message signature)) signature.fors
          hforsException
      exact ⟨input, canonicalInput, verification_fors_run f pk message signature input hinput, hne, hout⟩
  · exact Or.inr (Or.inl htree)
  · exact Or.inr (Or.inr ⟨hland, Or.inl hwots⟩)

end leanSphincs.Security.SignatureWitness

namespace leanSphincs.Security.HiddenBridge

variable [Params] [ShakeTable]

open Concrete Completeness _root_.leanSphincs.Security.Graph GraphCorrectness TargetAssignment

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-- The one-time key whose encoding tweak has the fields `fields`, if there is one. -/
noncomputable def encodingAt (fields : TweakFields) : Option OtsKey :=
  if h : ∃ key : OtsKey, fields = hashDomainFields (.encoding key.1 key.2.1 key.2.2) then
    some h.choose else none

end leanSphincs.Security.HiddenBridge
