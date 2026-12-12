module

public import Quantum.PositionOwner
public import Quantum.CoinConsumers

@[expose] public section

/-!
# The structure of the disclosed positions

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
The disclosed positions of a transcript (`disclosedLog`, `Quantum/HardwiredGame.lean`) are the
root, the key messages on the path of every answered landing, and, for the signed landings,
the FORS openings and the layer signatures. This file relates the computable positions
(`Known`, `Quantum/HonestDisclosure.lean`) to this structure:

* **a computable chain position has a disclosed position of its chain below it**
  (`exists_mem_of_known_chain`), **a computable tree position a disclosed position of its
  tree** (`exists_mem_of_known_tree`), **a computable FORS position a disclosed position of
  its FORS tree** (`exists_mem_of_known_fors`), **a computable FORS key is disclosed or has a
  disclosed position of a FORS tree of its instance** (`of_known_forsKey`);
* **a disclosed chain position comes with the whole layer signature of its key**
  (`exists_digits_of_chain_mem_disclosedLog`), **a disclosed FORS position with the whole
  FORS opening of its instance** (`exists_leaves_of_fors_mem_disclosedLog`), **a disclosed tree
  position below the top layer with the key messages of a path through its tree**
  (`exists_index_of_tree_mem_disclosedLog`);
* hence **a slot of the table whose payload is not computable has its first payload position
  not computable** (`not_known_firstPayload`): for a one-time leaf, the end of chain `0`
  (`not_known_chainEnd_zero`), for a FORS roots compression, the root of tree `0`
  (`not_known_forsRoot_zero`); and **a computable key message is disclosed**
  (`mem_disclosedLog_of_known_keyMessagePosition`).

The first payload positions are those the head block of the slot's input carries whole, so the
head cell of a slot that is not public is keyed by a position that is not computable.

Status: no security theorem is proved here.
-/

open Finset
open leanSphincs.Concrete (leafOfNat childTree rootTree treeIndexAt leafIndexAt digestIndex
  digestLeaves)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The tree and the FORS tree of a position -/

/-- The layer and tree of a chain or tree position. -/
def treeOf : ValuePosition → Option (Layer × TreeIndex)
  | .chain lay tree .. => some (lay, tree)
  | .tree lay tree .. => some (lay, tree)
  | _ => none

/-- The instance and tree of a FORS secret or node. -/
def forsOf : ValuePosition → Option (Index × FTree)
  | .forsSecret index κ _ => some (index, κ)
  | .forsTree index κ .. => some (index, κ)
  | _ => none

theorem treeOf_chainPosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (step : ℕ) :
    treeOf (chainPosition lay tree leaf chain step) = some (lay, tree) :=
  rfl

theorem treeOf_treePosition (lay : Layer) (tree : TreeIndex) (level node : ℕ) :
    treeOf (treePosition lay tree level node) = some (lay, tree) :=
  rfl

theorem forsOf_forsPosition (index : Index) (κ : FTree) (height node : ℕ) :
    forsOf (forsPosition index κ height node) = some (index, κ) :=
  rfl

theorem treeOf_rootPosition : treeOf rootPosition = some (topLayer, rootTree) :=
  rfl

/-! ## Computable positions come from disclosed positions of their tree -/

/-- **A computable chain position has a disclosed position of its chain at or below it.** -/
theorem exists_mem_of_known_chain {D : Set ValuePosition} {p : ValuePosition} (h : Known D p) :
    ∀ lay tree leaf chain (step : Fin chainLength), p = .chain lay tree leaf chain step →
      ∃ step' : Fin chainLength, step'.val ≤ step.val ∧ .chain lay tree leaf chain step' ∈ D := by
  induction h with
  | disclosed p hp =>
    rintro lay tree leaf chain step rfl
    exact ⟨step, le_rfl, hp⟩
  | chain lay tree leaf chain step hs _ ih =>
    rintro lay' tree' leaf' chain' step' heq
    simp only [chainPosition, ValuePosition.chain.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, hstep⟩ := heq
    obtain ⟨step'', hle, hmem⟩ := ih lay tree leaf chain _ rfl
    refine ⟨step'', ?_, hmem⟩
    have h1 := step.isLt
    have h2 : (step.val + 1) % chainLength = step.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h3 : step.val % chainLength = step.val := Nat.mod_eq_of_lt (by omega)
    rw [← hstep]
    simp only [h2, h3] at hle ⊢
    omega
  | leaf lay tree leaf hs _ _ => rintro _ _ _ _ _ h; cases h
  | nodeKept lay tree level nodeIdx hs hlevel _ _ _ _ => rintro _ _ _ _ _ h; cases h
  | nodeSpine lay tree level nodeIdx hs hlevel _ _ _ _ => rintro _ _ _ _ _ h; cases h
  | forsLeaf index κ leaf hs _ _ => rintro _ _ _ _ _ h; cases h
  | forsNode index κ level node hs _ _ _ _ => rintro _ _ _ _ _ h; cases h
  | forsRoots index hs _ _ => rintro _ _ _ _ _ h; cases h

/-- **A computable position of a tree has a disclosed position of the tree.** -/
theorem exists_mem_of_known_tree {D : Set ValuePosition} {p : ValuePosition} (h : Known D p) :
    ∀ lay tree, treeOf p = some (lay, tree) → ∃ p' ∈ D, treeOf p' = some (lay, tree) := by
  induction h with
  | disclosed p hp => exact fun lay tree hp' ↦ ⟨p, hp, hp'⟩
  | chain lay tree leaf chain step hs _ ih =>
    intro lay' tree' heq
    exact ih lay' tree' heq
  | leaf lay tree leaf hs _ ih =>
    intro lay' tree' heq
    exact ih ⟨0, numChains_pos⟩ lay' tree' heq
  | nodeKept lay tree level nodeIdx hs hlevel _ _ ih _ =>
    intro lay' tree' heq
    exact ih lay' tree' heq
  | nodeSpine lay tree level nodeIdx hs hlevel _ _ ih _ =>
    intro lay' tree' heq
    exact ih lay' tree' heq
  | forsLeaf index κ leaf hs _ _ => intro _ _ h; cases h
  | forsNode index κ level node hs _ _ _ _ => intro _ _ h; cases h
  | forsRoots index hs _ _ => intro _ _ h; cases h

/-- **A computable position of a FORS tree has a disclosed position of the FORS tree.** -/
theorem exists_mem_of_known_fors {D : Set ValuePosition} {p : ValuePosition} (h : Known D p) :
    ∀ index κ, forsOf p = some (index, κ) → ∃ p' ∈ D, forsOf p' = some (index, κ) := by
  induction h with
  | disclosed p hp => exact fun index κ hp' ↦ ⟨p, hp, hp'⟩
  | chain lay tree leaf chain step hs _ _ => intro _ _ h; cases h
  | leaf lay tree leaf hs _ _ => intro _ _ h; cases h
  | nodeKept lay tree level nodeIdx hs hlevel _ _ _ _ => intro _ _ h; cases h
  | nodeSpine lay tree level nodeIdx hs hlevel _ _ _ _ => intro _ _ h; cases h
  | forsLeaf index κ leaf hs _ ih =>
    intro index' κ' heq
    exact ih index' κ' heq
  | forsNode index κ level node hs _ _ ih _ =>
    intro index' κ' heq
    exact ih index' κ' heq
  | forsRoots index hs _ _ => intro _ _ h; cases h

/-- **A computable FORS key is disclosed or has a disclosed position of a FORS tree of its
instance.** -/
theorem of_known_forsKey {D : Set ValuePosition} {index : Index} (h : Known D (.forsKey index)) :
    ValuePosition.forsKey index ∈ D ∨ ∃ p' ∈ D, ∃ κ, forsOf p' = some (index, κ) := by
  rcases known_iff.1 h with hmem | ⟨s, hs, hout, hpayload⟩
  · exact Or.inl hmem
  · right
    cases s with
    | hash domain =>
      cases domain with
      | forsRoots index' =>
        simp only [slotOutput, ValuePosition.forsKey.injEq] at hout
        subst hout
        obtain ⟨p', hp', hfors⟩ :=
          exists_mem_of_known_fors (hpayload ⟨0, Params.forsTrees_pos⟩) index' _ rfl
        exact ⟨p', hp', _, hfors⟩
      | chain => simp [slotOutput, chainPosition] at hout
      | leaf => simp [slotOutput, treePosition] at hout
      | node => simp [slotOutput, treePosition] at hout
      | encoding => exact hs.elim
      | forsLeaf => simp [slotOutput, forsPosition] at hout
      | forsNode => simp [slotOutput, forsPosition] at hout
    | keygen => exact hs.elim
    | randomizer => exact hs.elim
    | digest => exact hs.elim

/-! ## The disclosed positions of a transcript -/

section transcript

variable (L : SeededHashes) (log : SigningLog Message SigningAnswer)

/-- A disclosed position other than the root is on the path of an answered landing or in the
disclosure of a signed one. -/
theorem of_mem_disclosedLog {p : ValuePosition} (hp : p ∈ disclosedLog L log) :
    p = rootPosition ∨ ∃ index : Index, pathPositions index ⊆ disclosedLog L log ∧
      (p ∈ pathPositions index ∨ ∃ leaves, disclosedAt L index leaves ⊆ disclosedLog L log ∧
        p ∈ disclosedAt L index leaves) := by
  rcases hp with hp | hp
  · exact Or.inl hp
  · right
    simp only [Set.mem_iUnion, exists_prop] at hp
    obtain ⟨⟨message, sig, digest⟩, hentry, hp⟩ := hp
    have hsub : disclosedOf L (sig, digest) ⊆ disclosedLog L log := fun q hq ↦
      Or.inr (by
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨⟨message, sig, digest⟩, hentry, hq⟩)
    cases digest with
    | none => exact hp.elim
    | some digest =>
      refine ⟨digestIndex digest, fun q hq ↦ hsub (Or.inl hq), ?_⟩
      simp only [disclosedOf] at hp
      rcases hp with hp | hp
      · exact Or.inl hp
      · right
        split_ifs at hp with hsig
        · exact ⟨digestLeaves digest, fun q hq ↦ hsub (Or.inr (by rw [ite_eq_left hsig]; exact hq)),
            hp⟩
        · exact hp.elim

/-- The key messages of a path are tree positions below the top layer or FORS keys. -/
theorem treeOf_of_mem_pathPositions {index : Index} {p : ValuePosition}
    (hp : p ∈ pathPositions index) {lay : Layer} {tree : TreeIndex}
    (htree : treeOf p = some (lay, tree)) : tree = treeIndexAt index lay := by
  obtain ⟨lay', hp⟩ := hp
  subst hp
  unfold keyMessagePosition at htree
  split_ifs at htree with hbelow
  · simp only [treeOf_treePosition, Option.some.injEq, Prod.mk.injEq] at htree
    obtain ⟨rfl, rfl⟩ := htree
    exact Completeness.childTree_path_above index lay' hbelow
  · cases htree

/-- A FORS opening holds no chain or tree position. -/
theorem treeOf_of_mem_forsDisclosed {index : Index} {leaves : FTree → FLeaf} {p : ValuePosition}
    (hp : p ∈ forsDisclosed index leaves) : treeOf p = none := by
  obtain ⟨κ, hp | ⟨z, hp⟩⟩ := hp <;> subst hp <;> rfl

/-- A chain or tree position of a layer signature is in the signing key's tree. -/
theorem treeOf_of_mem_layerDisclosed {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    {digits : Encoding} {p : ValuePosition} (hp : p ∈ layerDisclosed lay tree leaf digits)
    {lay' : Layer} {tree' : TreeIndex} (htree : treeOf p = some (lay', tree')) :
    lay' = lay ∧ tree' = tree := by
  rcases hp with ⟨chain, hp⟩ | ⟨z, hp⟩
  · subst hp
    simp only [treeOf_chainPosition, Option.some.injEq, Prod.mk.injEq] at htree
    exact ⟨htree.1.symm, htree.2.symm⟩
  · subst hp
    split_ifs at htree
    · simp only [treeOf_treePosition, Option.some.injEq, Prod.mk.injEq] at htree
      exact ⟨htree.1.symm, htree.2.symm⟩
    · cases htree

/-- A chain or tree position disclosed at a landing is in a tree on the landing's path. -/
theorem treeOf_of_mem_disclosedAt {index : Index} {leaves : FTree → FLeaf} {p : ValuePosition}
    (hp : p ∈ disclosedAt L index leaves) {lay : Layer} {tree : TreeIndex}
    (htree : treeOf p = some (lay, tree)) : tree = treeIndexAt index lay := by
  unfold disclosedAt at hp
  split_ifs at hp with hlayers
  · rcases hp with hp | hp
    · rw [treeOf_of_mem_forsDisclosed hp] at htree
      cases htree
    · obtain ⟨lay', hp⟩ := Set.mem_iUnion.1 hp
      obtain ⟨rfl, rfl⟩ := treeOf_of_mem_layerDisclosed hp htree
      rfl
  · exact hp.elim

/-- **A disclosed tree position below the top layer is in a tree on the path of an answered
landing**, whose key messages are disclosed. -/
theorem exists_index_of_tree_mem_disclosedLog {p : ValuePosition} (hp : p ∈ disclosedLog L log)
    {lay : Layer} {tree : TreeIndex} (htree : treeOf p = some (lay, tree)) (hlay : lay ≠ topLayer) :
    ∃ index : Index, tree = treeIndexAt index lay ∧ pathPositions index ⊆ disclosedLog L log := by
  rcases of_mem_disclosedLog L log hp with rfl | ⟨index, hpath, hp | ⟨leaves, -, hp⟩⟩
  · rw [treeOf_rootPosition] at htree
    simp only [Option.some.injEq, Prod.mk.injEq] at htree
    exact absurd htree.1.symm hlay
  · exact ⟨index, treeOf_of_mem_pathPositions hp htree, hpath⟩
  · exact ⟨index, treeOf_of_mem_disclosedAt L hp htree, hpath⟩

/-- **A disclosed chain position comes with the whole layer signature of its key.** -/
theorem exists_digits_of_chain_mem_disclosedLog {lay : Layer} {tree : TreeIndex}
    {leaf : LeafIndex} {chain : ChainIndex} {step : Fin chainLength}
    (hp : ValuePosition.chain lay tree leaf chain step ∈ disclosedLog L log) :
    ∃ digits : Encoding, ∀ chain',
      chainPosition lay tree leaf chain' (digits chain').val ∈ disclosedLog L log := by
  rcases of_mem_disclosedLog L log hp with h | ⟨index, -, h | ⟨leaves, hsub, h⟩⟩
  · simp [rootPosition, treePosition] at h
  · obtain ⟨lay', h⟩ := h
    unfold keyMessagePosition at h
    split_ifs at h
    simp [treePosition] at h
  · unfold disclosedAt at h
    split_ifs at h with hlayers
    · rcases h with ⟨κ, h | ⟨z, h⟩⟩ | h
      · cases h
      · simp [forsPosition] at h
      · obtain ⟨lay', h⟩ := Set.mem_iUnion.1 h
        rcases h with ⟨chain', h⟩ | ⟨z, h⟩
        · simp only [chainPosition, ValuePosition.chain.injEq] at h
          obtain ⟨rfl, rfl, rfl, -, -⟩ := h
          refine ⟨((L.layerSelect index lay).get (hlayers lay)).2, fun chain'' ↦ hsub ?_⟩
          exact L.mem_disclosedAt_of_mem_layerDisclosed hlayers leaves lay
            (Option.eq_some_of_isSome (hlayers lay)) (Or.inl ⟨chain'', rfl⟩)
        · split_ifs at h <;> simp [treePosition, surrogatePosition] at h
    · exact h.elim

/-- **A disclosed FORS position comes with the whole FORS opening of its instance.** -/
theorem exists_leaves_of_fors_mem_disclosedLog {p : ValuePosition} (hp : p ∈ disclosedLog L log)
    {index : Index} {κ : FTree} (hfors : forsOf p = some (index, κ)) :
    ∃ leaves, forsDisclosed index leaves ⊆ disclosedLog L log := by
  rcases of_mem_disclosedLog L log hp with rfl | ⟨index', -, h | ⟨leaves, hsub, h⟩⟩
  · cases hfors
  · obtain ⟨lay', rfl⟩ := h
    unfold keyMessagePosition at hfors
    split_ifs at hfors <;> cases hfors
  · unfold disclosedAt at h
    split_ifs at h with hlayers
    · rcases h with ⟨κ', h | ⟨z, h⟩⟩ | h
      · subst h
        simp only [forsOf, Option.some.injEq, Prod.mk.injEq] at hfors
        obtain ⟨rfl, -⟩ := hfors
        exact ⟨leaves, fun q hq ↦ hsub (L.mem_disclosedAt_of_mem_forsDisclosed hlayers hq)⟩
      · subst h
        simp only [forsOf_forsPosition, Option.some.injEq, Prod.mk.injEq] at hfors
        obtain ⟨rfl, -⟩ := hfors
        exact ⟨leaves, fun q hq ↦ hsub (L.mem_disclosedAt_of_mem_forsDisclosed hlayers hq)⟩
      · obtain ⟨lay', h⟩ := Set.mem_iUnion.1 h
        rcases h with ⟨chain', rfl⟩ | ⟨z, rfl⟩
        · cases hfors
        · split_ifs at hfors <;> cases hfors
    · exact h.elim

/-! ## The walks -/

/-- **The end of a chain is computable from any disclosed position of the chain.** -/
theorem known_chainEnd_of_mem {D : Set ValuePosition} {lay : Layer} {tree : TreeIndex}
    {leaf : LeafIndex} (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf)
    (chain : ChainIndex) {step : Fin chainLength}
    (hmem : ValuePosition.chain lay tree leaf chain step ∈ D) :
    Known D (chainPosition lay tree leaf chain (chainLength - 1)) := by
  refine known_chain_end lay tree leaf chain ⟨htree, hkept⟩ step.isLt (.disclosed _ ?_)
  simp only [chainPosition, Nat.mod_eq_of_lt step.isLt]
  exact hmem

/-- **The root of a FORS tree is computable from the opening of a landed instance.** -/
theorem known_forsRoot_of_forsDisclosed {D : Set ValuePosition} {index : Index}
    (hland : Landed index) {leaves : FTree → FLeaf} (hsub : forsDisclosed index leaves ⊆ D)
    (κ : FTree) : Known D (forsPosition index κ forsHeight 0) := by
  have := known_fors_path index κ (leaves κ) hland (.disclosed _ (hsub ⟨κ, Or.inl rfl⟩))
    (fun z hz ↦ .disclosed _ (hsub ⟨κ, Or.inr ⟨⟨z, hz⟩, rfl⟩⟩)) forsHeight le_rfl
  rwa [Nat.div_eq_of_lt (leaves κ).isLt] at this

end transcript

/-! ## The first payload position of a slot that is not public -/

section notPublic

variable (L : SeededHashes) (log : SigningLog Message SigningAnswer)

/-- **The end of chain `0` of a one-time key whose leaf is not public is not computable.** -/
theorem not_known_chainEnd_zero {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    (hs : InTable (.hash (.leaf lay tree leaf)))
    (hnot : ¬ PayloadIn (Known (disclosedLog L log)) (.hash (.leaf lay tree leaf))) :
    ¬ Known (disclosedLog L log)
      (chainPosition lay tree leaf ⟨0, numChains_pos⟩ (chainLength - 1)) := by
  intro hknown
  apply hnot
  intro chain
  obtain ⟨step', -, hmem⟩ :=
    exists_mem_of_known_chain hknown lay tree leaf ⟨0, numChains_pos⟩ _ rfl
  obtain ⟨digits, hdigits⟩ := exists_digits_of_chain_mem_disclosedLog L log hmem
  exact known_chainEnd_of_mem hs.1 hs.2 chain (hdigits chain)

/-- **The root of FORS tree `0` of an instance whose roots compression is not public is not
computable.** -/
theorem not_known_forsRoot_zero {index : Index} (hs : InTable (.hash (.forsRoots index)))
    (hnot : ¬ PayloadIn (Known (disclosedLog L log)) (.hash (.forsRoots index))) :
    ¬ Known (disclosedLog L log) (forsPosition index ⟨0, Params.forsTrees_pos⟩ forsHeight 0) := by
  intro hknown
  apply hnot
  intro κ
  obtain ⟨p', hp', hfors⟩ := exists_mem_of_known_fors hknown index _ rfl
  obtain ⟨leaves, hsub⟩ := exists_leaves_of_fors_mem_disclosedLog L log hp' hfors
  exact known_forsRoot_of_forsDisclosed hs hsub κ

/-- **A computable key message of a key below the top layer's tree is disclosed.** -/
theorem mem_disclosedLog_of_known_keyMessagePosition (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (h : Known (disclosedLog L log) (keyMessagePosition lay tree leaf)) :
    keyMessagePosition lay tree leaf ∈ disclosedLog L log := by
  unfold keyMessagePosition at h ⊢
  split_ifs at h ⊢ with hbelow
  · obtain ⟨p', hp', htree⟩ := exists_mem_of_known_tree h ⟨lay.val + 1, hbelow⟩ _ rfl
    obtain ⟨index, hindex, hpath⟩ := exists_index_of_tree_mem_disclosedLog L log hp' htree
      (fun h ↦ by simp [topLayer, Fin.ext_iff] at h)
    have := hpath ⟨lay, rfl⟩
    unfold keyMessagePosition at this
    rw [dite_eq_left hbelow, Completeness.childTree_path_above index lay hbelow, ← hindex] at this
    exact this
  · rcases of_known_forsKey h with hmem | ⟨p', hp', κ, hfors⟩
    · exact hmem
    · obtain ⟨leaves, hsub⟩ := exists_leaves_of_fors_mem_disclosedLog L log hp' hfors
      rcases of_mem_disclosedLog L log hp' with rfl | ⟨index, hpath, hp | ⟨leaves', -, hp⟩⟩
      · cases hfors
      · obtain ⟨lay', rfl⟩ := hp
        unfold keyMessagePosition at hfors
        split_ifs at hfors <;> cases hfors
      · have hindex : index = childTree lay tree leaf := by
          unfold disclosedAt at hp
          split_ifs at hp with hlayers
          · rcases hp with ⟨κ', hp | ⟨z, hp⟩⟩ | hp
            · subst hp
              simp only [forsOf, Option.some.injEq, Prod.mk.injEq] at hfors
              exact hfors.1
            · subst hp
              simp only [forsOf_forsPosition, Option.some.injEq, Prod.mk.injEq] at hfors
              exact hfors.1
            · obtain ⟨lay', hp⟩ := Set.mem_iUnion.1 hp
              rcases hp with ⟨chain', rfl⟩ | ⟨z, rfl⟩
              · cases hfors
              · split_ifs at hfors <;> cases hfors
          · exact hp.elim
        have hbottom : lay = bottomLayer := by
          apply Fin.ext
          have := lay.isLt
          simp only [bottomLayer]
          omega
        subst hbottom
        have := hpath ⟨bottomLayer, rfl⟩
        unfold keyMessagePosition at this
        rw [dite_eq_right (by simp [bottomLayer]; omega), Completeness.childTree_path_bottom,
          hindex] at this
        exact this

end notPublic

end leanSphincs.Quantum

end
