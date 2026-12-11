module

public import Quantum.CoinSchedule

@[expose] public section

/-!
# The consumers of the disclosed positions

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The signer's answer at a
landing is read off the coins of the positions the landing discloses
(`answerSignature_coinSeeded_eq_of_agreeOn`, `Quantum/CoinSchedule.lean`); the disclosure
schedule programs structural slots, whose labels carry the coins of their payload positions.
This file closes the gap: **every position a landing discloses is a payload position of a slot
public at the landing** (`exists_public_consumer`), so that once the public inputs are covered
the answer agrees.

* **The computable positions along a signature** (`known_chain_end`, `known_path_node`,
  `known_spine_node`, `known_fors_path`): from the opened chain values the chain ends, from the
  ends the one-time leaf, from the leaf and the siblings the path up to the kept top, from it and
  the surrogates the spine, and from a FORS secret and the siblings the FORS path.
* **The consumers** (`exists_public_consumer_layer`, `exists_public_consumer_fors`,
  `exists_public_consumer`): an opened chain value is the payload of the next chain slot or of
  the leaf slot, a path sibling of the parent node slot, a surrogate of the spine slot above it,
  a FORS secret of its leaf slot, a FORS sibling of the parent FORS node slot; each is public at
  the disclosed positions, and its payload coins contain the position's coins.
* **The answer under coverage** (`agreeOn_positionCoins_of_covered`,
  `answerSignature_coinSeeded_eq_of_covered`, `signAnswerOf_coinData_eq_of_covered`): once the
  label of every public input's head block at the positions the answer discloses is disclosed,
  the ideal data's answer is the same under the two coins.

**Status.** Deterministic bookkeeping about the ideal data; the agreement of the game's runs and
the lazy sampling of the coins are later parts, and no security theorem is proved here.
-/

open OracleComp OracleSpec Finset
open leanSphincs.Concrete (treeIndexAt leafIndexAt digestIndex digestLeaves)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-- The exclusive or with `1` flips the last bit. -/
theorem xor_one_eq (m : ℕ) :
    (m % 2 = 0 ∧ Nat.xor m 1 = m + 1) ∨ (m % 2 = 1 ∧ Nat.xor m 1 = m - 1) := by
  rcases Nat.even_or_odd m with h | h
  · exact Or.inl ⟨Nat.even_iff.1 h, Nat.xor_one_of_even h⟩
  · exact Or.inr ⟨Nat.odd_iff.1 h, Nat.xor_one_of_odd h⟩

theorem div_pow_succ (value z : ℕ) : value / 2 ^ (z + 1) = value / 2 ^ z / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-! ## The computable positions along a signature -/

section known

variable {D : Set ValuePosition}

/-- From an opened chain value the chain values after it are computable. -/
theorem known_chain_add (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (hin : tree.val < 2 ^ treeBits lay ∧ Kept lay leaf) {step : ℕ}
    (h : Known D (chainPosition lay tree leaf chain step)) :
    ∀ k, step + k ≤ chainLength - 1 → Known D (chainPosition lay tree leaf chain (step + k))
  | 0, _ => h
  | k + 1, hk => by
    have hprev := known_chain_add lay tree leaf chain hin h k (by omega)
    exact Known.chain lay tree leaf chain ⟨step + k, by omega⟩ hin hprev

/-- From an opened chain value the chain end is computable. -/
theorem known_chain_end (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (hin : tree.val < 2 ^ treeBits lay ∧ Kept lay leaf) {step : ℕ} (hstep : step < chainLength)
    (h : Known D (chainPosition lay tree leaf chain step)) :
    Known D (chainPosition lay tree leaf chain (chainLength - 1)) := by
  have := known_chain_add lay tree leaf chain hin h (chainLength - 1 - step) (by omega)
  rwa [Nat.add_sub_of_le (by omega : step ≤ chainLength - 1)] at this

/-- **From the one-time leaf and the siblings on its path, the path up to the kept top is
computable.** -/
theorem known_path_node (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (htree : tree.val < 2 ^ treeBits lay) (hleaf : leaf.val < 2 ^ keptHeight lay)
    (h0 : Known D (treePosition lay tree 0 leaf.val))
    (hsib : ∀ z < keptHeight lay,
      Known D (treePosition lay tree z (Nat.xor (leaf.val / 2 ^ z) 1))) :
    ∀ z, z ≤ keptHeight lay → Known D (treePosition lay tree z (leaf.val / 2 ^ z))
  | 0, _ => by rwa [pow_zero, Nat.div_one]
  | z + 1, hz => by
    have hpath := known_path_node lay tree leaf htree hleaf h0 hsib z (by omega)
    have hsibz := hsib z (by omega)
    have hin : InTable (.hash (.node lay tree (z + 1) (leaf.val / 2 ^ (z + 1)))) :=
      ⟨htree, Nat.succ_pos z, le_trans hz (Completeness.keptHeight_le lay),
        fun _ ↦ div_pow_lt hleaf, fun h ↦ absurd hz (Nat.not_le.2 h)⟩
    refine Known.nodeKept lay tree (z + 1) (leaf.val / 2 ^ (z + 1)) hin hz ?_ ?_
    · rw [Nat.add_sub_cancel, div_pow_succ]
      rcases xor_one_eq (leaf.val / 2 ^ z) with ⟨hpar, hxor⟩ | ⟨hpar, hxor⟩
      · rw [show 2 * (leaf.val / 2 ^ z / 2) = leaf.val / 2 ^ z by omega]
        exact hpath
      · rw [show 2 * (leaf.val / 2 ^ z / 2) = Nat.xor (leaf.val / 2 ^ z) 1 by omega]
        exact hsibz
    · rw [Nat.add_sub_cancel, div_pow_succ]
      rcases xor_one_eq (leaf.val / 2 ^ z) with ⟨hpar, hxor⟩ | ⟨hpar, hxor⟩
      · rw [show 2 * (leaf.val / 2 ^ z / 2) + 1 = Nat.xor (leaf.val / 2 ^ z) 1 by omega]
        exact hsibz
      · rw [show 2 * (leaf.val / 2 ^ z / 2) + 1 = leaf.val / 2 ^ z by omega]
        exact hpath

/-- **From the kept top and the surrogates, the spine is computable.** -/
theorem known_spine_node (lay : Layer) (tree : TreeIndex) (htree : tree.val < 2 ^ treeBits lay)
    (hkept : Known D (treePosition lay tree (keptHeight lay) 0))
    (hsur : ∀ z, keptHeight lay ≤ z → z < layerHeight lay → Known D (surrogatePosition z)) :
    ∀ steps, keptHeight lay + steps ≤ layerHeight lay →
      Known D (treePosition lay tree (keptHeight lay + steps) 0)
  | 0, _ => hkept
  | steps + 1, hs => by
    have hprev := known_spine_node lay tree htree hkept hsur steps (by omega)
    have hin : InTable (.hash (.node lay tree (keptHeight lay + steps + 1) 0)) :=
      ⟨htree, Nat.succ_pos _, by omega, fun h ↦ absurd h (by omega), fun _ ↦ rfl⟩
    exact Known.nodeSpine lay tree (keptHeight lay + steps + 1) 0 hin (by omega)
      (by rw [Nat.add_sub_cancel]; exact hprev)
      (by rw [Nat.add_sub_cancel]; exact hsur _ (by omega) (by omega))

/-- **From a FORS secret and the siblings on its path, the FORS path is computable.** -/
theorem known_fors_path (index : Index) (κ : FTree) (leaf : FLeaf) (hland : Landed index)
    (hsecret : Known D (.forsSecret index κ leaf))
    (hsib : ∀ z < forsHeight,
      Known D (forsPosition index κ z (Nat.xor (leaf.val / 2 ^ z) 1))) :
    ∀ z, z ≤ forsHeight → Known D (forsPosition index κ z (leaf.val / 2 ^ z))
  | 0, _ => by
    rw [pow_zero, Nat.div_one]
    exact Known.forsLeaf index κ leaf hland hsecret
  | z + 1, hz => by
    have hpath := known_fors_path index κ leaf hland hsecret hsib z (by omega)
    have hsibz := hsib z (by omega)
    have hnode : leaf.val / 2 ^ (z + 1) < 2 ^ forsHeight :=
      lt_of_lt_of_le (div_pow_lt leaf.isLt) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have hin : InTable (.hash (.forsNode index κ ⟨z, by omega⟩ ⟨leaf.val / 2 ^ (z + 1), hnode⟩)) :=
      ⟨hland, div_pow_lt leaf.isLt⟩
    refine Known.forsNode index κ ⟨z, by omega⟩ ⟨leaf.val / 2 ^ (z + 1), hnode⟩ hin ?_ ?_
    · show Known D (forsPosition index κ z (2 * (leaf.val / 2 ^ (z + 1))))
      rw [div_pow_succ]
      rcases xor_one_eq (leaf.val / 2 ^ z) with ⟨hpar, hxor⟩ | ⟨hpar, hxor⟩
      · rw [show 2 * (leaf.val / 2 ^ z / 2) = leaf.val / 2 ^ z by omega]
        exact hpath
      · rw [show 2 * (leaf.val / 2 ^ z / 2) = Nat.xor (leaf.val / 2 ^ z) 1 by omega]
        exact hsibz
    · show Known D (forsPosition index κ z (2 * (leaf.val / 2 ^ (z + 1)) + 1))
      rw [div_pow_succ]
      rcases xor_one_eq (leaf.val / 2 ^ z) with ⟨hpar, hxor⟩ | ⟨hpar, hxor⟩
      · rw [show 2 * (leaf.val / 2 ^ z / 2) + 1 = Nat.xor (leaf.val / 2 ^ z) 1 by omega]
        exact hsibz
      · rw [show 2 * (leaf.val / 2 ^ z / 2) + 1 = leaf.val / 2 ^ z by omega]
        exact hpath

end known

/-! ## The consumers -/

section consumers

variable {D : Set ValuePosition}

/-- **A position a layer's signature discloses is a payload position of a slot public at the
disclosed positions**, with its coins among the slot's payload coins. -/
theorem exists_public_consumer_layer (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) (digits : Encoding)
    (hD : layerDisclosed lay tree leaf digits ⊆ D) {p : ValuePosition}
    (hp : p ∈ layerDisclosed lay tree leaf digits) :
    ∃ domain : HashDomain, (.hash domain : Slot) ∈ Public D ∧
      positionCoins p ⊆ payloadCoins domain := by
  have hleaf : leaf.val < 2 ^ keptHeight lay := SeededHashes.lt_of_kept lay hkept
  have hin : tree.val < 2 ^ treeBits lay ∧ Kept lay leaf := ⟨htree, hkept⟩
  have hdisc : ∀ q ∈ layerDisclosed lay tree leaf digits, Known D q :=
    fun q hq ↦ Known.disclosed q (hD hq)
  have hdigit : ∀ chain, Known D (chainPosition lay tree leaf chain (digits chain).val) :=
    fun chain ↦ hdisc _ (Or.inl ⟨chain, rfl⟩)
  have hends : ∀ chain, Known D (chainPosition lay tree leaf chain (chainLength - 1)) :=
    fun chain ↦ known_chain_end lay tree leaf chain hin (digits chain).isLt (hdigit chain)
  have hleafK : Known D (treePosition lay tree 0 leaf.val) := Known.leaf lay tree leaf hin hends
  have hsib : ∀ z < keptHeight lay,
      Known D (treePosition lay tree z (Nat.xor (leaf.val / 2 ^ z) 1)) :=
    fun z hz ↦ hdisc _ (Or.inr ⟨⟨z, lt_of_lt_of_le hz (Completeness.keptHeight_le lay)⟩,
      (ite_eq_left hz).symm⟩)
  have hpath := known_path_node lay tree leaf htree hleaf hleafK hsib
  have hsur : ∀ z, keptHeight lay ≤ z → z < layerHeight lay → Known D (surrogatePosition z) :=
    fun z hz1 hz2 ↦ hdisc _ (Or.inr ⟨⟨z, hz2⟩, (ite_eq_right (Nat.not_lt.2 hz1)).symm⟩)
  have htop : Known D (treePosition lay tree (keptHeight lay) 0) := by
    have := hpath (keptHeight lay) le_rfl
    rwa [Nat.div_eq_of_lt hleaf] at this
  have hspine := known_spine_node lay tree htree htop hsur
  rcases hp with ⟨chain, h⟩ | ⟨z, h⟩
  · subst h
    by_cases hd : (digits chain).val < chainLength - 1
    · refine ⟨.chain lay tree leaf chain ⟨(digits chain).val, hd⟩, ⟨hin, hdigit chain⟩, ?_⟩
      simp only [payloadCoins]
      exact subset_rfl
    · have hd' : (digits chain).val = chainLength - 1 := by
        have := (digits chain).isLt
        omega
      refine ⟨.leaf lay tree leaf, ⟨hin, hends⟩, ?_⟩
      simp only [payloadCoins]
      rw [hd']
      exact Finset.subset_biUnion_of_mem
        (fun chain ↦ positionCoins (chainPosition lay tree leaf chain (chainLength - 1)))
        (mem_univ chain)
  · subst h
    by_cases hz : z.val < keptHeight lay
    · rw [ite_eq_left hz]
      have hz1 : z.val + 1 ≤ keptHeight lay := hz
      refine ⟨.node lay tree (z.val + 1) (leaf.val / 2 ^ (z.val + 1)),
        ⟨⟨htree, Nat.succ_pos _, le_trans hz1 (Completeness.keptHeight_le lay),
          fun _ ↦ div_pow_lt hleaf, fun h ↦ absurd h (by omega)⟩, ?_⟩, ?_⟩
      · show PayloadIn (Known D) _
        simp only [PayloadIn, hz1, ite_true, Nat.add_sub_cancel, div_pow_succ]
        rcases xor_one_eq (leaf.val / 2 ^ z.val) with ⟨hpar, hxor⟩ | ⟨hpar, hxor⟩
        · rw [show 2 * (leaf.val / 2 ^ z.val / 2) = leaf.val / 2 ^ z.val by omega,
            show leaf.val / 2 ^ z.val + 1 = Nat.xor (leaf.val / 2 ^ z.val) 1 by omega]
          exact ⟨hpath z.val hz.le, hsib z.val hz⟩
        · have h1 : 2 * (leaf.val / 2 ^ z.val / 2) + 1 = leaf.val / 2 ^ z.val := by omega
          have h2 : 2 * (leaf.val / 2 ^ z.val / 2) = Nat.xor (leaf.val / 2 ^ z.val) 1 := by omega
          rw [h1, h2]
          exact ⟨hsib z.val hz, hpath z.val hz.le⟩
      · simp only [payloadCoins, hz1, ite_true, Nat.add_sub_cancel, div_pow_succ]
        rcases xor_one_eq (leaf.val / 2 ^ z.val) with ⟨hpar, hxor⟩ | ⟨hpar, hxor⟩
        · rw [show 2 * (leaf.val / 2 ^ z.val / 2) = leaf.val / 2 ^ z.val by omega,
            show leaf.val / 2 ^ z.val + 1 = Nat.xor (leaf.val / 2 ^ z.val) 1 by omega]
          exact Finset.subset_union_right
        · rw [show 2 * (leaf.val / 2 ^ z.val / 2) = Nat.xor (leaf.val / 2 ^ z.val) 1 by omega]
          exact Finset.subset_union_left
    · rw [ite_eq_right hz]
      have hzk : keptHeight lay ≤ z.val := Nat.not_lt.1 hz
      have hnot : ¬ z.val + 1 ≤ keptHeight lay := by omega
      refine ⟨.node lay tree (z.val + 1) 0,
        ⟨⟨htree, Nat.succ_pos _, z.isLt, fun h ↦ absurd h hnot, fun _ ↦ rfl⟩, ?_⟩, ?_⟩
      · show PayloadIn (Known D) _
        simp only [PayloadIn, hnot, ite_false, Nat.add_sub_cancel]
        refine ⟨?_, hsur z.val hzk z.isLt⟩
        have := hspine (z.val - keptHeight lay) (by omega)
        rwa [Nat.add_sub_of_le hzk] at this
      · simp only [payloadCoins, hnot, ite_false, Nat.add_sub_cancel]
        exact Finset.subset_union_right

/-- **A position a FORS opening discloses is a payload position of a slot public at the disclosed
positions**, with its coins among the slot's payload coins. -/
theorem exists_public_consumer_fors (index : Index) (hland : Landed index) (κ : FTree)
    (leaf : FLeaf) (hsecret : (.forsSecret index κ leaf : ValuePosition) ∈ D)
    (hsib : ∀ z : Fin forsHeight,
      forsPosition index κ z.val (Nat.xor (leaf.val / 2 ^ z.val) 1) ∈ D)
    {p : ValuePosition} (hp : p = .forsSecret index κ leaf ∨
      ∃ z : Fin forsHeight, p = forsPosition index κ z.val (Nat.xor (leaf.val / 2 ^ z.val) 1)) :
    ∃ domain : HashDomain, (.hash domain : Slot) ∈ Public D ∧
      positionCoins p ⊆ payloadCoins domain := by
  have hpath := known_fors_path index κ leaf hland (Known.disclosed _ hsecret)
    fun z hz ↦ Known.disclosed _ (hsib ⟨z, hz⟩)
  rcases hp with h | ⟨z, h⟩
  · subst h
    refine ⟨.forsLeaf index κ leaf, ⟨hland, Known.disclosed _ hsecret⟩, ?_⟩
    simp only [payloadCoins]
    exact subset_rfl
  · subst h
    have hnode : leaf.val / 2 ^ (z.val + 1) < 2 ^ forsHeight :=
      lt_of_lt_of_le (div_pow_lt leaf.isLt) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    refine ⟨.forsNode index κ z ⟨leaf.val / 2 ^ (z.val + 1), hnode⟩,
      ⟨⟨hland, div_pow_lt leaf.isLt⟩, ?_⟩, ?_⟩
    · show PayloadIn (Known D) _
      simp only [PayloadIn, div_pow_succ]
      rcases xor_one_eq (leaf.val / 2 ^ z.val) with ⟨hpar, hxor⟩ | ⟨hpar, hxor⟩
      · rw [show 2 * (leaf.val / 2 ^ z.val / 2) = leaf.val / 2 ^ z.val by omega,
          show leaf.val / 2 ^ z.val + 1 = Nat.xor (leaf.val / 2 ^ z.val) 1 by omega]
        exact ⟨hpath z.val z.isLt.le, Known.disclosed _ (hsib z)⟩
      · have h1 : 2 * (leaf.val / 2 ^ z.val / 2) + 1 = leaf.val / 2 ^ z.val := by omega
        have h2 : 2 * (leaf.val / 2 ^ z.val / 2) = Nat.xor (leaf.val / 2 ^ z.val) 1 := by omega
        rw [h1, h2]
        exact ⟨Known.disclosed _ (hsib z), hpath z.val z.isLt.le⟩
    · simp only [payloadCoins, div_pow_succ]
      rcases xor_one_eq (leaf.val / 2 ^ z.val) with ⟨hpar, hxor⟩ | ⟨hpar, hxor⟩
      · rw [show 2 * (leaf.val / 2 ^ z.val / 2) = leaf.val / 2 ^ z.val by omega,
          show leaf.val / 2 ^ z.val + 1 = Nat.xor (leaf.val / 2 ^ z.val) 1 by omega]
        exact Finset.subset_union_right
      · rw [show 2 * (leaf.val / 2 ^ z.val / 2) = Nat.xor (leaf.val / 2 ^ z.val) 1 by omega]
        exact Finset.subset_union_left

/-- **Every position a landing discloses is a payload position of a slot public at the landing's
positions**, with its coins among the slot's payload coins. -/
theorem exists_public_consumer (L : SeededHashes) {index : Index} (hland : Landed index)
    (leaves : FTree → FLeaf) (hlayers : ∀ lay, (L.layerSelect index lay).isSome)
    {p : ValuePosition} (hp : p ∈ disclosedAt L index leaves) :
    ∃ domain : HashDomain, (.hash domain : Slot) ∈ Public (disclosedAt L index leaves) ∧
      positionCoins p ⊆ payloadCoins domain := by
  have hp' := hp
  unfold disclosedAt at hp'
  rw [dite_eq_left hlayers] at hp'
  rcases hp' with ⟨κ, h⟩ | h
  · exact exists_public_consumer_fors index hland κ (leaves κ)
      (L.mem_disclosedAt_of_mem_forsDisclosed hlayers ⟨κ, Or.inl rfl⟩)
      (fun z ↦ L.mem_disclosedAt_of_mem_forsDisclosed hlayers ⟨κ, Or.inr ⟨z, rfl⟩⟩) h
  · obtain ⟨lay, h⟩ := Set.mem_iUnion.1 h
    obtain ⟨selected, hsel⟩ := Option.isSome_iff_exists.1 (hlayers lay)
    simp only [hsel, Option.get_some] at h
    exact exists_public_consumer_layer lay (treeIndexAt_lt_of_landed hland lay)
      (Completeness.kept_leafIndexAt index hland lay) selected.2
      (fun q hq ↦ L.mem_disclosedAt_of_mem_layerDisclosed hlayers leaves lay hsel hq) h

end consumers

/-! ## The answer under coverage -/

section covered

variable (seed : MasterSeed) {coins coins' : Coins} {disclosed : Finset CoinName}
  (hagree : AgreeOn disclosed coins coins')
include hagree

/-- **The coins of a disclosed position agree once the public inputs at a superset of the
landing's positions are covered.** -/
theorem agreeOn_positionCoins_of_covered {index : Index} (hland : Landed index)
    (leaves : FTree → FLeaf)
    (hlayers : ∀ lay, ((coinSeeded seed coins).layerSelect index lay).isSome)
    {D' : Set ValuePosition} (hsub : disclosedAt (coinSeeded seed coins) index leaves ⊆ D')
    (hcov : InputsCovered (coinSeeded seed coins) D' disclosed) {p : ValuePosition}
    (hp : p ∈ disclosedAt (coinSeeded seed coins) index leaves) :
    AgreeOn (positionCoins p) coins coins' := by
  obtain ⟨domain, hpub, hcoins⟩ :=
    exists_public_consumer (coinSeeded seed coins) hland leaves hlayers hp
  have hpub' : (.hash domain : Slot) ∈ Public D' := public_mono hsub hpub
  have hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := fun lay tree leaf h ↦ by
    subst h
    exact hpub'.1
  have hinput : (coinSeeded seed coins).PublicInput D'
      (slotInput (coinSeeded seed coins).parameter (coinSeeded seed coins).valueAt
        (.hash domain)) :=
    Or.inl ⟨.hash domain, hpub', (coinSeeded seed coins).honestInput_of_inTable hpub'.1⟩
  have hlabel := hcov _ hinput
  refine hagree.mono (hcoins.trans ((payloadCoins_subset_slotLabel domain _).trans
    ((slotLabel_subset_cellLabel_headBlock (coinSeeded seed coins).parameter domain
      (length_slotPayloadFrom _ hd)).trans hlabel)))

/-- **The answer at a landing agrees once the public inputs at a superset of its positions are
covered.** -/
theorem answerSignature_coinSeeded_eq_of_covered (randomness : Randomness) {index : Index}
    (hland : Landed index) (leaves : FTree → FLeaf) {D' : Set ValuePosition}
    (hsub : pathPositions index ∪ disclosedAt (coinSeeded seed coins) index leaves ⊆ D')
    (hcov : InputsCovered (coinSeeded seed coins) D' disclosed) :
    (coinSeeded seed coins).answerSignature randomness index leaves =
      (coinSeeded seed coins').answerSignature randomness index leaves := by
  refine answerSignature_coinSeeded_eq_of_agreeOn seed randomness hland leaves
    (agreeOn_pathCoins_of_covered seed hcov hagree hland fun p hp ↦ hsub (Or.inl hp)) ?_
  intro p hp
  by_cases hlayers : ∀ lay, ((coinSeeded seed coins).layerSelect index lay).isSome
  · exact agreeOn_positionCoins_of_covered seed hagree hland leaves hlayers
      (fun q hq ↦ hsub (Or.inr hq)) hcov hp
  · unfold disclosedAt at hp
    rw [dite_eq_right hlayers] at hp
    exact hp.elim

omit hagree in
/-- The positions the ideal data's answer discloses contain the key messages of the path. -/
theorem pathPositions_subset_disclosedOf_coinData (π : Equiv.Perm SpongeState)
    (digest : Randomness × MessageDigest) :
    pathPositions (digestIndex digest.2) ⊆
      disclosedOf (coinSeeded seed coins) (signAnswerOf (coinData π seed coins) (some digest)) := by
  rw [signAnswerOf_coinData]
  exact fun p hp ↦ Or.inl hp

omit hagree in
/-- The positions the ideal data's answer at a landed digest discloses contain the landing's. -/
theorem disclosedAt_subset_disclosedOf_coinData (π : Equiv.Perm SpongeState)
    (digest : Randomness × MessageDigest) (hland : Landed (digestIndex digest.2)) :
    disclosedAt (coinSeeded seed coins) (digestIndex digest.2) (digestLeaves digest.2) ⊆
      disclosedOf (coinSeeded seed coins) (signAnswerOf (coinData π seed coins) (some digest)) := by
  rw [signAnswerOf_coinData, ite_eq_left hland]
  simp only [disclosedOf]
  by_cases hlayers : ∀ lay, ((coinSeeded seed coins).layerSelect (digestIndex digest.2) lay).isSome
  · have hsome : ((coinSeeded seed coins).answerSignature digest.1 (digestIndex digest.2)
        (digestLeaves digest.2)).isSome := by
      unfold SeededHashes.answerSignature
      rw [dite_eq_left fun lay ↦
        (SeededHashes.layerSignature_isSome_iff _ _ lay).2 (hlayers lay)]
      rfl
    rw [ite_eq_left ⟨hsome, hland⟩]
    exact fun p hp ↦ Or.inr hp
  · intro p hp
    unfold disclosedAt at hp
    rw [dite_eq_right hlayers] at hp
    exact hp.elim

omit hagree in
/-- The positions the ideal data's answer discloses are the same under coins agreeing on a
cover of them. -/
theorem signAnswerOf_coinData_eq_of_covered (π : Equiv.Perm SpongeState)
    (hagree : AgreeOn disclosed coins coins') (digest : Randomness × MessageDigest)
    {D' : Set ValuePosition}
    (hsub : disclosedOf (coinSeeded seed coins)
      (signAnswerOf (coinData π seed coins) (some digest)) ⊆ D')
    (hcov : InputsCovered (coinSeeded seed coins) D' disclosed) :
    signAnswerOf (coinData π seed coins) (some digest) =
      signAnswerOf (coinData π seed coins') (some digest) := by
  rw [signAnswerOf_coinData, signAnswerOf_coinData]
  by_cases hland : Landed (digestIndex digest.2)
  · rw [ite_eq_left hland, ite_eq_left hland]
    refine congrArg (fun sig ↦ (sig, some digest.2))
      (answerSignature_coinSeeded_eq_of_covered seed hagree digest.1 hland (digestLeaves digest.2)
        ?_ hcov)
    exact Set.union_subset
      ((pathPositions_subset_disclosedOf_coinData seed π digest).trans hsub)
      ((disclosedAt_subset_disclosedOf_coinData seed π digest hland).trans hsub)
  · rw [ite_eq_right hland, ite_eq_right hland]

end covered

end leanSphincs.Quantum
