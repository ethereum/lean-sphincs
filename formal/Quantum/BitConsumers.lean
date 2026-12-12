module

public import Quantum.BitSchedule
public import Quantum.CoinConsumers

@[expose] public section

/-!
# The consumers of the disclosed positions, bit by bit

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
`Quantum/CoinConsumers.lean` finds, for every position a landing discloses, a slot public at
the disclosed positions whose payload coins contain the position's coins. This file finds the
same slot with the position's bits among the slot's payload bits (`Quantum/BitLabel.lean`):
`exists_public_consumer_bits`, through `exists_public_consumer_layer_bits` and
`exists_public_consumer_fors_bits`. Then, under coins agreeing on a bit cover of the public
inputs, the bits of every disclosed position agree (`agreeBits_positionBits_of_coveredBits`),
and so do the answer at a landing (`answerSignature_coinSeeded_eq_of_coveredBits`) and the
ideal data's answer (`signAnswerOf_coinData_eq_of_coveredBits`).

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec Finset
open leanSphincs.Concrete (treeIndexAt leafIndexAt digestIndex digestLeaves)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

section consumers

variable {D : Set ValuePosition}

/-- **A position a layer's signature discloses is a payload position of a slot public at the
disclosed positions**, with its bits among the slot's payload bits. -/
theorem exists_public_consumer_layer_bits (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) (digits : Encoding)
    (hD : layerDisclosed lay tree leaf digits ⊆ D) {p : ValuePosition}
    (hp : p ∈ layerDisclosed lay tree leaf digits) :
    ∃ domain : HashDomain, (.hash domain : Slot) ∈ Public D ∧
      positionBits p ⊆ payloadBits domain := by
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
      simp only [payloadBits]
      exact subset_rfl
    · have hd' : (digits chain).val = chainLength - 1 := by
        have := (digits chain).isLt
        omega
      refine ⟨.leaf lay tree leaf, ⟨hin, hends⟩, ?_⟩
      simp only [payloadBits]
      rw [hd']
      exact Finset.subset_biUnion_of_mem
        (fun chain ↦ positionBits (chainPosition lay tree leaf chain (chainLength - 1)))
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
      · simp only [payloadBits, hz1, ite_true, Nat.add_sub_cancel, div_pow_succ]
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
      · simp only [payloadBits, hnot, ite_false, Nat.add_sub_cancel]
        exact Finset.subset_union_right

/-- **A position a FORS opening discloses is a payload position of a slot public at the disclosed
positions**, with its bits among the slot's payload bits. -/
theorem exists_public_consumer_fors_bits (index : Index) (hland : Landed index) (κ : FTree)
    (leaf : FLeaf) (hsecret : (.forsSecret index κ leaf : ValuePosition) ∈ D)
    (hsib : ∀ z : Fin forsHeight,
      forsPosition index κ z.val (Nat.xor (leaf.val / 2 ^ z.val) 1) ∈ D)
    {p : ValuePosition} (hp : p = .forsSecret index κ leaf ∨
      ∃ z : Fin forsHeight, p = forsPosition index κ z.val (Nat.xor (leaf.val / 2 ^ z.val) 1)) :
    ∃ domain : HashDomain, (.hash domain : Slot) ∈ Public D ∧
      positionBits p ⊆ payloadBits domain := by
  have hpath := known_fors_path index κ leaf hland (Known.disclosed _ hsecret)
    fun z hz ↦ Known.disclosed _ (hsib ⟨z, hz⟩)
  rcases hp with h | ⟨z, h⟩
  · subst h
    refine ⟨.forsLeaf index κ leaf, ⟨hland, Known.disclosed _ hsecret⟩, ?_⟩
    simp only [payloadBits]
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
    · simp only [payloadBits, div_pow_succ]
      rcases xor_one_eq (leaf.val / 2 ^ z.val) with ⟨hpar, hxor⟩ | ⟨hpar, hxor⟩
      · rw [show 2 * (leaf.val / 2 ^ z.val / 2) = leaf.val / 2 ^ z.val by omega,
          show leaf.val / 2 ^ z.val + 1 = Nat.xor (leaf.val / 2 ^ z.val) 1 by omega]
        exact Finset.subset_union_right
      · rw [show 2 * (leaf.val / 2 ^ z.val / 2) = Nat.xor (leaf.val / 2 ^ z.val) 1 by omega]
        exact Finset.subset_union_left

/-- **Every position a landing discloses is a payload position of a slot public at the landing's
positions**, with its bits among the slot's payload bits. -/
theorem exists_public_consumer_bits (L : SeededHashes) {index : Index} (hland : Landed index)
    (leaves : FTree → FLeaf) (hlayers : ∀ lay, (L.layerSelect index lay).isSome)
    {p : ValuePosition} (hp : p ∈ disclosedAt L index leaves) :
    ∃ domain : HashDomain, (.hash domain : Slot) ∈ Public (disclosedAt L index leaves) ∧
      positionBits p ⊆ payloadBits domain := by
  have hp' := hp
  unfold disclosedAt at hp'
  rw [dite_eq_left hlayers] at hp'
  rcases hp' with ⟨κ, h⟩ | h
  · exact exists_public_consumer_fors_bits index hland κ (leaves κ)
      (L.mem_disclosedAt_of_mem_forsDisclosed hlayers ⟨κ, Or.inl rfl⟩)
      (fun z ↦ L.mem_disclosedAt_of_mem_forsDisclosed hlayers ⟨κ, Or.inr ⟨z, rfl⟩⟩) h
  · obtain ⟨lay, h⟩ := Set.mem_iUnion.1 h
    obtain ⟨selected, hsel⟩ := Option.isSome_iff_exists.1 (hlayers lay)
    simp only [hsel, Option.get_some] at h
    exact exists_public_consumer_layer_bits lay (treeIndexAt_lt_of_landed hland lay)
      (Completeness.kept_leafIndexAt index hland lay) selected.2
      (fun q hq ↦ L.mem_disclosedAt_of_mem_layerDisclosed hlayers leaves lay hsel hq) h

end consumers

/-! ## The answer under a bit cover -/

section covered

variable (seed : MasterSeed) {coins coins' : Coins} {disclosed : Finset BitSlot}
  (hagree : AgreeBits disclosed coins coins')
include hagree

/-- **The bits of a disclosed position agree once the public inputs at a superset of the
landing's positions are covered.** -/
theorem agreeBits_positionBits_of_coveredBits {index : Index} (hland : Landed index)
    (leaves : FTree → FLeaf)
    (hlayers : ∀ lay, ((coinSeeded seed coins).layerSelect index lay).isSome)
    {D' : Set ValuePosition} (hsub : disclosedAt (coinSeeded seed coins) index leaves ⊆ D')
    (hcov : InputsCoveredBits (coinSeeded seed coins) D' disclosed) {p : ValuePosition}
    (hp : p ∈ disclosedAt (coinSeeded seed coins) index leaves) :
    AgreeBits (positionBits p) coins coins' := by
  obtain ⟨domain, hpub, hbits⟩ :=
    exists_public_consumer_bits (coinSeeded seed coins) hland leaves hlayers hp
  have hpub' : (.hash domain : Slot) ∈ Public D' := public_mono hsub hpub
  have hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := fun lay tree leaf h ↦ by
    subst h
    exact hpub'.1
  have hinput : (coinSeeded seed coins).PublicInput D'
      (slotInput (coinSeeded seed coins).parameter (coinSeeded seed coins).valueAt
        (.hash domain)) :=
    Or.inl ⟨.hash domain, hpub', (coinSeeded seed coins).honestInput_of_inTable hpub'.1⟩
  have hlabel := hcov _ hinput
  exact hagree.mono (hbits.trans ((payloadBits_subset_slotBits domain _).trans
    ((slotBits_subset_cellBits_headBlock (coinSeeded seed coins).parameter
      (SeededHashes.inRange_of_inTable hpub'.1) (length_slotPayloadFrom _ hd)).trans hlabel)))

/-- **The answer at a landing agrees once the public inputs at a superset of its positions are
covered.** -/
theorem answerSignature_coinSeeded_eq_of_coveredBits (randomness : Randomness) {index : Index}
    (hland : Landed index) (leaves : FTree → FLeaf) {D' : Set ValuePosition}
    (hsub : pathPositions index ∪ disclosedAt (coinSeeded seed coins) index leaves ⊆ D')
    (hcov : InputsCoveredBits (coinSeeded seed coins) D' disclosed) :
    (coinSeeded seed coins).answerSignature randomness index leaves =
      (coinSeeded seed coins').answerSignature randomness index leaves := by
  refine answerSignature_coinSeeded_eq_of_agreeBits seed randomness hland leaves
    (agreeOn_pathCoins_of_coveredBits seed hcov hagree hland fun p hp ↦ hsub (Or.inl hp)) ?_
  intro p hp
  by_cases hlayers : ∀ lay, ((coinSeeded seed coins).layerSelect index lay).isSome
  · exact agreeBits_positionBits_of_coveredBits seed hagree hland leaves hlayers
      (fun q hq ↦ hsub (Or.inr hq)) hcov hp
  · unfold disclosedAt at hp
    rw [dite_eq_right hlayers] at hp
    exact hp.elim

omit hagree in
/-- The positions the ideal data's answer discloses are the same under coins agreeing on a bit
cover of them. -/
theorem signAnswerOf_coinData_eq_of_coveredBits (π : Equiv.Perm SpongeState)
    (hagree : AgreeBits disclosed coins coins') (digest : Randomness × MessageDigest)
    {D' : Set ValuePosition}
    (hsub : disclosedOf (coinSeeded seed coins)
      (signAnswerOf (coinData π seed coins) (some digest)) ⊆ D')
    (hcov : InputsCoveredBits (coinSeeded seed coins) D' disclosed) :
    signAnswerOf (coinData π seed coins) (some digest) =
      signAnswerOf (coinData π seed coins') (some digest) := by
  rw [signAnswerOf_coinData, signAnswerOf_coinData]
  by_cases hland : Landed (digestIndex digest.2)
  · rw [ite_eq_left hland, ite_eq_left hland]
    refine congrArg (fun sig ↦ (sig, some digest.2))
      (answerSignature_coinSeeded_eq_of_coveredBits seed hagree digest.1 hland
        (digestLeaves digest.2) ?_ hcov)
    exact Set.union_subset
      ((pathPositions_subset_disclosedOf_coinData seed π digest).trans hsub)
      ((disclosedAt_subset_disclosedOf_coinData seed π digest hland).trans hsub)
  · rw [ite_eq_right hland, ite_eq_right hland]

end covered

end leanSphincs.Quantum

end
