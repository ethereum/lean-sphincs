module

public import Quantum.SignerCalls
public import Quantum.HonestDisclosure

@[expose] public section

/-!
# The honest calls cover the structural slots

Slice S7 of `quantum-security/qrpm-design.md` (§3.4). The disclosure batches of the hardwired
game (`Quantum/HardwiredGame.lean`) program the cells of the honest inputs that a signature
makes public, and the lazy sampling of the coins (§3.4) asks that a batch be a list determined by
the disclosed positions and the coins they disclose, in an order along which every input's
position in the batch is determined by the coins disclosed before it. So the batch is defined
structurally, from the positions (`Quantum/StructuralBatch.lean`), and this file supplies the
fact the game's accounting needs of it: **every structural slot of the table and every trial of
the counter search of every reachable key is a Keccak-256 call of the honest calls**
(`honestCallsOf`, `Quantum/SignerCalls.lean`), with its honest payload, at any answering `L`.

* **The trees.** A chain walk from position `0` queries the chain slot at every step it takes
  (`mem_queries_chainWalk`); a tree node computed from the one-time keys below it queries every
  chain slot and leaf slot below it (`mem_queries_treeNode_chain`, `mem_queries_treeNode_leaf`)
  and every node slot of the kept part below it (`mem_queries_treeNode_node`); the spine of the
  top tree queries its nodes (`mem_queries_spineNode`); the root of a tree of the kept subtree
  queries every structural slot of the tree (`mem_queries_treeRoot_chain`,
  `mem_queries_treeRoot_leaf`, `mem_queries_treeRoot_node`); the stored kept part of key
  generation makes the calls of the tree node (`queries_treeNodes`).
* **The FORS trees.** A FORS node queries every leaf slot and node slot below it
  (`mem_queries_forsNode_leaf`, `mem_queries_forsNode_node`), the FORS key of an instance its
  roots slot (`mem_queries_forsKey_roots`).
* **The trials.** `L.trialsFrom`, the number of counters a counter search tries, `L.trialCount`,
  for the search of a key at its message from counter `0`, `L.trialInput`, the encoding input
  of a key at a counter; the search queries every trial it makes (`mem_queries_otsSignFrom`).
* **The paths.** `exists_landed_path`: a reachable key (a kept leaf of a tree of the kept
  subtree) lies on the path of a landed index; the honest calls make the calls of every layer's
  signature at every landed index (`mem_queries_honestCallsOf_of_signLayer`), hence of the root
  of every tree of the kept subtree (`mem_queries_honestCallsOf_of_treeRoot`: key generation
  at the top layer, the message of the layer above elsewhere) and of the FORS key of every
  landed index (`mem_queries_honestCallsOf_of_forsKey`).
* **The coverage**: `mem_queries_honestCallsOf_of_inTable`, the honest input of every
  structural slot is a Keccak-256 query of the honest calls; `mem_queries_honestCallsOf_trial`,
  so is every trial of a reachable key.

**Status.** This file states no security bound; it is deterministic bookkeeping of the honest
party.
-/

open OracleComp OracleSpec
open leanSphincs.Concrete (leafPayload rootsPayload nodePayload treeIndexAt leafIndexAt childTree
  leafOfNat)

namespace leanSphincs.Quantum

variable [Params]

namespace SeededHashes

variable (L : SeededHashes)

/-! ## The primitives -/

/-- A tweakable hash queries its input. -/
theorem mem_queries_tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    .inl (tweakableHashInput parameter domain payload) ∈
      queries L.hashes (Concrete.tweakableHash parameter domain payload :
        OracleComp SchemeHashSpec Digest) := by
  simp only [Concrete.tweakableHash, queries_bind, queries_oracleHash, queries_pure,
    List.append_nil, List.mem_singleton]

/-- The stored kept part of a tree makes the calls of its node. -/
theorem queries_treeNodes (lay : Layer) (tree : TreeIndex) :
    ∀ level nodeIdx : ℕ,
      queries L.hashes (Seeded.treeNodes L.parameter lay tree L.seed level nodeIdx :
        OracleComp SchemeHashSpec _) =
      queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level nodeIdx :
        OracleComp SchemeHashSpec _)
  | 0, nodeIdx => by
    simp only [Seeded.treeNodes, Seeded.treeNode, queries_bind, queries_pure, List.append_nil]
  | level + 1, nodeIdx => by
    simp only [Seeded.treeNodes, Seeded.treeNode, queries_bind, queries_pure, List.append_nil,
      queries_treeNodes lay tree level]
    rw [show (simulateQ L.hashes (Seeded.treeNodes L.parameter lay tree L.seed level (2 * nodeIdx) :
        OracleComp SchemeHashSpec _)).run = L.treeValues lay tree level (2 * nodeIdx) from
      L.run_treeNodes lay tree level _,
      show (simulateQ L.hashes (Seeded.treeNodes L.parameter lay tree L.seed level
        (2 * nodeIdx + 1) : OracleComp SchemeHashSpec _)).run =
        L.treeValues lay tree level (2 * nodeIdx + 1) from L.run_treeNodes lay tree level _,
      show (simulateQ L.hashes (Seeded.treeNode L.parameter lay tree L.seed level (2 * nodeIdx) :
        OracleComp SchemeHashSpec _)).run = L.treeValue lay tree level (2 * nodeIdx) from
      L.run_treeNode lay tree level _,
      show (simulateQ L.hashes (Seeded.treeNode L.parameter lay tree L.seed level
        (2 * nodeIdx + 1) : OracleComp SchemeHashSpec _)).run =
        L.treeValue lay tree level (2 * nodeIdx + 1) from L.run_treeNode lay tree level _,
      treeValues_fst, treeValues_fst]

/-! ## The chains and leaves of a tree -/

/-- The chain walk from position `0` queries the chain slot at every step it takes, with its
honest payload. -/
theorem mem_queries_chainWalk (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) :
    ∀ (steps : ℕ) (step : ChainStep), step.val < steps →
      .inl (slotInput L.parameter L.valueAt (.hash (.chain lay tree leaf chain step))) ∈
        queries L.hashes (Concrete.chainWalk L.parameter lay tree leaf chain 0 steps
          (L.chainStart lay tree leaf chain) : OracleComp SchemeHashSpec Digest)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | steps + 1, ⟨step, hlt⟩, h => by
    simp only [Concrete.chainWalk, queries_bind, List.mem_append]
    rcases Nat.lt_or_ge step steps with hstep | hstep
    · exact Or.inl (mem_queries_chainWalk lay tree leaf chain steps ⟨step, hlt⟩ hstep)
    · right
      have h' : step < steps + 1 := h
      obtain rfl : step = steps := by omega
      rw [show (simulateQ L.hashes (Concrete.chainWalk L.parameter lay tree leaf chain 0 step
          (L.chainStart lay tree leaf chain) : OracleComp SchemeHashSpec Digest)).run =
        L.chainValue lay tree leaf chain step from L.run_chainWalk lay tree leaf chain 0 step _]
      rw [dite_eq_left (show 0 + step < chainLength - 1 by rwa [Nat.zero_add])]
      have h := L.mem_queries_tweakableHash L.parameter
        (.chain lay tree leaf chain ⟨0 + step, by rwa [Nat.zero_add]⟩)
        (bytesLE hashBytes (L.chainValue lay tree leaf chain step))
      simp only [slotInput, payload_chain]
      convert h using 4
      exact Fin.ext (Nat.zero_add step).symm

/-- A one-time public key queries every chain slot of its key. -/
theorem mem_queries_oneTimePublicKey (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (step : ChainStep) :
    .inl (slotInput L.parameter L.valueAt (.hash (.chain lay tree leaf chain step))) ∈
      queries L.hashes (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
        OracleComp SchemeHashSpec _) := by
  simp only [Seeded.oneTimePublicKey, queries_bind, List.mem_append]
  right
  rw [show (simulateQ L.hashes (Seeded.otsSecrets L.parameter lay tree leaf L.seed :
      OracleComp SchemeHashSpec _)).run = L.chainStart lay tree leaf from
    L.run_otsSecrets lay tree leaf]
  rw [mem_queries_sequenceFin_iff]
  exact ⟨chain, L.mem_queries_chainWalk lay tree leaf chain (chainLength - 1) step step.isLt⟩

/-- A tree node queries every chain slot of the keys below it. -/
theorem mem_queries_treeNode_chain (lay : Layer) (tree : TreeIndex) :
    ∀ (level nodeIdx j : ℕ), j < 2 ^ level → ∀ (chain : ChainIndex) (step : ChainStep),
      .inl (slotInput L.parameter L.valueAt
        (.hash (.chain lay tree (leafOfNat (nodeIdx * 2 ^ level + j)) chain step))) ∈
        queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level nodeIdx :
          OracleComp SchemeHashSpec _)
  | 0, nodeIdx, j, hj, chain, step => by
    obtain rfl : j = 0 := by simpa using hj
    simp only [Seeded.treeNode, queries_bind, List.mem_append, pow_zero, Nat.mul_one,
      Nat.add_zero]
    exact Or.inl (L.mem_queries_oneTimePublicKey lay tree _ chain step)
  | level + 1, nodeIdx, j, hj, chain, step => by
    simp only [Seeded.treeNode, queries_bind, List.mem_append]
    rcases Nat.lt_or_ge j (2 ^ level) with hlt | hge
    · left
      have h := mem_queries_treeNode_chain lay tree level (2 * nodeIdx) j hlt chain step
      rwa [show 2 * nodeIdx * 2 ^ level + j = nodeIdx * 2 ^ (level + 1) + j by ring] at h
    · right; left
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      have h := mem_queries_treeNode_chain lay tree level (2 * nodeIdx + 1) k
        (by rw [pow_succ] at hj; omega) chain step
      rwa [show (2 * nodeIdx + 1) * 2 ^ level + k = nodeIdx * 2 ^ (level + 1) + (2 ^ level + k)
        by ring] at h

/-- A tree node queries every leaf slot below it. -/
theorem mem_queries_treeNode_leaf (lay : Layer) (tree : TreeIndex) :
    ∀ (level nodeIdx j : ℕ), j < 2 ^ level →
      .inl (slotInput L.parameter L.valueAt
        (.hash (.leaf lay tree (leafOfNat (nodeIdx * 2 ^ level + j))))) ∈
        queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level nodeIdx :
          OracleComp SchemeHashSpec _)
  | 0, nodeIdx, j, hj => by
    obtain rfl : j = 0 := by simpa using hj
    simp only [Seeded.treeNode, queries_bind, List.mem_append, pow_zero, Nat.mul_one,
      Nat.add_zero]
    right
    rw [show (simulateQ L.hashes (Seeded.oneTimePublicKey L.parameter lay tree (leafOfNat nodeIdx)
        L.seed : OracleComp SchemeHashSpec _)).run = L.endpoints lay tree (leafOfNat nodeIdx) from
      L.run_oneTimePublicKey lay tree _]
    simp only [slotInput, payload_leaf, Concrete.leafHash]
    exact L.mem_queries_tweakableHash _ _ _
  | level + 1, nodeIdx, j, hj => by
    simp only [Seeded.treeNode, queries_bind, List.mem_append]
    rcases Nat.lt_or_ge j (2 ^ level) with hlt | hge
    · left
      have h := mem_queries_treeNode_leaf lay tree level (2 * nodeIdx) j hlt
      rwa [show 2 * nodeIdx * 2 ^ level + j = nodeIdx * 2 ^ (level + 1) + j by ring] at h
    · right; left
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      have h := mem_queries_treeNode_leaf lay tree level (2 * nodeIdx + 1) k
        (by rw [pow_succ] at hj; omega)
      rwa [show (2 * nodeIdx + 1) * 2 ^ level + k = nodeIdx * 2 ^ (level + 1) + (2 ^ level + k)
        by ring] at h

/-- A node of the kept part of a tree queries every node slot of the kept part below it, with
its honest payload. -/
theorem mem_queries_treeNode_node (lay : Layer) (tree : TreeIndex) :
    ∀ (level nodeIdx : ℕ), level ≤ keptHeight lay → nodeIdx < 2 ^ (keptHeight lay - level) →
      ∀ (z i : ℕ), z + 1 ≤ level → i / 2 ^ (level - (z + 1)) = nodeIdx →
        .inl (slotInput L.parameter L.valueAt (.hash (.node lay tree (z + 1) i))) ∈
          queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level nodeIdx :
            OracleComp SchemeHashSpec _)
  | 0, _, _, _, _, _, hz, _ => absurd hz (Nat.not_succ_le_zero _)
  | level + 1, nodeIdx, hlevel, hnode, z, i, hz, hi => by
    simp only [Seeded.treeNode, queries_bind, List.mem_append]
    rcases Nat.lt_or_ge z level with hlt | hge
    · have hpow : 2 ^ (level + 1 - (z + 1)) = 2 ^ (level - (z + 1)) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow, ← Nat.div_div_eq_div_mul] at hi
      have hbound : i / 2 ^ (level - (z + 1)) < 2 ^ (keptHeight lay - level) := by
        have h2 : 2 ^ (keptHeight lay - level) = 2 ^ (keptHeight lay - (level + 1)) * 2 := by
          rw [← pow_succ]
          congr 1
          omega
        rw [h2]
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).1 (by rw [hi]; exact hnode)
      obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (i / 2 ^ (level - (z + 1)))
      · rw [hk] at hi hbound
        have hk' : k = nodeIdx := by omega
        subst hk'
        left
        exact mem_queries_treeNode_node lay tree level (2 * k) (by omega) hbound z i (by omega) hk
      · rw [hk] at hi hbound
        have hk' : k = nodeIdx := by omega
        subst hk'
        right; left
        exact mem_queries_treeNode_node lay tree level (2 * k + 1) (by omega) hbound z i (by omega)
          hk
    · obtain rfl : z = level := by omega
      simp only [Nat.sub_self, pow_zero, Nat.div_one] at hi
      subst hi
      right; right
      rw [show (simulateQ L.hashes (Seeded.treeNode L.parameter lay tree L.seed z
          (2 * i) : OracleComp SchemeHashSpec _)).run =
        L.treeValue lay tree z (2 * i) from L.run_treeNode lay tree z _,
        show (simulateQ L.hashes (Seeded.treeNode L.parameter lay tree L.seed z
          (2 * i + 1) : OracleComp SchemeHashSpec _)).run =
        L.treeValue lay tree z (2 * i + 1) from L.run_treeNode lay tree z _]
      simp only [slotInput, L.payload_node_kept lay tree hlevel hnode]
      exact L.mem_queries_tweakableHash _ _ _

/-- The spine of the top tree queries its node slots, with their honest payloads. -/
theorem mem_queries_spineNode (tree : TreeIndex) :
    ∀ steps : ℕ, keptHeight topLayer + steps ≤ maxLayerHeight → ∀ s < steps,
      .inl (slotInput L.parameter L.valueAt
        (.hash (.node topLayer tree (keptHeight topLayer + s + 1) 0))) ∈
        queries L.hashes (Seeded.spineNode L.parameter topLayer tree (L.surrogates topLayer)
          (L.treeValue topLayer tree (keptHeight topLayer) 0) steps : OracleComp SchemeHashSpec _)
  | 0, _, _, hs => absurd hs (Nat.not_lt_zero _)
  | steps + 1, hsteps, s, hs => by
    simp only [Seeded.spineNode, queries_bind, List.mem_append]
    rcases Nat.lt_or_ge s steps with hlt | hge
    · exact Or.inl (mem_queries_spineNode tree steps (by omega) s hlt)
    · obtain rfl : s = steps := by omega
      right
      rw [show (simulateQ L.hashes (Seeded.spineNode L.parameter topLayer tree
          (L.surrogates topLayer) (L.treeValue topLayer tree (keptHeight topLayer) 0) s :
          OracleComp SchemeHashSpec _)).run = L.spineValue topLayer tree s from
        L.run_spineNode topLayer tree s]
      have hpayload := L.payload_node_spine topLayer tree (level := keptHeight topLayer + s)
        (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at hpayload
      simp only [slotInput, hpayload]
      exact L.mem_queries_tweakableHash _ _ _

/-! ## The root of a tree of the kept subtree -/

theorem mem_queries_treeRoot_of_treeNode (lay : Layer) (tree : TreeIndex)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed (keptHeight lay) 0 :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treeRoot, queries_bind, List.mem_append]
  exact Or.inr (Or.inl ht)

/-- The leaf of a kept leaf: `leafOfNat` of its value under node `0` of the kept height. -/
theorem leafOfNat_kept (lay : Layer) (leaf : LeafIndex) :
    leafOfNat (0 * 2 ^ keptHeight lay + leaf.val) = leaf := by
  rw [Nat.zero_mul, Nat.zero_add, leafOfNat_val]

theorem lt_of_kept (lay : Layer) {leaf : LeafIndex} (hkept : Kept lay leaf) :
    leaf.val < 2 ^ keptHeight lay :=
  (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 hkept

/-- The root of a tree queries every chain slot of its kept keys. -/
theorem mem_queries_treeRoot_chain (lay : Layer) (tree : TreeIndex) {leaf : LeafIndex}
    (hkept : Kept lay leaf) (chain : ChainIndex) (step : ChainStep) :
    .inl (slotInput L.parameter L.valueAt (.hash (.chain lay tree leaf chain step))) ∈
      queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
        OracleComp SchemeHashSpec _) := by
  refine L.mem_queries_treeRoot_of_treeNode lay tree ?_
  have h := L.mem_queries_treeNode_chain lay tree (keptHeight lay) 0 leaf.val
    (lt_of_kept lay hkept) chain step
  rwa [leafOfNat_kept lay leaf] at h

/-- The root of a tree queries every leaf slot of its kept keys. -/
theorem mem_queries_treeRoot_leaf (lay : Layer) (tree : TreeIndex) {leaf : LeafIndex}
    (hkept : Kept lay leaf) :
    .inl (slotInput L.parameter L.valueAt (.hash (.leaf lay tree leaf))) ∈
      queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
        OracleComp SchemeHashSpec _) := by
  refine L.mem_queries_treeRoot_of_treeNode lay tree ?_
  have h := L.mem_queries_treeNode_leaf lay tree (keptHeight lay) 0 leaf.val (lt_of_kept lay hkept)
  rwa [leafOfNat_kept lay leaf] at h

/-- The root of a tree queries every node slot of the tree. -/
theorem mem_queries_treeRoot_node (lay : Layer) (tree : TreeIndex) {level nodeIdx : ℕ}
    (hs : InTable (.hash (.node lay tree level nodeIdx))) :
    .inl (slotInput L.parameter L.valueAt (.hash (.node lay tree level nodeIdx))) ∈
      queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
        OracleComp SchemeHashSpec _) := by
  obtain ⟨-, hone, hheight, hkept, hspine⟩ := hs
  obtain ⟨z, rfl⟩ : ∃ z, level = z + 1 := ⟨level - 1, by omega⟩
  rcases Nat.lt_or_ge (keptHeight lay) (z + 1) with hlt | hge
  · obtain rfl := hspine hlt
    have htop : lay.val = 0 := by
      by_contra hne
      rw [Completeness.keptHeight_of_ne_top lay hne] at hlt
      omega
    have hl : lay = topLayer := Fin.ext htop
    subst hl
    simp only [Seeded.treeRoot, queries_bind, List.mem_append]
    right; right
    rw [show (simulateQ L.hashes (Seeded.surrogates L.parameter L.seed topLayer :
        OracleComp SchemeHashSpec _)).run = L.surrogates topLayer from L.run_surrogates topLayer,
      show (simulateQ L.hashes (Seeded.treeNode L.parameter topLayer tree L.seed
        (keptHeight topLayer) 0 : OracleComp SchemeHashSpec _)).run =
        L.treeValue topLayer tree (keptHeight topLayer) 0 from L.run_treeNode topLayer _ _ _]
    have hle := Completeness.keptHeight_le topLayer
    have h := L.mem_queries_spineNode tree (layerHeight topLayer - keptHeight topLayer)
      (by have := layerHeight_le topLayer; omega) (z - keptHeight topLayer) (by omega)
    rwa [Nat.add_sub_cancel' (by omega : keptHeight topLayer ≤ z)] at h
  · exact L.mem_queries_treeRoot_of_treeNode lay tree
      (L.mem_queries_treeNode_node lay tree (keptHeight lay) 0 le_rfl (Nat.two_pow_pos _) z nodeIdx
        hge (Nat.div_eq_of_lt (hkept hge)))

end SeededHashes

/-! ## The paths -/

/-- A layer's index bits below it are at most the kept subtree's. -/
theorem heightBelow_le_subtreeHeight (lay : Layer) : heightBelow lay ≤ subtreeHeight := by
  refine le_trans ?_ Completeness.heightBelow_le_subtree
  rw [Completeness.heightBelow_top, heightBelow]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- **A reachable key lies on the path of a landed index**: a kept leaf of a tree of the kept
subtree is the leaf of the layer on the path of the index whose bits are the tree's, the
leaf's, then zeros. -/
theorem exists_landed_path (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) :
    ∃ index : Index,
      Landed index ∧ treeIndexAt index lay = tree ∧ leafIndexAt index lay = leaf := by
  have hleaf : leaf.val < 2 ^ keptHeight lay := SeededHashes.lt_of_kept lay hkept
  have hleafH : leaf.val < 2 ^ layerHeight lay :=
    hleaf.trans_le (Nat.pow_le_pow_right (by decide) (Completeness.keptHeight_le lay))
  have hX : tree.val * 2 ^ layerHeight lay + leaf.val < 2 ^ (subtreeHeight - heightBelow lay) := by
    by_cases htop : lay.val = 0
    · have hl : lay = topLayer := Fin.ext htop
      subst hl
      have htb : treeBits topLayer = 0 := by
        rw [treeBits]
        have h1 := Completeness.maxLayerHeight_add
        have h2 := Completeness.layerHeight_top
        have h3 := Params.subtreeHeight_le
        omega
      rw [htb, pow_zero] at htree
      have hzero : tree.val = 0 := by omega
      rw [hzero, Nat.zero_mul, Nat.zero_add]
      rwa [Completeness.keptHeight_top] at hleaf
    · have hsum : heightBelow lay + layerHeight lay ≤ subtreeHeight := by
        rw [Completeness.layerHeight_of_ne_top lay htop, heightBelow, ← Nat.mul_succ]
        have hle := Completeness.heightBelow_le_subtree
        rw [Completeness.heightBelow_top] at hle
        refine le_trans (Nat.mul_le_mul_left _ ?_) hle
        have := lay.isLt
        omega
      have hbits : treeBits lay + layerHeight lay = subtreeHeight - heightBelow lay := by
        rw [treeBits]
        omega
      calc tree.val * 2 ^ layerHeight lay + leaf.val
          < (tree.val + 1) * 2 ^ layerHeight lay := by rw [Nat.succ_mul]; omega
        _ ≤ 2 ^ treeBits lay * 2 ^ layerHeight lay := Nat.mul_le_mul_right _ htree
        _ = 2 ^ (subtreeHeight - heightBelow lay) := by rw [← pow_add, hbits]
  have hsub : 2 ^ (subtreeHeight - heightBelow lay) * 2 ^ heightBelow lay = 2 ^ subtreeHeight := by
    rw [← pow_add, Nat.sub_add_cancel (heightBelow_le_subtreeHeight lay)]
  have hlt : (tree.val * 2 ^ layerHeight lay + leaf.val) * 2 ^ heightBelow lay <
      2 ^ subtreeHeight := by
    rw [← hsub]
    exact Nat.mul_lt_mul_of_pos_right hX (Nat.two_pow_pos _)
  have htotal : (tree.val * 2 ^ layerHeight lay + leaf.val) * 2 ^ heightBelow lay <
      2 ^ totalHeight :=
    hlt.trans_le (Nat.pow_le_pow_right (by decide) Params.subtreeHeight_le)
  refine ⟨⟨(tree.val * 2 ^ layerHeight lay + leaf.val) * 2 ^ heightBelow lay, htotal⟩,
    (landed_iff _).2 hlt, Fin.ext ?_, Fin.ext ?_⟩
  · show (tree.val * 2 ^ layerHeight lay + leaf.val) * 2 ^ heightBelow lay /
      2 ^ (heightBelow lay + layerHeight lay) = tree.val
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hleafH,
      Nat.zero_add]
  · show (tree.val * 2 ^ layerHeight lay + leaf.val) * 2 ^ heightBelow lay /
      2 ^ heightBelow lay % 2 ^ layerHeight lay = leaf.val
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hleafH]

namespace SeededHashes

variable (L : SeededHashes)

/-! ## The FORS trees -/

/-- A FORS node queries every leaf slot below it, with its honest payload. -/
theorem mem_queries_forsNode_leaf (index : Index) (κ : FTree) :
    ∀ (level node : ℕ) (leaf : FLeaf), leaf.val / 2 ^ level = node →
      .inl (slotInput L.parameter L.valueAt (.hash (.forsLeaf index κ leaf))) ∈
        queries L.hashes (Seeded.forsNode L.parameter index κ (L.forsSecret index κ) level node :
          OracleComp SchemeHashSpec _)
  | 0, node, leaf, hleaf => by
    simp only [pow_zero, Nat.div_one] at hleaf
    subst hleaf
    simp only [Seeded.forsNode, Concrete.forsLeafHash]
    have hleaf' : (⟨leaf.val % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : FLeaf) =
        leaf := Fin.ext (Nat.mod_eq_of_lt leaf.isLt)
    rw [hleaf']
    simp only [slotInput, payload_forsLeaf]
    exact L.mem_queries_tweakableHash _ _ _
  | level + 1, node, leaf, hleaf => by
    simp only [Seeded.forsNode, queries_bind, List.mem_append]
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at hleaf
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (leaf.val / 2 ^ level)
    · rw [hk] at hleaf
      have hk' : k = node := by omega
      subst hk'
      exact Or.inl (mem_queries_forsNode_leaf index κ level (2 * k) leaf hk)
    · rw [hk] at hleaf
      have hk' : k = node := by omega
      subst hk'
      exact Or.inr (Or.inl (mem_queries_forsNode_leaf index κ level (2 * k + 1) leaf hk))

/-- A FORS node queries every node slot below it, with its honest payload. -/
theorem mem_queries_forsNode_node (index : Index) (κ : FTree) :
    ∀ (level node : ℕ) (z : FLevel) (i : FLeaf), z.val + 1 ≤ level →
      i.val / 2 ^ (level - (z.val + 1)) = node → i.val < 2 ^ (forsHeight - (z.val + 1)) →
      .inl (slotInput L.parameter L.valueAt (.hash (.forsNode index κ z i))) ∈
        queries L.hashes (Seeded.forsNode L.parameter index κ (L.forsSecret index κ) level node :
          OracleComp SchemeHashSpec _)
  | 0, _, _, _, hz, _, _ => absurd hz (Nat.not_succ_le_zero _)
  | level + 1, node, z, i, hz, hi, hnode => by
    simp only [Seeded.forsNode, queries_bind, List.mem_append]
    rcases Nat.lt_or_ge z.val level with hlt | hge
    · have hpow : 2 ^ (level + 1 - (z.val + 1)) = 2 ^ (level - (z.val + 1)) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow, ← Nat.div_div_eq_div_mul] at hi
      obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (i.val / 2 ^ (level - (z.val + 1)))
      · rw [hk] at hi
        have hk' : k = node := by omega
        subst hk'
        exact Or.inl (mem_queries_forsNode_node index κ level (2 * k) z i (by omega) hk hnode)
      · rw [hk] at hi
        have hk' : k = node := by omega
        subst hk'
        exact Or.inr (Or.inl
          (mem_queries_forsNode_node index κ level (2 * k + 1) z i (by omega) hk hnode))
    · have hzl : z.val = level := by omega
      rw [hzl] at hi
      simp only [Nat.sub_self, pow_zero, Nat.div_one] at hi
      subst hi
      right; right
      rw [show (simulateQ L.hashes (Seeded.forsNode L.parameter index κ (L.forsSecret index κ)
          level (2 * i.val) : OracleComp SchemeHashSpec _)).run =
        L.forsValue index κ level (2 * i.val) from L.run_forsNode index κ level _,
        show (simulateQ L.hashes (Seeded.forsNode L.parameter index κ (L.forsSecret index κ)
          level (2 * i.val + 1) : OracleComp SchemeHashSpec _)).run =
        L.forsValue index κ level (2 * i.val + 1) from L.run_forsNode index κ level _]
      have hlevel : level < forsHeight := hzl ▸ z.isLt
      rw [dite_eq_left hlevel]
      have hz' : (⟨level, hlevel⟩ : FLevel) = z := Fin.ext hzl.symm
      have hi' : (⟨i.val % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : FLeaf) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [hz', hi']
      simp only [slotInput, L.payload_forsNode index κ z hnode, hzl]
      exact L.mem_queries_tweakableHash _ _ _

/-- The root of a FORS tree queries every leaf slot of the tree. -/
theorem mem_queries_forsRoot_leaf (index : Index) (κ : FTree) (leaf : FLeaf) :
    .inl (slotInput L.parameter L.valueAt (.hash (.forsLeaf index κ leaf))) ∈
      queries L.hashes (Seeded.forsRoot L.parameter index κ L.seed :
        OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsRoot, queries_bind, List.mem_append]
  right
  rw [show (simulateQ L.hashes (Seeded.forsSecrets L.parameter index κ L.seed :
      OracleComp SchemeHashSpec _)).run = L.forsSecret index κ from L.run_forsSecrets index κ]
  exact L.mem_queries_forsNode_leaf index κ forsHeight 0 leaf (Nat.div_eq_of_lt leaf.isLt)

/-- The root of a FORS tree queries every node slot of the tree. -/
theorem mem_queries_forsRoot_node (index : Index) (κ : FTree) (z : FLevel) {i : FLeaf}
    (hnode : i.val < 2 ^ (forsHeight - (z.val + 1))) :
    .inl (slotInput L.parameter L.valueAt (.hash (.forsNode index κ z i))) ∈
      queries L.hashes (Seeded.forsRoot L.parameter index κ L.seed :
        OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsRoot, queries_bind, List.mem_append]
  right
  rw [show (simulateQ L.hashes (Seeded.forsSecrets L.parameter index κ L.seed :
      OracleComp SchemeHashSpec _)).run = L.forsSecret index κ from L.run_forsSecrets index κ]
  exact L.mem_queries_forsNode_node index κ forsHeight 0 z i z.isLt (Nat.div_eq_of_lt hnode) hnode

/-- The FORS key of an instance queries its roots slot, with its honest payload. -/
theorem mem_queries_forsKey_roots (index : Index) :
    .inl (slotInput L.parameter L.valueAt (.hash (.forsRoots index))) ∈
      queries L.hashes (Seeded.forsKey L.parameter index L.seed :
        OracleComp SchemeHashSpec _) := by
  simp only [Seeded.forsKey, queries_bind, List.mem_append]
  right
  rw [show (simulateQ L.hashes (Concrete.sequenceFin fun κ ↦
      (Seeded.forsRoot L.parameter index κ L.seed : OracleComp SchemeHashSpec _))).run =
      L.forsRoot index from
    (L.run_sequenceFin _).trans (funext fun κ ↦ L.run_forsRoot index κ)]
  simp only [slotInput, payload_forsRoots, Concrete.forsRootsHash]
  exact L.mem_queries_tweakableHash _ _ _

/-! ## The trials of a counter search -/

/-- **The number of counters a counter search tries** from `counter` with `attempts` attempts
left: one when the counter encodes the message, else one more than the search from the next
counter (`Seeded.otsSignFrom`). -/
def trialsFrom (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    ℕ → ℕ → ℕ
  | 0, _ => 0
  | attempts + 1, counter =>
    if (L.encoding lay tree leaf message (BitVec.ofNat counterBits counter)).isSome then 1
    else trialsFrom lay tree leaf message attempts (counter + 1) + 1

/-- **The number of counters the signature by a key tries**: the search of its message from
counter `0` with `encodingAttemptLimit` attempts. -/
def trialCount (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : ℕ :=
  L.trialsFrom lay tree leaf (L.keyMessage lay tree leaf) encodingAttemptLimit 0

/-- **The encoding input of a key at a counter**: the trial of the counter search at it. -/
def trialInput (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (counter : ℕ) : HashInput :=
  tweakableHashInput L.parameter (.encoding lay tree leaf)
    (L.keyMessage lay tree leaf ++ bytesBE 4 (BitVec.ofNat counterBits counter))

/-- A counter search queries every trial it makes. -/
theorem mem_queries_otsSignFrom (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) :
    ∀ (attempts counter k : ℕ), k < L.trialsFrom lay tree leaf message attempts counter →
      .inl (tweakableHashInput L.parameter (.encoding lay tree leaf)
        (message ++ bytesBE 4 (BitVec.ofNat counterBits (counter + k)))) ∈
        queries L.hashes (Seeded.otsSignFrom L.parameter lay tree leaf L.seed message attempts
          counter : OracleComp SchemeHashSpec _)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | attempts + 1, counter, k, h => by
    simp only [Seeded.otsSignFrom, queries_bind, List.mem_append]
    rw [show (simulateQ L.hashes (Concrete.encode L.parameter lay tree leaf message
        (BitVec.ofNat counterBits counter) : OracleComp SchemeHashSpec _)).run =
      L.encoding lay tree leaf message (BitVec.ofNat counterBits counter) from rfl]
    simp only [trialsFrom] at h
    revert h
    cases L.encoding lay tree leaf message (BitVec.ofNat counterBits counter) with
    | none =>
      intro h
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at h
      simp only
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        left
        simp only [Concrete.encode, queries_bind, queries_oracleHash, queries_pure,
          List.append_nil, List.mem_singleton, Nat.add_zero]
      · right
        have := mem_queries_otsSignFrom lay tree leaf message attempts (counter + 1) (k - 1)
          (by omega)
        rwa [show counter + 1 + (k - 1) = counter + k by omega] at this
    | some digits =>
      intro h
      simp only [Option.isSome_some, ite_true] at h
      obtain rfl : k = 0 := by omega
      left
      simp only [Concrete.encode, queries_bind, queries_oracleHash, queries_pure,
        List.append_nil, List.mem_singleton, Nat.add_zero]

/-! ## The honest calls -/

theorem mem_queries_honestCallsOf_of_signer {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (signerCalls L.secretKey)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) := by
  rw [L.queries_honestCallsOf]
  exact List.mem_append_right _ ht

theorem mem_queries_honestCallsOf_of_keygenFromSeed {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) := by
  rw [L.queries_honestCallsOf]
  exact List.mem_append_left _ ht

/-- The honest calls make the calls of every layer's signature at every landed index. -/
theorem mem_queries_honestCallsOf_of_signLayer {index : Index} (hland : Landed index)
    (lay : Layer) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.signLayer L.secretKey index lay :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) :=
  L.mem_queries_honestCallsOf_of_signer (mem_queries_signerCalls_of_landed _ _ hland
    (mem_queries_indexCalls_of_signLayer _ _ _ _ ht))

/-- A layer's signature at an index makes the calls of its key's message. -/
theorem mem_queries_signLayer_of_keyMessage (index : Index) (lay : Layer)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.keyMessage L.parameter L.seed lay (treeIndexAt index lay)
      (leafIndexAt index lay) : OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.signLayer L.secretKey index lay :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.signLayer, Seeded.layerMessage, queries_bind, List.mem_append,
    secretKey_parameter, secretKey_seed]
  exact Or.inl ht

/-- A layer's signature at an index makes the calls of its key's counter search. -/
theorem mem_queries_signLayer_of_otsSign (index : Index) (lay : Layer)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.otsSign L.parameter lay (treeIndexAt index lay)
      (leafIndexAt index lay) L.seed (L.layerMessage index lay) : OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.signLayer L.secretKey index lay :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.signLayer, queries_bind, List.mem_append]
  right
  rw [show (simulateQ L.hashes (Seeded.layerMessage L.secretKey index lay :
      OracleComp SchemeHashSpec _)).run = L.layerMessage index lay from
    L.run_layerMessage index lay]
  simp only [secretKey_parameter, secretKey_seed]
  exact Or.inl ht

/-- The message of a key above the bottom layer makes the calls of the root below it. -/
theorem mem_queries_keyMessage_of_treeRoot (lay : Layer) (hbelow : lay.val + 1 < numLayers)
    (tree : TreeIndex) (leaf : LeafIndex) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.treeRoot L.parameter ⟨lay.val + 1, hbelow⟩
      (childTree lay tree leaf) L.seed : OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.keyMessage L.parameter L.seed lay tree leaf :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.keyMessage, dite_eq_left hbelow, queries_bind, List.mem_append]
  exact Or.inl ht

/-- The message of a key of the bottom layer makes the calls of the FORS key below it. -/
theorem mem_queries_keyMessage_of_forsKey (tree : TreeIndex) (leaf : LeafIndex)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.forsKey L.parameter (childTree bottomLayer tree leaf)
      L.seed : OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.keyMessage L.parameter L.seed bottomLayer tree leaf :
      OracleComp SchemeHashSpec _) := by
  have hbottom : ¬ bottomLayer.val + 1 < numLayers := by
    show ¬ numLayers - 1 + 1 < numLayers
    omega
  simp only [Seeded.keyMessage, dite_eq_right hbottom, queries_bind, List.mem_append]
  exact Or.inl ht

/-- Key generation makes the calls of the root of the top tree. -/
theorem mem_queries_keygenFromSeed_of_treeRoot {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.treeRoot L.parameter topLayer Concrete.rootTree L.seed :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treeRoot, queries_bind, List.mem_append] at ht
  simp only [Seeded.keygenFromSeed, queries_bind, queries_pure, List.append_nil, List.mem_append]
  rw [show (simulateQ L.hashes (deriveKeys L.seed : OracleComp SchemeHashSpec _)).run =
    L.keysOutput from rfl, show keyParameter L.keysOutput = L.parameter from rfl]
  rw [show (simulateQ L.hashes (Seeded.surrogates L.parameter L.seed topLayer :
      OracleComp SchemeHashSpec _)).run = L.surrogates topLayer from L.run_surrogates topLayer,
    show (simulateQ L.hashes (Seeded.treeNodes L.parameter topLayer Concrete.rootTree L.seed
      (keptHeight topLayer) 0 : OracleComp SchemeHashSpec _)).run =
      L.treeValues topLayer Concrete.rootTree (keptHeight topLayer) 0 from
      L.run_treeNodes topLayer _ _ _,
    treeValues_fst, L.queries_treeNodes]
  rw [show (simulateQ L.hashes (Seeded.surrogates L.parameter L.seed topLayer :
      OracleComp SchemeHashSpec _)).run = L.surrogates topLayer from L.run_surrogates topLayer,
    show (simulateQ L.hashes (Seeded.treeNode L.parameter topLayer Concrete.rootTree L.seed
      (keptHeight topLayer) 0 : OracleComp SchemeHashSpec _)).run =
      L.treeValue topLayer Concrete.rootTree (keptHeight topLayer) 0 from
      L.run_treeNode topLayer _ _ _]
    at ht
  rcases ht with ht | ht | ht
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr (Or.inl ht))
  · exact Or.inr (Or.inr (Or.inr ht))

/-- **The honest calls make the calls of the root of every tree of the kept subtree**: key
generation at the top layer, the message of the key above the tree elsewhere. -/
theorem mem_queries_honestCallsOf_of_treeRoot (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) := by
  by_cases htop : lay.val = 0
  · have hl : lay = topLayer := Fin.ext htop
    subst hl
    have htb : treeBits topLayer = 0 := by
      rw [treeBits]
      have h1 := Completeness.maxLayerHeight_add
      have h2 := Completeness.layerHeight_top
      have h3 := Params.subtreeHeight_le
      omega
    rw [htb, pow_zero] at htree
    have hroot : tree = Concrete.rootTree := Fin.ext (Nat.lt_one_iff.mp htree)
    subst hroot
    exact L.mem_queries_honestCallsOf_of_keygenFromSeed
      (L.mem_queries_keygenFromSeed_of_treeRoot ht)
  · obtain ⟨index, hland, htreeAt, -⟩ :=
      exists_landed_path lay htree (kept_leafOfNat_of_lt lay (Nat.two_pow_pos _))
    have hpos : 0 < lay.val := Nat.pos_of_ne_zero htop
    have hbelow : lay.val - 1 + 1 < numLayers := by have := lay.isLt; omega
    have hsucc : (⟨lay.val - 1 + 1, hbelow⟩ : Layer) = lay := Fin.ext (Nat.sub_add_cancel hpos)
    refine L.mem_queries_honestCallsOf_of_signLayer hland ⟨lay.val - 1, by omega⟩
      (L.mem_queries_signLayer_of_keyMessage index _
        (L.mem_queries_keyMessage_of_treeRoot ⟨lay.val - 1, by omega⟩ hbelow _ _ ?_))
    rw [Completeness.childTree_path_above index _ hbelow, hsucc, htreeAt]
    exact ht

/-- The honest calls make the calls of every FORS root of every landed index. -/
theorem mem_queries_honestCallsOf_of_forsRoot {index : Index} (hland : Landed index) (κ : FTree)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.forsRoot L.parameter index κ L.seed :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) := by
  refine L.mem_queries_honestCallsOf_of_signer (mem_queries_signerCalls_of_landed _ _ hland ?_)
  simp only [indexCalls, queries_bind, queries_pure, List.append_nil, List.mem_append]
  left
  rw [mem_queries_sequenceFin_iff]
  exact ⟨κ, ht⟩

/-- The honest calls make the calls of the FORS key of every landed index. -/
theorem mem_queries_honestCallsOf_of_forsKey {index : Index} (hland : Landed index)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.forsKey L.parameter index L.seed :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) := by
  refine L.mem_queries_honestCallsOf_of_signLayer hland bottomLayer
    (L.mem_queries_signLayer_of_keyMessage index bottomLayer
      (L.mem_queries_keyMessage_of_forsKey _ _ ?_))
  rwa [Completeness.childTree_path_bottom index]

/-- **The honest input of every structural slot is a Keccak-256 query of the honest calls.** -/
theorem mem_queries_honestCallsOf_of_inTable {domain : HashDomain} (hs : InTable (.hash domain)) :
    .inl (slotInput L.parameter L.valueAt (.hash domain)) ∈
      queries L.hashes (honestCallsOf L.seed) := by
  cases domain with
  | chain lay tree leaf chain step =>
    exact L.mem_queries_honestCallsOf_of_treeRoot lay hs.1
      (L.mem_queries_treeRoot_chain lay tree hs.2 chain step)
  | leaf lay tree leaf =>
    exact L.mem_queries_honestCallsOf_of_treeRoot lay hs.1
      (L.mem_queries_treeRoot_leaf lay tree hs.2)
  | node lay tree level nodeIdx =>
    exact L.mem_queries_honestCallsOf_of_treeRoot lay hs.1 (L.mem_queries_treeRoot_node lay tree hs)
  | encoding => exact hs.elim
  | forsLeaf index κ leaf =>
    exact L.mem_queries_honestCallsOf_of_forsRoot hs κ (L.mem_queries_forsRoot_leaf index κ leaf)
  | forsNode index κ level node =>
    exact L.mem_queries_honestCallsOf_of_forsRoot hs.1 κ
      (L.mem_queries_forsRoot_node index κ level hs.2)
  | forsRoots index =>
    exact L.mem_queries_honestCallsOf_of_forsKey hs (L.mem_queries_forsKey_roots index)

/-- **Every trial of the counter search of a reachable key is a Keccak-256 query of the honest
calls.** -/
theorem mem_queries_honestCallsOf_trial (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf) {counter : ℕ}
    (hc : counter < L.trialCount lay tree leaf) :
    .inl (L.trialInput lay tree leaf counter) ∈ queries L.hashes (honestCallsOf L.seed) := by
  obtain ⟨index, hland, htreeAt, hleafAt⟩ := exists_landed_path lay htree hkept
  refine L.mem_queries_honestCallsOf_of_signLayer hland lay
    (L.mem_queries_signLayer_of_otsSign index lay ?_)
  have h := L.mem_queries_otsSignFrom lay tree leaf (L.keyMessage lay tree leaf)
    encodingAttemptLimit 0 counter hc
  rw [Nat.zero_add] at h
  simpa only [Seeded.otsSign, SeededHashes.layerMessage, trialInput, htreeAt, hleafAt] using h

end SeededHashes

end leanSphincs.Quantum

end
