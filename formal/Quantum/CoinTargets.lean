module

public import Quantum.WinOutcome

@[expose] public section

/-!
# The honest values at the coin view are the coins' values

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2: the event bound is applied at the coin value of a
hidden target). The classified outcomes (`ClassifiedOutcome`, `Quantum/WinOutcome.lean`) name
honest values (tree nodes and paths, chain values, the FORS key, the canonical messages and
their counters) evaluated at the coin view `coinView π coins log`, which depends on the read
log. An honest computation that queries only inputs of the honest calls evaluates there to the
coins' value, which the read log does not change:

* `evalWithAnswerFn_coinView_simulateQ`: the one-oracle translation of a two-oracle computation
  whose Keccak-256 queries are honest calls evaluates at the coin view, with the SHAKE256 table
  of the coins, to the computation's value against the coins (`(coinSeeded seed coins).run`).
* The instances: the canonical message of a layer of a landed index
  (`canonicalMessage_coinView`), the canonical FORS key of a landed index
  (`canonicalFors_coinView`), the root of a tree of the kept subtree (`treeRoot_coinView`), and
  the nodes of its kept part and the paths of its kept leaves (`treeNode_coinView`,
  `treePath_coinView`), whose calls the root makes (`mem_queries_treeRoot_of_kept_treeNode`,
  `mem_queries_treeRoot_of_treePath`).

**Status.** The generic transfer and its first instances; the instances for the remaining
honest values of the classification (chain values, counters) are later parts. No
security theorem is proved here.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum

open SufCma

variable [Params] (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **An honest computation evaluates at the coin view to its value against the coins**: the
one-oracle translation of a two-oracle computation whose Keccak-256 queries against the coins are
queries of the honest calls, with the SHAKE256 table of the coins. -/
theorem evalWithAnswerFn_coinView_simulateQ (log : ReadLog) {α : Type}
    (c : OracleComp SchemeHashSpec α)
    (hc : ∀ input, .inl input ∈ queries (coinSeeded seed coins).hashes c →
      .inl input ∈ queries (coinSeeded seed coins).hashes (honestCallsOf seed)) :
    evalWithAnswerFn (coinView π coins log)
      (simulateQ (@oneOracleImpl _ (coinShakeTable coins)) c) = (coinSeeded seed coins).run c := by
  let _ : ShakeTable := coinShakeTable coins
  refine (coinSeeded seed coins).evalWithAnswerFn_oneOracle_of_shake
    (shakePrefix_coinShakeTable seed coins) _ c fun input hinput ↦ ?_
  have hpool : input ∈ honestPool (coinSeeded 0 coins) := by
    rw [← honestPool_coinSeeded_seed coins seed 0]
    exact List.mem_filterMap.2 ⟨_, hc input hinput, rfl⟩
  simp only [coinView, hpool, ↓reduceIte]
  rfl

/-! ## The instances -/

open Security.SignatureWitness Concrete in
/-- **The canonical message of a layer of a landed index at the coin view is the coins'**: the
message the honest signer signs at that layer. -/
theorem canonicalMessage_coinView (log : ReadLog) {index : Index} (hland : Landed index)
    (lay : Layer) :
    @canonicalMessage _ (coinShakeTable coins) (coinView π coins log)
      (coinData π seed coins).publicKey.parameter seed index lay =
      (coinSeeded seed coins).run (Seeded.keyMessage (coinSeeded seed coins).parameter seed lay
        (treeIndexAt index lay) (leafIndexAt index lay) : OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.keyMessage (coinSeeded seed coins).parameter seed lay (treeIndexAt index lay)
      (leafIndexAt index lay) : OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_signLayer hland lay
      ((coinSeeded seed coins).mem_queries_signLayer_of_keyMessage index lay hin)
  have hmap : simulateQ oneOracleImpl (Seeded.keyMessage (coinSeeded seed coins).parameter seed
      lay (treeIndexAt index lay) (leafIndexAt index lay) : OracleComp SchemeHashSpec _) =
      (Seeded.keyMessage (coinSeeded seed coins).parameter seed lay (treeIndexAt index lay)
        (leafIndexAt index lay) : OracleComp HashSpec _) :=
    oneOracleHom.map_keyMessage _ _ _ _ _
  rw [hmap] at h
  exact h

open Security.SignatureWitness Concrete in
/-- **The canonical FORS key of a landed index at the coin view is the coins'.** -/
theorem canonicalFors_coinView (log : ReadLog) {index : Index} (hland : Landed index) :
    @canonicalFors _ (coinShakeTable coins) (coinView π coins log)
      (coinData π seed coins).publicKey.parameter seed index =
      (coinSeeded seed coins).run (Seeded.forsKey (coinSeeded seed coins).parameter index seed :
        OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.forsKey (coinSeeded seed coins).parameter index seed : OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_forsKey hland hin
  have hmap : simulateQ oneOracleImpl (Seeded.forsKey (coinSeeded seed coins).parameter index
      seed : OracleComp SchemeHashSpec _) =
      (Seeded.forsKey (coinSeeded seed coins).parameter index seed : OracleComp HashSpec _) :=
    oneOracleHom.map_forsKey _ _ _
  rw [hmap] at h
  exact h

/-- **The root of a tree of the kept subtree at the coin view is the coins'.** -/
theorem treeRoot_coinView (log : ReadLog) (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) :
    evalWithAnswerFn (coinView π coins log) (@Seeded.treeRoot _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ (coinShakeTable coins)) (coinSeeded seed coins).parameter lay tree
      seed) =
      (coinSeeded seed coins).run (Seeded.treeRoot (coinSeeded seed coins).parameter lay tree
        seed : OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.treeRoot (coinSeeded seed coins).parameter lay tree seed :
      OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_treeRoot lay htree hin
  rw [simulateQ_oneOracleImpl_treeRoot] at h
  exact h

/-! ## Subcomputations of the trees -/

namespace SeededHashes

variable (L : SeededHashes)

/-- A node makes the calls of each of its children. -/
theorem mem_queries_treeNode_succ (lay : Layer) (tree : TreeIndex) {level j : ℕ}
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level j :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed (level + 1) (j / 2) :
      OracleComp SchemeHashSpec _) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [show 2 * k / 2 = k by omega]
    simp only [Seeded.treeNode, queries_bind, List.mem_append]
    exact Or.inl ht
  · rw [show (2 * k + 1) / 2 = k by omega]
    simp only [Seeded.treeNode, queries_bind, List.mem_append]
    exact Or.inr (Or.inl ht)

/-- A node makes the calls of every node below it. -/
theorem mem_queries_treeNode_add (lay : Layer) (tree : TreeIndex) :
    ∀ (d : ℕ) {level j : ℕ} {t : SchemeHashSpec.Domain},
      t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level j :
        OracleComp SchemeHashSpec _) →
      t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed (level + d) (j / 2 ^ d) :
        OracleComp SchemeHashSpec _)
  | 0, level, j, t, ht => by simpa using ht
  | d + 1, level, j, t, ht => by
    have h := L.mem_queries_treeNode_succ lay tree (mem_queries_treeNode_add lay tree d ht)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ, Nat.add_assoc] at h

/-- The root of a tree makes the calls of every node of its kept part. -/
theorem mem_queries_treeRoot_of_kept_treeNode (lay : Layer) (tree : TreeIndex) {level j : ℕ}
    (hlevel : level ≤ keptHeight lay) (hj : j < 2 ^ (keptHeight lay - level))
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level j :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
      OracleComp SchemeHashSpec _) := by
  refine L.mem_queries_treeRoot_of_treeNode lay tree ?_
  have h := L.mem_queries_treeNode_add lay tree (keptHeight lay - level) ht
  rwa [Nat.add_sub_cancel' hlevel, Nat.div_eq_of_lt hj] at h

/-- The root of a tree makes the calls of the path of every kept leaf. -/
theorem mem_queries_treeRoot_of_treePath (lay : Layer) (tree : TreeIndex) {leaf : LeafIndex}
    (hkept : Kept lay leaf) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.treePath L.parameter lay tree L.seed leaf :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treePath, queries_bind, List.mem_append] at ht
  rcases ht with ht | ht
  · simp only [Seeded.treeRoot, queries_bind, List.mem_append]
    exact Or.inl ht
  · rw [mem_queries_sequenceFin_iff] at ht
    obtain ⟨level, ht⟩ := ht
    split_ifs at ht with hlevel
    · have hleaf := lt_of_kept lay hkept
      have hbound : Nat.xor (leaf.val / 2 ^ level.val) 1 < 2 ^ (keptHeight lay - level.val) := by
        refine Nat.xor_lt_two_pow ?_ ?_
        · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
            Nat.sub_add_cancel hlevel.le]
          exact hleaf
        · calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (keptHeight lay - level.val) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact L.mem_queries_treeRoot_of_kept_treeNode lay tree hlevel.le hbound ht
    · simp only [queries_pure, List.not_mem_nil] at ht

end SeededHashes

/-! ## The tree nodes and paths at the coin view -/

/-- **A node of the kept part of a tree of the kept subtree at the coin view is the coins'.** -/
theorem treeNode_coinView (log : ReadLog) (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {level j : ℕ} (hlevel : level ≤ keptHeight lay)
    (hj : j < 2 ^ (keptHeight lay - level)) :
    evalWithAnswerFn (coinView π coins log) (@Seeded.treeNode _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ (coinShakeTable coins)) (coinSeeded seed coins).parameter lay tree
      seed level j) =
      (coinSeeded seed coins).run (Seeded.treeNode (coinSeeded seed coins).parameter lay tree
        seed level j : OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.treeNode (coinSeeded seed coins).parameter lay tree seed level j :
      OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_treeRoot lay htree
      ((coinSeeded seed coins).mem_queries_treeRoot_of_kept_treeNode lay tree hlevel hj hin)
  have hmap : simulateQ oneOracleImpl (Seeded.treeNode (coinSeeded seed coins).parameter lay
      tree seed level j : OracleComp SchemeHashSpec _) =
      (Seeded.treeNode (coinSeeded seed coins).parameter lay tree seed level j :
        OracleComp HashSpec _) :=
    oneOracleHom.map_treeNode _ _ _ _ _ _
  rw [hmap] at h
  exact h

/-- **The path of a kept leaf of a tree of the kept subtree at the coin view is the coins'.** -/
theorem treePath_coinView (log : ReadLog) (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf) :
    evalWithAnswerFn (coinView π coins log) (@Seeded.treePath _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ (coinShakeTable coins)) (coinSeeded seed coins).parameter lay tree
      seed leaf) =
      (coinSeeded seed coins).run (Seeded.treePath (coinSeeded seed coins).parameter lay tree
        seed leaf : OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.treePath (coinSeeded seed coins).parameter lay tree seed leaf :
      OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_treeRoot lay htree
      ((coinSeeded seed coins).mem_queries_treeRoot_of_treePath lay tree hkept hin)
  have hmap : simulateQ oneOracleImpl (Seeded.treePath (coinSeeded seed coins).parameter lay
      tree seed leaf : OracleComp SchemeHashSpec _) =
      (Seeded.treePath (coinSeeded seed coins).parameter lay tree seed leaf :
        OracleComp HashSpec _) :=
    oneOracleHom.map_treePath _ _ _ _ _
  rw [hmap] at h
  exact h

end leanSphincs.Quantum

end
